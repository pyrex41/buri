"""Check theory job lifetime without loading or evaluating proof artifacts."""
import ast
import os
from pathlib import Path
import select
import signal
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
tree = ast.parse((ROOT/'scripts/check-installed.py').read_text())
helper, = [item for item in tree.body
           if isinstance(item, ast.FunctionDef) and item.name == 'run_holmake']
exec(compile(ast.Module(body=[helper], type_ignores=[]), 'check-installed.py', 'exec'))


class TheoryJobs(unittest.TestCase):
    def test_exit_status(self):
        run_holmake(['/bin/sh', '-c', 'exit 0'], cwd=ROOT, timeout=10)
        with self.assertRaises(subprocess.CalledProcessError) as failure:
            run_holmake(['/bin/sh', '-c', 'exit 7'], cwd=ROOT, timeout=10)
        self.assertEqual(failure.exception.returncode, 7)

    def test_cancel_during_spawn(self):
        from unittest.mock import patch
        original = subprocess.Popen
        previous = signal.getsignal(signal.SIGTERM)
        jobs = []

        def spawn(*args, **kwargs):
            jobs.append(original(*args, **kwargs))
            signal.raise_signal(signal.SIGTERM)
            return jobs[0]

        with patch.object(subprocess, 'Popen', spawn):
            with self.assertRaises(SystemExit) as cancelled:
                run_holmake(['/bin/sleep', '30'], cwd=ROOT, timeout=5)
        self.assertEqual(cancelled.exception.code, 128 + signal.SIGTERM)
        self.assertEqual(jobs[0].returncode, -signal.SIGKILL)
        self.assertEqual(signal.getsignal(signal.SIGTERM), previous)

    def test_timeout_includes_child(self):
        # A surviving child would keep the FIFO writer open after the timeout.
        with tempfile.TemporaryDirectory() as tmp:
            fifo = Path(tmp)/'writer'
            os.mkfifo(fifo)
            fd = os.open(fifo, os.O_RDONLY | os.O_NONBLOCK)
            try:
                cmd = ['/bin/sh', '-c', "sh -c 'echo ready >started; exec sleep 10' >writer & wait"]
                with self.assertRaises(subprocess.TimeoutExpired):
                    run_holmake(cmd, cwd=tmp, timeout=2)
                self.assertTrue((Path(tmp)/'started').exists())
                self.assertEqual(select.select([fd], [], [], 2)[0], [fd])
                self.assertEqual(os.read(fd, 1), b'')
            finally:
                os.close(fd)


    def test_cancel_checker(self):
        with tempfile.TemporaryDirectory() as tmp:
            fifo = Path(tmp)/'writer'
            os.mkfifo(fifo)
            fd = os.open(fifo, os.O_RDONLY | os.O_NONBLOCK)
            try:
                with subprocess.Popen([sys.executable, str(Path(__file__).resolve()),
                                       '--worker'], cwd=tmp) as worker:
                    try:
                        self.assertEqual(select.select([fd], [], [], 10)[0], [fd])
                        self.assertEqual(os.read(fd, 1), b'x')
                    finally:
                        worker.terminate()
                        worker.wait(timeout=5)
                    self.assertEqual(worker.returncode, 128 + signal.SIGTERM)
                self.assertEqual(select.select([fd], [], [], 2)[0], [fd])
                self.assertEqual(os.read(fd, 1), b'')
            finally:
                os.close(fd)

    def test_failed_parent_leaves_no_child(self):
        with tempfile.TemporaryDirectory() as tmp:
            fifo = Path(tmp)/'writer'
            os.mkfifo(fifo)
            fd = os.open(fifo, os.O_RDONLY | os.O_NONBLOCK)
            try:
                cmd = ['/bin/sh', '-c', 'exec 3>writer; sleep 10 & exit 9']
                with self.assertRaises(subprocess.CalledProcessError) as failure:
                    run_holmake(cmd, cwd=tmp, timeout=5)
                self.assertEqual(failure.exception.returncode, 9)
                self.assertEqual(select.select([fd], [], [], 2)[0], [fd])
                self.assertEqual(os.read(fd, 1), b'')
            finally:
                os.close(fd)


if __name__ == '__main__':
    if sys.argv[1:] == ['--worker']:
        run_holmake(['/bin/sh', '-c', "sh -c 'printf x; exec sleep 20' >writer & wait"],
                    cwd=Path.cwd(), timeout=30)
    else:
        unittest.main()
