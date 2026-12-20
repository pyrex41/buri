"""Check theory job lifetime without loading or evaluating proof artifacts."""
import ast
import os
from pathlib import Path
import select
import signal
import subprocess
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


if __name__ == '__main__':
    unittest.main()
