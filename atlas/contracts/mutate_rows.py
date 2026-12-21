"""Negative controls use a temporary copy of the genuine Shen output."""
from pathlib import Path
import shutil, tempfile, subprocess, sys
check=Path(__file__).with_name("rows.py").resolve()
with tempfile.TemporaryDirectory() as tmp:
    for ext in ("ir","proof","rows"):
        shutil.copyfile("out/folded."+ext,Path(tmp)/("folded."+ext))
    row=Path(tmp)/"folded.rows"
    original=row.read_text()
    def run():
        return subprocess.run([sys.executable,check,row],capture_output=True,text=True)
    run().check_returncode()
    for name,pattern,replacement in [
        ("argument shape","(shape (shape (q 40) hole)","(shape (shape (q 41) hole)"),
        ("evidence","(hd lit)","(hd lookup)"),
        ("target","foldedpick","missing")]:
        if pattern not in original: raise ValueError(pattern)
        row.write_text(original.replace(pattern,replacement,1))
        result=run()
        if result.returncode==0 or "ValueError" not in result.stderr:
            raise ValueError((name,result.stderr))
        print("PASS rejected altered",name)
