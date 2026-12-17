"""Run every finite test from a private, temporary working directory."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
PROGRAMS=("local_bound","general_check","witnesses","domination",
          "wiring","stress","regression","crosscheck","extension",
          "terminal","crossed","recognition_test")

if __name__=="__main__":
    if sys.version_info < (3,10) or not __debug__:
        raise SystemExit("Use Python 3.10 or later with assertions enabled")
    with tempfile.TemporaryDirectory(prefix="finite-threshold-") as wd:
        for name in PROGRAMS:
            print("---",name,"---",flush=True)
            path=HERE/(name+".py")
            script=("import runpy,sys; from pathlib import Path; "
                    "p=Path(sys.argv[1]); sys.path.insert(0,str(p.parent)); "
                    "runpy.run_path(str(p),run_name='__main__')")
            subprocess.run([sys.executable,"-IB","-c",script,str(path)],cwd=wd,check=True,
                           env={**os.environ,"PYTHONDONTWRITEBYTECODE":"1"})
    print("PASS all finite checks")
