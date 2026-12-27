from pathlib import Path
import sys,subprocess
base=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError('Enable assertions.')
out=base/'rerun'
out.mkdir(exist_ok=True)
with (out/'compare.txt').open('wb') as w:
    subprocess.run([sys.executable,'-B','-u','compare.py'],cwd=base/'evidence',stdout=w,check=True)
