"""Replay the three programs in separate processes. Compare normalized line endings only."""
import sys,subprocess,tempfile,shutil
from pathlib import Path
if not __debug__: raise SystemExit("Run with assertions enabled")
base=Path(__file__).resolve().parent
def same(got,expected):
 if got.read_text(encoding='utf8')!=expected.read_text(encoding='utf8'):
  raise ValueError(f"Transcript mismatch for {expected.name}")
 print("MATCH",expected.name,flush=True)
with tempfile.TemporaryDirectory(prefix='contacts-') as d:
 p=Path(d)/'certificates'
 shutil.copytree(base,p,ignore=shutil.ignore_patterns('rerun','__pycache__'))
 for n in ['complete','geometry']:
  log=p/(n+'.txt')
  with log.open('wb') as w:
   subprocess.run([sys.executable,'-B',n+'.py'],cwd=p,stdout=w,check=True)
  same(log,p/'receipts'/log.name)
 subprocess.run([sys.executable,'-B','replay.py'],cwd=p,check=True)
 for f in sorted((p/'receipts').glob('*.txt')):
  if f.stem not in ('complete','geometry'):same(p/'rerun'/f.name,f)
 print("All three outputs agree with the reference transcripts.")
