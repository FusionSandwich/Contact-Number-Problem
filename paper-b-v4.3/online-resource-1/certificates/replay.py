from pathlib import Path
import sys,subprocess,time
base=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError('Enable assertions.')
p=base/'evidence'
out=base/'rerun'
out.mkdir(exist_ok=True)
for f,ref in [('linked5','linked5'),('linked4','linked4'),('check','replay'),('refine','refined'),('profile3','profile3')]:
    parts=[]
    for args in ([[]] if f=='check' else [['D'],['C']]):
        t=time.monotonic()
        with (out/(f+''.join(args)+'.txt')).open('wb') as w:
            cp=subprocess.run([sys.executable,'-B','-u',f+'.py',*args],cwd=p,stdout=w,check=True)
        parts.append(Path(w.name).read_text())
        print(f,args,time.monotonic()-t,len(parts[-1]),flush=True)
    a=''.join(parts);b=(p/(ref+'.txt')).read_text()
    print('match',ref,a==b,flush=True)
    if a!=b:raise SystemExit('Transcript mismatch: '+ref)
