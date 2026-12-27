"""Run the search for all 49 triples, or for those given. One receipt line per run; existing lines are kept.
python -B run_search.py OUT [WORKERS] [triple,triple,...]    needs a C++17 compiler (environment variable CXX)"""
import os,subprocess,sys,tempfile,threading
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
here=Path(__file__).resolve().parent
def parts(i): return 768 if i<9 else 1
def main():
    out=Path(sys.argv[1]); workers=int(sys.argv[2]) if len(sys.argv)>2 else os.cpu_count()
    rows=[int(x) for x in sys.argv[3].split(',')] if len(sys.argv)>3 else range(48,-1,-1)
    done={tuple(map(int,l.split()[1:4])) for l in out.read_text().splitlines()} if out.exists() else set()
    with tempfile.TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'search')
        subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O3','-fno-fast-math','-fno-math-errno','-ffp-contract=off',str(here/'search.cpp'),'-o',exe],check=True)
        assert subprocess.run([exe],capture_output=True,text=True,check=True).stdout.endswith('PASS controls\n')
        r=subprocess.run([exe,'49','900000','0','1'],capture_output=True,text=True)      # a bound that is false on purpose
        assert r.returncode==1 and r.stdout.startswith('FALSE'),'negative control'
        lock=threading.Lock()
        def go(job):
            i,p,n=job; r=subprocess.run([exe,str(i),'900000000',str(p),str(n)],capture_output=True,text=True)
            with lock:
                if r.returncode or not r.stdout.startswith('DONE'): print('NOT DONE',job,r.stdout[:200],flush=True); return 1
                with out.open('a') as f: f.write(r.stdout.strip()+'\n')
                return 0
        with ThreadPoolExecutor(workers) as ex:
            bad=sum(ex.map(go,[(i,p,parts(i)) for i in rows for p in range(parts(i)) if (i,p,parts(i)) not in done]))
    print('failed runs',bad); sys.exit(bool(bad))
if __name__=='__main__': main()
