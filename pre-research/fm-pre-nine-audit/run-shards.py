from pathlib import Path
import itertools, subprocess, concurrent.futures, sys, time
A=Path(__file__).resolve().parent; W=A/'build/regroup/NEW4'; s=A/'build/shards'; s.mkdir(exist_ok=True)
prefixes=[p for p in itertools.product(range(5), repeat=4) if (p[0]-p[1])*(p[1]-p[2])<0 and (p[1]-p[2])*(p[2]-p[3])<0]
def one(p):
 tag=''.join(map(str,p)); src=s/(tag+'.lean'); log=s/(tag+'.log')
 src.write_text('import Exhaust\n#eval Audit.run 4 12 '+str(list(p))+'\n')
 with log.open('w') as f:
  run=subprocess.run(['lake','env','lean',str(src)],cwd=W,stdout=f,stderr=subprocess.STDOUT)
 if run.returncode: raise RuntimeError(tag+' '+log.read_text()[:500])
 return tag,log.read_text()
with concurrent.futures.ThreadPoolExecutor(int(sys.argv[1])) as pool:
 for ft in concurrent.futures.as_completed([pool.submit(one,p) for p in prefixes]):
  tag,txt=ft.result(); print(tag,txt.strip().replace('\n','\n'+tag+' '),flush=True)
