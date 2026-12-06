import concurrent.futures as cf, subprocess as sp
from pathlib import Path
def run(args):
 r=sp.run(['./run.sh','lake','env','lean','--run','../drafts/Recount.lean',*map(str,args)],capture_output=True,text=True,check=True)
 return r.stdout.strip()
jobs=[('short',0,y,z) for y in range(1,5) for z in range(y)]+[('random',p,n) for n in range(12,25) for p in (8,16) if (p,n)!=(8,12)]
with cf.ThreadPoolExecutor(max_workers=3) as pool, open('logs/batches.log','w') as f:
 for fut in cf.as_completed([pool.submit(run,j) for j in jobs]):
  print(fut.result(),file=f,flush=True)
