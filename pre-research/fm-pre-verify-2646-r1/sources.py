from concurrent.futures import ThreadPoolExecutor
from subprocess import run
from pathlib import Path
sources={**{str(i):'issues/comments/'+str(i) for i in [7503367040,7503443681,7503798659,7504078073,7504006801,7504312631,7504863176,7505753755,7505889636,7505231173,7506016276,7508348389]},**{str(i):'pulls/'+str(i) for i in [2636,2637]}}
def get(p):
 n,url=p
 if Path(n+".log").exists() and Path(n+".log").stat().st_size: return
 r=run(['env','NO_PROXY=*','gh','api','repos/Newchanlun/NewChanlun/'+url,'--jq','.body'],capture_output=True)
 if r.returncode: raise RuntimeError((n,r.stderr))
 Path(n+'.log').write_bytes(r.stdout)
with ThreadPoolExecutor(max_workers=4) as pool:list(pool.map(get,sources.items()))
