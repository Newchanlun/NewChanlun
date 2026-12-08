import re, subprocess
from pathlib import Path
d=Path('/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm20')
p=(d/'Fm20Stmts.lean').read_text()
rows=list(re.finditer(r'^theorem (\S+).*?:= by\s+sorry',p,re.M|re.S))
for tac in ['rfl','decide','simp','omega','grind','aesop']:
 # 用匿名 example 隔开草稿之间的依赖；保留与原稿一致的导入与局部变量。
 src=re.sub(r'^theorem \S+', 'example',p,flags=re.M)
 src=re.sub(r':= by\s+sorry',':= by '+tac,src)
 path=Path('Probe.lean');path.write_text(src)
 r=subprocess.run(['lean',str(path)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 (d/(tac+'.log')).write_text(r.stdout)
 errs=[int(m[1]) for m in re.finditer(r'^Probe.lean:(\d+):\d+: error:',r.stdout,re.M)]
 starts=[i+1 for i,s in enumerate(src.splitlines()) if s.startswith('example')]
 assert len(starts)==len(rows)==73
 results=[]
 for i,(st,row) in enumerate(zip(starts,rows)):
  en=(starts+[10000])[i+1]; ok=not any(st<=e<en for e in errs)
  results.append(row[1]+' '+('通过' if ok else '未通过'))
 assert errs and min(errs)>=starts[0],r.stdout[:500]
 (d/(tac+'.txt')).write_text('\n'.join(results)+'\n')
