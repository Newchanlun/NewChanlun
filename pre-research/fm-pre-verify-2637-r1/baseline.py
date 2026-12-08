from pathlib import Path
import re,subprocess as s,difflib,json
M=Path('/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2637-r1')
B='d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d'
def git(*args):return s.check_output(['git',*args])
drafts=['ca37593bd1d3633a744fb38c7d7f611dbc8131b8','c16c5d9a2cd661aeec3c69fe44473f65f0206f37','687e41e240c66c46b5c24e1af9b5a5cf4a26873c']
reports=['6bb2bb60626811f8c15a4ab345afd9743ee1f434','61d1ce7b8ab9fc525f74a17bddc8de52b3219fae','6ec13984ab77982801fb7c89014b05716ff4db75']
with (M/'draftdiff.log').open('w') as f:
 for a,sha in enumerate(drafts,83):
  names=git('ls-tree','-r','--name-only',sha,'pre-research/fm-pre-w4-audit-draft-fm'+str(a)+'/draft').decode().splitlines()
  for p in Path('../files').read_text().splitlines():
   if ('Fm'+str(a)) not in p:continue
   orig,=[n for n in names if Path(n).name==Path(p).name]
   old=git('show',sha+':'+orig);new=Path(p).read_bytes()
   print(p,len(new.splitlines()),len(re.findall(rb'^theorem ',new,re.M)),('相同' if old==new else '不同'),file=f)
   if old!=new:f.writelines(difflib.unified_diff(old.decode().splitlines(True),new.decode().splitlines(True),n=0))
  report='pre-research/fm-pre-w4-audit-verify-fm'+str(a)+'/REPORT.md'
  (M/f'prior{a}.log').write_bytes(git('show',reports[a-83]+':'+report))
  f.flush()
d=git('show',B+':formal_math/formalization.yaml').decode()
groups=list(re.finditer(r'(?m)^- id: "(B-(\d+))"',d))
with (M/'groups.log').open('w') as f:
 for i,m in enumerate(groups):
  if int(m[2])<15:continue
  body=d[m.end():groups[i+1].start() if i+1<len(groups) else None]
  print(m[1],file=f)
  for k in ['title','exact_proposition','literal_lean_defs']:
   a=re.search('(?m)^  '+k+':.*(?:\n    [^\n]*)*',body)
   if a:print(a[0],file=f)
for rec in Path('formal_math/sources/cases/fm60a/author-statements/kernel-cases.jsonl').read_text().splitlines():
 o=json.loads(rec)
 print(list(o) if not isinstance(o,dict) else str(o)[:140])

