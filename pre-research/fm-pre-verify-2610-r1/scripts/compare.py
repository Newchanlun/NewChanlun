from pathlib import Path
import re, subprocess, json, difflib
R=Path('checkout')
def git(*args): return subprocess.check_output(['git','-C',R,*args],text=True)
H=git('rev-parse','HEAD').strip(); B='922986af6a5e4fe707e261bd48fec89e9b8a0c7c'
files=[R/f for f in git('diff','--name-only',B,H).splitlines()]
def clean(t):
 def spaces(m): return re.sub(r'[^\n]', ' ',m[0])
 return re.sub(r'(?s:/-.*?-/)|--[^\n]*',spaces,t)
def decl(files):
 out={}
 for f in files:
  t=clean(f.read_text())
  ns=re.search(r'^namespace (\S+)',t,re.M)
  decs=list(re.finditer(r'^(?:(?:noncomputable|private|protected) )?(theorem|def|abbrev|structure|inductive) (\S+?)(?=\s|:|$)',t,re.M))
  for i,m in enumerate(decs):
   seg=t[m.end():(decs[i+1].start() if i+1<len(decs) else len(t))]
   seg=re.split(r'^(?:end\b|section\b|universe\b|variable\b|#(?:check|print)|set_option|@\[|namespace\b|open\b)',seg,flags=re.M)[0]
   s=re.split(r':=\s*(?:by\b|rfl\b)',seg,maxsplit=1)[0] if m[1]=='theorem' else seg
   key=m[2]
   if key in out: print('重名',key)
   out[key]={'file':str(f),'line':t[:m.start()].count('\n')+1,'ns':ns[1] if ns else '', 'kind':m[1], 'text':s.strip(),'public':m[0].startswith('theorem')}
 return out
src=decl(Path('materials').rglob('*.lean')); dst=decl(files)
def norm(s): return ' '.join(s.split())
delta=[]; same=[]
for k,x in src.items():
 if k not in dst: print('源独有',k);continue
 y=dst[k]
 if norm(x['text'])!=norm(y['text']):
  delta.append(k)
  print('\n',k,x['kind'],x['public'])
  for d in difflib.unified_diff(norm(x['text']).split(),norm(y['text']).split(),n=1):
   print(d,end='\n' if not d.endswith('\n') else '')
 else: same.append(k)
print('入库独有',set(dst)-set(src));print('差异',delta)
print('相同',len(same),'其中公开定理',sum(src[k]['public'] for k in same))
rows=re.findall(r'^\| (?:研究|独审) \| `([^`]+)` \| `([^`]+)` \| `([^`]+)` \| `([^`]+)` \|$',Path('PR正文.md').read_text(),re.M)
actual=set()
for k,x in src.items():
 if x['public']:
  y=dst[k]
  assert y['public']
  actual.add((Path(x['file']).name,x['ns']+'.'+k,str(Path(y['file']).relative_to(R)),y['ns']+'.'+k))
print('去向行',len(rows),'应有',len(actual),'漏行',actual-set(rows),'多行',set(rows)-actual)
dstkeys=[k for k,y in dst.items() if y['public']]
print('入库公开定理',len(dstkeys))
Path('logs/陈述对照.json').write_text(json.dumps([{ '名称':k, '材料':src[k], '入库':dst[k], '忽略空白相同':k in same } for k in dstkeys],ensure_ascii=False,indent=2))
Path('logs/类型.txt').write_text('\n'.join(f"{Path(y['file']).stem}:{y['line']} {k} {y['text']}\n" for k,y in dst.items() if y['public']))
