from pathlib import Path
import re,difflib,collections,json
FM=Path('checkout/formal_math')
src=list(Path('materials/fm-pre-2555-dir/Research2555').glob('*.lean'))+list(Path('materials/fm-pre-2555-audit').glob('*.lean'))+list(Path('materials/fm-pre-2555-audit/inventory/baseline').glob('*.lean'))
target=list(FM.glob('Chan/Proofs/DirectionReaders*.lean'))+list(FM.glob('ChanTest/Fm2555*.lean'))
def read(f):
 s=f.read_text()
 s=re.sub(r'/\-.*?\-/',lambda m:'\n'*m.group().count('\n'),s,flags=re.S)
 s=re.sub(r'--[^\n]*','',s)
 ns=[]; items={}; rec=None
 for n,l in enumerate(s.splitlines(),1):
  if l and not l[0].isspace() and re.match(r'(?:end|section|namespace|#|set_option|variable|open|private|noncomputable|def |abbrev |structure |lemma |theorem |example|@\[)',l):rec=None
  if l.startswith('namespace '):ns.append(l.split()[1])
  if l.startswith('end ') and ns and l.split()[1]==ns[-1]:ns.pop()
  m=re.match(r'^(private )?(def|abbrev|structure|theorem|lemma|example)\b\s*([^\s:(]+)?(.*)',l)
  if m:
   p,k,name,tail=m.groups();name=name or '<example>';rec={'f':f,'n':n,'q':'.'.join(ns+[name]),'name':name,'priv':bool(p),'k':k,'text':tail};items[n]=rec
  elif rec:rec['text']+='\n'+l
 return items
S={f.name:read(f) for f in src}; T={f.name:read(f) for f in target}; basefiles=list(FM.glob('Chan/Proofs/TowerCloseout.lean'))+list(FM.glob('ChanTest/Closeout2320Witnesses.lean'))
B={x['q']:x for f in basefiles for x in read(f).values()}
PR=Path('PR.md').read_text().splitlines()
tbl={}; mapped=set();pairs=[];errs=[]
for ln,l in enumerate(PR,1):
 m=re.match(r'^\| `(\w+\.lean):(\d+)(?:-(\d+))?` \|',l)
 if not m:continue
 f,n,r=m.groups();n=int(n);r=int(r or n)
 hits=[s for j,s in S[f].items() if n<=j<=r and s['k'] in ('theorem','example') or j==n and s['name'] in ('frame_t','frame_f')]
 if f!='AllAxioms.lean' and not hits:errs.append(('空来源',ln))
 for s in hits:
  assert s['q'] not in tbl
  d=re.search(r'`((?:Chan|ChanTest)/[^:]+):(\d+)`',l)
  if d:
   p,j=d.groups();t=T[Path(p).name][int(j)];dest=t['q'];assert dest not in mapped; mapped.add(dest)
   if ('`'+dest+'`') not in l:errs.append(('错误目标名',ln,dest))
   if ('`'+s['q']+'`') not in l:errs.append(('错误来源名',ln,s['q']))
   pairs.append((s,t))
  elif f.startswith('Baseline'):
   q=re.findall(r'`(Chan(?:Test)?\.[\w.]+)`',l)[-1];t=B[q];dest=q;pairs.append((s,t))
  else:dest='不另立：'+l.split('|')[-2].strip()
  tbl[s['q']]=(f,s['n'],dest,ln)
allsource=[s for ss in S.values() for s in ss.values() if s['k'] in ('theorem','example') or s['name'] in ('frame_t','frame_f')]
allsink=[s for ss in T.values() for s in ss.values() if (s['k']=='theorem' or s['name'] in ('frame_t','frame_f'))]
print('原件未对账',[(s['q'],s['n']) for s in allsource if s['q'] not in tbl]);print('入库未对账',[s['q'] for s in allsink if s['q'] not in mapped]);print('定位问题',errs)
out=['# 逐条来源对账','', '| 来源位置 | 声明 | 入库全名或不另立理由 | PR 正文行 |','|:--|:--|:--|--:|']
for q,(f,n,d,ln) in tbl.items():out.append(f'| {f}:{n} | `{q}` | {d} | {ln} |')
Path('对账表.md').write_text('\n'.join(out)+'\n')
def norm(x):return re.sub(r'\s','',x)
def sig(x):return re.split(r':=\s*(?:by\b|\n|$)|\swhere\b',x['text'],1)[0]
def words(x):return re.findall(r'[\w.?\x27]+|[^\s\w]',x)
of=open('logs/签名差异.txt','w')
for s,t in pairs:
 a,b=words(sig(s)),words(sig(t))
 if a!=b:
  ops=difflib.SequenceMatcher(None,a,b,autojunk=False)
  print(s['q'],t['q'],[(a[i:j],b[k:l]) for task,i,j,k,l in ops.get_opcodes() if task!='equal'],file=of)
def needed(x):return (x['k']=='theorem' and not x['priv']) or x['name'] in ('frame_t','frame_f')
mainpairs=[(s,t) for s,t in pairs if needed(t) and t['f'] in target]
def mod(f):return '.'.join(f.relative_to(FM).with_suffix('').parts)
imports='\n'.join('import '+mod(f) for f in target)
Path('scripts/axioms.lean').write_text(imports+'\n'+'\n'.join('#print axioms '+x['q'] for x in allsink if needed(x))+'\n')
Path('logs/pairs.json').write_text(json.dumps([(s['q'],t['q']) for s,t in pairs if not s['priv'] and s['k']!='example'],ensure_ascii=False))
