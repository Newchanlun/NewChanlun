from pathlib import Path
import re,subprocess as sp,collections as C,difflib as D
from types import SimpleNamespace as NS
b=Path('build'); root=b/'checkout/formal_math'; src=b/'src'; pr=(b/'body').read_text()
def read(f):
 s=f.read_text(); stripped=re.sub(r'/\-.*?\-/|--[^\n]*',lambda m:'\n'*m[0].count('\n'),s,flags=re.S)
 ls=stripped.splitlines(); real=s.splitlines(); scope=[]; out=[]; anon=0
 for i,l in enumerate(ls):
  m=re.match(r'^(namespace|section|end)\b\s*(\S*)',l)
  if m:
   if m[1]=='end':
    if scope: scope.pop()
   else: scope.append(m[2] if m[1]=='namespace' else '')
  m=re.match(r'^(private )?(?:(theorem|lemma)\s+([^\s:({]+)|(example)\b)',l)
  if not m:continue
  if m[4]: anon+=1
  nm=m[3] or ('匿名'+str(anon)); full='.'.join([x for x in scope if x]+[nm])
  ls2=[l[m.end():]]
  for v in ls[i+1:]:
   if v and not v[0].isspace():break
   ls2.append(v)
  txt='\n'.join(ls2).strip()
  # 最外层的 := 引入证明。let 绑定的 := 不结束陈述。
  br=0;lets=0
  for tok in re.finditer(r'\blet\b|:=|[({\[⟨)}\]⟩]',txt):
   t=tok[0]
   if t in '([{⟨':br+=1
   elif t in ')]}⟩':br-=1
   elif br==0:
    if t=='let':lets+=1
    elif lets:lets-=1
    else:break
  typ=txt[:tok.start()]
  if t!=':=':print('解析待核',f.name,i+1)
  out.append(NS(n=nm,full=full,i=i+1,private=bool(m[1]),txt=typ,f=f))
 return out
files=[root.parent/p for p in sp.check_output(['git','-C',root.parent,'diff','--name-only','origin/main','HEAD'],text=True).splitlines()]
ds={f.stem:read(f) for f in files}; dest=[x for xs in ds.values() for x in xs]; dn={x.n:x for x in dest}
for f,ds0 in ds.items():print(f,len(ds0),sum(x.private for x in ds0))
print("同短名", [k for k,v in C.Counter(x.n for x in dest).items() if v>1])
pmap={}
for l in pr.splitlines():
 if l.startswith('| `'): 
  cells=l.split('|'); 
  if '历史' not in cells[1] and re.fullmatch(r' `\w+` ',cells[1]) and re.fullmatch(r' `\w+` ',cells[3]):pmap[cells[1].strip(' `')]=cells[3].strip(' `')
pmap.update(dict(zip('fromTowerClosing ordinaryUnconfirmed beforeCapUnconfirmed reachableOscillation canon flipReachable members link rew step folded repair saturated scanOrder orderedSub rejected start_lt_stop transR adjacent internal_reachable thm_second_branch_entry_always_none'.split(),'ofTowerStage_closingDir_eq carryNine_ordinary_unconfirmed carryNine_beforeCap_unconfirmed oscillationBuy_flip_reachable trendTower_canonical_valid trendFirstBuy_flip_reachable penPivots_subset_scanLocalFractals linkPivot_mem rewindPivots_mem stepPivots_mem foldl_stepPivots_mem penRepair_subset saturatePivots_subset scanFractalsFrom_pairwise_first sublist_of_pairwise_subset r9_internal_stack_tracking center_start_lt_stop chainStep_trans adjacent_iff_pairwise internal_reversal_reachable second_branch_entry_always_none'.split())))
pairs=[]
for f in [*sorted(src.glob('*/*.lean')),src/'2322/inventory/CloseoutWitnesses.lean']:
 xs=read(f); print(f,len(xs),sum(x.private for x in xs))
 for x in xs:
  if f.name=='Fm10dRegression.lean':
   t=re.search(r'^\| 第 '+str(x.i)+r' 行 \| [^|]+ \| `([^`]+)`',pr,re.M);n=t[1].split('.')[-1]
  elif x.n.startswith('匿名'):
   n='w24_prefix_values' if f.parent.name=='2322' else 'oscillationTower_canonical_valid'
  elif f.parent.name=='2322' and x.n in dn:n=x.n
  else:n=pmap.get(x.n,x.n)
  y=next(z for z in ds["Closeout2321Regressions"] if z.n==n) if f.parent.name=="2321" and f.name=="Regression.lean" else dn[n]; y=next((z for z in ds["Closeout2322Regressions"] if z.n==n),y) if f.name=="Regression.lean" and f.parent.name=="2322" else y; pairs.append((x,y))
unused=set(dn)-{y.n for x,y in pairs};print('无源定理',unused)
def norm(s):return re.sub(r'\s','',s)
with (b/'pairs').open('w') as g, (b/'diffs').open('w') as h:
 for x,y in pairs:
  eq=norm(x.txt)==norm(y.txt); print(x.f.relative_to(src),x.i,x.n,y.f.stem,y.i,y.n,eq,file=g)
  if not eq:
   print(x.f.relative_to(src),x.i,x.n,'=>',y.n,file=h)
   print('旧',x.txt.replace('\n',' '),file=h);print('新',y.txt.replace('\n',' '),file=h)
(b/'Axioms.lean').write_text(''.join('import '+'.'.join(f.relative_to(root).with_suffix('').parts)+'\n' for f in files)+''.join('#print axioms '+x.full+'\n' for x in dest if not x.private))
