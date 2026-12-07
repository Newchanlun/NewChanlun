from pathlib import Path
import re,subprocess,yaml,json,collections
root=Path(__file__).resolve().parent.parent
repo=root/'src'
def git(*a): return subprocess.check_output(['git','-C',str(repo),*a])
b='cf482eae3b411769f6e7de4813453fdbf59e94ec'
h='6b19dd4d8bb432b02abfa7053a1b18d7db622b29'
names=['formal_math/Chan/Defs/Base/Segment.lean','formal_math/formalization.yaml','formal_math/HISTORY.md']
def blob(r,p): return git('show',r+':'+p)
pairs={p:[blob(x,p) for x in (b,h)] for p in names}
print(git('diff','--numstat',b,h).decode(),git('merge-base',b,h).decode(),sep='')
print('声明锁',git('diff',b,h,'--','formal_math/statement-lock.json')==b'')
def strip(data):
 # 去掉行注释与有嵌套的块注释，保留字符串与其余原字节。
 out=bytearray(); i=0; level=0
 while i<len(data):
  if data[i:i+2]==b'/-': level+=1;i+=2
  elif level and data[i:i+2]==b'-/':level-=1;i+=2
  elif level:i+=1
  elif data[i:i+2]==b'--':
   j=data.find(b'\n',i);i=len(data) if j<0 else j
  elif data[i]==34:
   j=i+1
   while data[j]!=34:j+=2 if data[j]==92 else 1
   out.extend(data[i:j+1]);i=j+1
  else:out.append(data[i]);i+=1
 assert level==0
 return bytes(out)
old,new=map(strip,pairs[names[0]])
for label,fn in [('剥注释',lambda x:x),('规范化',lambda x:b'\n'.join(i.rstrip() for i in x.splitlines() if i.strip())+b'\n')]:
 a,c=fn(old),fn(new);print(label,len(a),len(c),a==c);assert a==c
body=(root/'logs/PR正文.md').read_text()
snips=re.findall(r'```text\n([^\n]+)\n```',body)
assert len(snips)==14
for path in names:
 a,c=pairs[path];ss=snips[:2] if path==names[0] else snips[2:]; misses=[]
 for j,(o,n) in enumerate(zip(ss[::2],ss[1::2])):
  ob,nb=o.encode(),n.encode(); print(path,j+1,'摘前',a.count(ob),'摘后',c.count(nb))
  if a.count(ob)==1:a=a.replace(ob,nb,1)
 print('原字节依摘录替换能否完全重建',a==c)
ym=[]
for i,rev in enumerate([b,h]):
 d=yaml.safe_load(pairs[names[1]][i]); index={x['id']:x for x in d}; ym.append(index); hist=pairs[names[2]][i].decode()
 hh=dict(re.findall(r'^- \*\*(B-\d+)\*\*（[^）]+）：(.+)$',hist,re.M))
 norm=lambda s:s.replace('`','').replace('**','')
 assert len(d)==len(index)==46
 H={x['id']:norm(x['history_revision']) for x in d if x.get('history_revision')}
 assert H=={k:norm(v) for k,v in hh.items()} and len(H)==35
 print(rev,'台账',len(d),'历史',len(H))
a,c=ym; dif=[(k,f) for k in a for f in a[k].keys()|c[k].keys() if a[k].get(f)!=c[k].get(f)]
print('字段差',dif); assert dif==[(f'B-{i}','history_revision') for i in (1,4,11,18)]
blog=repo/'docs/chanlun/text/blog'
q=0
for row in c.values():
 for ct in row.get('citations',[]):
  m=re.fullmatch(r'(\d+):(\d+)',str(ct.get('cite','')))
  if not m or not ct.get('quote'):continue
  key,num=m.groups();p,=blog.glob(f'{int(key):03}-*.md');line=p.read_text().splitlines()[int(num)-1];assert ct['quote'] in line;q+=1
print('逐行逐字匹配引文',q)
answer=next(blog.glob('078-*')).read_text().splitlines()[205];pos=answer.index('=='); ans=answer[pos+2:]; print('问答界',pos,'回答字符',len(ans),'正文界',next(i for i,x in enumerate(next(blog.glob('078-*')).read_text().splitlines(),1) if '↑正文' in x))
assert next(o['quote'] for o in c['B-6']['citations'] if o['cite']=='078:206')==ans
assert snips[1]=='[二级旁证 078:206] '+ans+' -/'
roots=['Chan','ChanTest','ChanDyn','ChanExplore','ChanChallenge']
files=[]
for d in roots:
 ls=git('ls-tree','-r','--name-only',b,'formal_math/'+d).decode().splitlines(); f=[p for p in ls if p.endswith('.lean')]; files+=f;print(d,len(f))
assert len(files)==125
# 逐个读取五个目录全部文件，包括证明与见证；用主题词定位同名及不同名近邻
terms=r'earlyTimingPullback|blockExtWithin|反向跳空|长前枢|超过九段|GlobalPref|单层让位|regroupRule|dropRule|标签优先|重叠标签|优先次序|InternalScopeMode|confirmedWholeEntry|confirmedCaseWith|BreakoutRetest|allowGapLeave|useExitEndpoint|firstExit|thirdGeometry|Decomposition|closingAtBase'
with (root/'logs/search.txt').open('w') as out:
 for p in files:
  for n,l in enumerate(blob(b,p).decode().splitlines(),1):
   if re.search(terms,l,re.I):out.write(f'{p}:{n}:{l}\n')
# 从六段补记中剔除原有文字，避免词边界和自动 diff 错删绑定的标识符
updates=[snips[i] for i in (5,7,9,11,13)]
updates=[s[s.index('依 #2296 封闸'):] for s in updates]
fqs=sorted(set(re.findall(r'(?:ChanTest|Chan)(?:\.[A-Za-z0-9_?]+)+',' '.join(updates))))
print('补记全名',len(fqs)); lock=json.loads(blob(h,'formal_math/statement-lock.json'))
for x in ['Chan.Defs.Dynamics.ConsolDiv','Chan.Defs.Dynamics.DivGeometry.consolWindowPair','Chan.Defs.Dynamics.DivGeometry.confirmedCase?','Chan.Defs.Dynamics.trendEndClassify','Chan.Defs.Level.carryNineRule','Chan.Defs.Level.cleanSplitRule']:print('入锁',x,x in lock)
ri=root/'scripts/Names.lean'
imports=['import Chan.Defs.Alt.Basic', 'import Chan.Defs.Base.Segment', 'import Chan.Defs.Center.Center', 'import Chan.Defs.Level.Rule', 'import Chan.Defs.Level.Tower', 'import Chan.Defs.Level.Canonical', 'import Chan.Defs.Level.CarryNine', 'import Chan.Defs.Level.CleanSplit', 'import Chan.Defs.Limits.Liveness', 'import Chan.Defs.Signal.Phase', 'import Chan.Defs.Signal.Points', 'import Chan.Defs.Dynamics.Divergence', 'import Chan.Proofs.TowerCloseout', 'import Chan.Proofs.CanonicalTowerBase', 'import Chan.Proofs.CleanSplitRelations', 'import Chan.Proofs.DirectionReadersStructure', 'import Chan.Proofs.DivergenceLimitsExtremeRef', 'import Chan.Proofs.DivergenceLimitsInternalBranch', 'import ChanTest.Closeout2320Regressions', 'import ChanTest.CleanSplitWitnesses', 'import ChanTest.Fm2556ExtremeRefWitnesses', 'import ChanTest.Fm2556InternalBranchWitnesses']
with ri.open('w') as f:
 f.write('\n'.join(imports)+'\n')
 for x in fqs:f.write('#check @'+x+'\n')
 f.write('open Chan.Defs.Signal Chan.Defs.Alt\n#check @Seg.mk\n#check @Chan.Defs.Base.parseSegments\n#check fun (d : Decomposition Int) => d.closingDir?\n#check BreakoutRetest (P := Int) (allowGapLeave := true) (useExitEndpoint := false)\n')
 f.write('open Chan.Proofs.DivergenceLimitsInternalBranch in\n#check (InternalScopeMode.prevStop : InternalScopeMode)\n')
print('探针',ri.name)
