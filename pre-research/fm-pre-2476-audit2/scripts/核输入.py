from pathlib import Path
import re,subprocess,os,difflib,sys
git=lambda *a:subprocess.check_output(['git','-C',os.environ['R'],*a])
A=Path(os.environ['A']);F=Path(os.environ['F']);b='405fb24662acd41e689149b9f3dd318ab6b2e6e9';h=git('rev-parse','origin/main').decode().strip()
tracked=set(git('ls-tree','-r','--name-only',b,'formal_math/').decode().splitlines())
with open('logs/字节.log','w') as o:
 n=0
 for p in sorted((A/'formal_math').rglob('*')):
  if p.is_file() and (s:=str(p.relative_to(A))) in tracked:
   assert p.read_bytes()==git('show',b+':'+s),s
   print('相同',s,file=o);n+=1
 print('主干副本',n,'固定提交整个包',len(tracked),file=o)
 print(git('diff','--name-status',b,h,'--','formal_math/').decode(),file=o)
def decl(text,name):
 a=re.search(r'^(?:def|inductive) '+re.escape(name)+r'(?=\s|\().*?(?=\n\s*\n|\Z)',text,re.S|re.M);return a[0]
new=(A/'formal_math/ChanExplore/CleanSplit2476/Defs.lean').read_text()
with open('logs/规则字节差.log','w') as o:
 for key,names in [('Nine','ValidTriSplit validTriSplits hasSeedIn triHullsOverlap'),('Regroup','firstRegroupSplit? RegroupState stepRegroupState walkRegroupState evalRegroupState regroupClass regroupScore regroupConfirmed regroupRule'),('DropNine','DropState stepDropState walkDropState evalDropState dropClass dropScore dropConfirmed dropRule')]:
  old=(F/f'NEW4/ChanExplore/{key}.lean').read_text()
  for name in names.split():
   x,y=decl(old,name),decl(new,name);print(name,'相同' if x==y else '不同',file=o)
   if x!=y:print('\n'.join(difflib.unified_diff(x.splitlines(),y.splitlines(),lineterm='')),file=o)
w=(A/'formal_math/ChanExplore/CleanSplit2476/Witnesses.lean').read_text()
with open('logs/见证输入.txt','w') as o:
 for m in re.finditer(r'def (wC\w+) : List Nat :=\s*\[([\d,\s]+)\]',w):print(m[1],*re.findall(r'\d+',m[2]),file=o)
 for m in re.finditer(r'def (wC\w+) : List \(Seg Nat\) :=\s*segsOfSpecs \[(.*?)\]',w,re.S):
  vals=re.findall(r'\((true|false), (\d+), (\d+)\)',m[2]);print('规格',*(' '.join([str(int(v=='true')),l,h]) for v,l,h in vals),file=o)
