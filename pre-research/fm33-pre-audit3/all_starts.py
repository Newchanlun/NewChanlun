from pathlib import Path
import re,collections
D=Path('logs')
def tally(files,nmask):
 results=collections.defaultdict(collections.Counter)
 for p in files:
  text=p.read_text().splitlines()
  if p.name.startswith(('starts-up','starts-down','enum-up','enum-down')): assert len(text)==9,p
  else: assert len(text)==1,p
  for l in text:
   assert not l.startswith('FAIL'),l
   rows={k:int(v) for k,v in re.findall(r'(\w+)=(\d+)',l)}
   n=rows.pop('n')
   if n in nmask: results[n].update(rows)
 return results
def cols(source):
 files=sorted(D.glob(source+'-up*'))+sorted(D.glob(source+'-down*')); assert len(files)==8
 return files
def merge(tag,mask):
 rd=tag=='random'
 e=sorted(D.glob('enum-random-*')) if rd else cols('enum')
 x=sorted(D.glob('starts-random-*')) if rd else cols('starts')
 base=tally(e,mask); new=tally(x,mask); assert set(base)==set(new)==set(mask)
 trips=comps=badA=badB=0
 for n in mask:
  a,b=base[n],new[n]; num=a['distinct' if rd else 'chains']
  assert b['chains']==num
  assert a['badA']==a['badB']==a['badNonzero']==b['badA']==b['badB']==0
  c=b['newlyChecked']+(a['checkStart0']+a['checkNonzero'] if rd else a['comparisonsPerModel'])
  assert c==num*(n+1)**2,(n,c,num)
  trips+=num; comps+=c
 print(tag,'pens',min(mask),max(mask),'chains',trips,'all k=0..n and start=0..n; checked per model',comps,'M4a bad=0 M4b bad=0')
merge('exhaustive',range(4,12)); merge('random',range(12,21)); merge('exhaustive',range(3,11)); merge('random',range(11,20))
