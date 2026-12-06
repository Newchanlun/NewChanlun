from pathlib import Path
import re
research=Path('research/Dual2493'); baseline=Path('baseline/Chan/Proofs')
for rp,bp in [('PartB2InterfaceLaws','InterfaceLaws'),('PartB2CanonicalTower','CanonicalTowerExistence'),('PartB2History','CanonicalTowerHistory')]:
 a=(research/(rp+'.lean')).read_text();b=(baseline/(bp+'.lean')).read_text()
 expr=r'(?ms)^(?:(?:private|protected|noncomputable) )?(?:theorem|abbrev|def) (\w+)(.*?)(?= :=| where)'
 def headers(t):
  return {m[1]:m[0] for m in re.finditer(expr,re.sub(r'/-(?:(?!-/).)*-/','',t,flags=re.S))}
 aa,bb=headers(a),headers(b)
 diff=[n for n in aa.keys()&bb.keys() if aa[n]!=bb[n]]
 print(rp,'对照',bp,'同名',len(aa.keys()&bb.keys()),'新加辅助名',sorted(aa.keys()-bb.keys()),'失去名称',sorted(bb.keys()-aa.keys()),'有字节差的声明头',sorted(diff))
 if bp=='InterfaceLaws':
  for n in ['LawContracts','LawSeeded','LawOrderInvariant','LawMirrorInvariant','LawStable']:
   def body(t):return re.search('(?ms)^def '+n+r'\b.*?(?=\n\n)',t)[0]
   print(n,'定义全文逐字相同',body(a)==body(b))
