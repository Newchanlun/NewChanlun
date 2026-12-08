from pathlib import Path
import re,json
s=Path('Fm30Stmts.lean').read_text()
prefix=s.split('/-! ## 一、')[0]
tail='end Chan.Proofs.KlineBasics\n'
Path('Defs30.lean').write_text(prefix+tail)
patterns=re.findall(r'^theorem (\w+)(.*?) := by\s+sorry',s,re.M|re.S)
assert len(patterns)==27
# 只用无定理的公共前缀；每个 example 独立，无草稿定理可援引。
meta=[]
for tac in ['rfl','decide','simp','omega','grind','aesop']:
    buf=prefix
    rows=[]
    for i,(name,body) in enumerate(patterns,1):
        start=buf.count('\n')+1
        buf+='example'+body+' := by '+tac+'\n\n'
        rows.append((i,name,start,buf.count('\n')))
    Path('Probe_'+tac+'.lean').write_text(buf+tail)
    meta=rows
Path('probes.json').write_text(json.dumps(meta,ensure_ascii=False,indent=1))
Path('WitnessKernel.lean').write_text(Path('Fm30Witnesses.lean').read_text().replace('sorry','decide +kernel'))
