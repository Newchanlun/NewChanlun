from pathlib import Path
import re,json
src=Path('Fm13Stmts.lean').read_text()
head=src[:src.index('/-!')]
decls=re.findall(r'^theorem (\w+)(.*?)(?= := by sorry)',src,re.M|re.S)
assert len(decls)==27
lines=head.splitlines()
spans=[]
for name,signature in decls:
    for tactic in ['rfl','decide','simp','omega','grind','aesop']:
        lo=len(lines)+1
        lines+=('example'+signature+' := by\n  '+tactic).splitlines()
        spans.append([lo,len(lines),name,tactic])
        lines.append('')
lines.append('end Chan.Proofs.HistoryBasics')
Path('Probes.lean').write_text('\n'.join(lines)+'\n')
Path('spans.json').write_text(json.dumps(spans))
