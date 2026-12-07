from pathlib import Path
import re
root=Path(__file__).resolve().parent/'build/formal_math'
for f in root.rglob('*.lean'):
    if '.lake' in f.parts or not f.relative_to(root).parts[0].startswith('Chan'): continue
    t=f.read_text()
    t=re.sub(r'/\-.*?\-/','',t,flags=re.S)
    for m in re.finditer(r'(?m)^[^\n]*?\b(?:theorem|lemma)\s+(\S+)\s+',t):
        body=m[1]+' '+t[m.end():].split(':=',1)[0]
        if re.search(r'(?:\b(?:Bar |[cC]oreHull |Quantizer|RelPos|gapUp|gapDown|overlaps|hullInterval|overlapsList|relPos|interInterval|toNonemptyInterval|ofNonemptyInterval)\b|\.strictUp\b|\.contains\b)',body):
            print(f.relative_to(root), ' '.join(body.split())[:420])

