import json
from pathlib import Path
spans=json.loads(Path("spans.json").read_text())
diags=[json.loads(l) for l in Path("probe.log").read_text().splitlines()]
assert not any('maximum number of errors' in d['data'] or 'unknown tactic' in d['data'].lower() for d in diags)
errors=[d['pos']['line'] for d in diags if d['severity']=='error']
assert all(sum(lo<=n<=hi for lo,hi,_,_ in spans)==1 for n in errors)
result={}
for lo,hi,name,tac in spans:
    result.setdefault(name,[])
    if not any(lo<=n<=hi for n in errors):
        result[name].append(tac)
assert len(result)==27
Path('probes.json').write_text(json.dumps(result,indent=2)+'\n')
print({k:v for k,v in result.items() if v})
