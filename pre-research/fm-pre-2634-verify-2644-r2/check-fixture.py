from pathlib import Path
import json
rows=[json.loads(x) for x in Path('/var/tmp/fm-pre-2634-verify-2644-r2/logs/fixture.jsonl').read_text().splitlines()[1:]]
D={q['theorem'].split('.')[-1]:q for q in rows if '.ReviewR2.' in q['theorem']}
assert set(D)=={'zAnchor','mHop','aLeaf','mixed','transformed'}, D.keys()
for n,q in sorted(D.items()):
 print(n,q['status'],q.get('group'),q.get('via'))
assert D['mixed']['status']!='redundant'
assert not(D['transformed']['status']=='redundant' and D['transformed'].get('via'))
a=D['zAnchor']
group=a['theorem']+'#'+str(a['premise']['index'])
assert a['via'] is None
for n in ['zAnchor','mHop','aLeaf']:
 assert D[n]['group']==group and D[n]['status']=='redundant'
for n,callee in [('mHop','zAnchor'),('aLeaf','mHop')]:
 q=D[callee]
 assert D[n]['via']==[dict(callee=q['theorem'],index=q['premise']['index'],premise=q['premise']['name'])]

