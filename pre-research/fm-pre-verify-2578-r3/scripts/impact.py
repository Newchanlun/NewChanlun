import subprocess,json,yaml,re
from pathlib import Path
def blob(ref,p):
 return subprocess.check_output(['git','-C','checkout','show',ref+':'+p])
pr=set(Path('logs/pr-paths.txt').read_text().splitlines())
delta=dict(l.split('\t')[::-1] for l in Path('logs/main-paths.txt').read_text().splitlines())
assert len(pr)==5 and len(delta)==30 and not pr.intersection(delta)
a,b=[json.loads(blob(r,'.github/devskim-reviewed-1488.json')) for r in ['HEAD^1','HEAD']]
old,new=[x.pop('files') for x in [a,b]]
assert a==b and new[:len(old)]==old and len({x['path'] for x in new})==len(new)
for x in new[len(old):]:
 print('新增豁免',x['path'],len(x['results']))
 assert x['path'] in delta
assert not pr.intersection(x['path'] for x in new)
def norm(v):return v.replace('`','').replace('**','')
y={x['id']:norm(x['history_revision']) for x in yaml.safe_load(blob('HEAD','formal_math/formalization.yaml')) if x['history_revision']}
h={k:norm(v) for k,v in re.findall(r'^- \*\*(B-\d+)\*\*（[^）]*）：(.+)$',blob('HEAD','formal_math/HISTORY.md').decode(),re.M)}
assert y==h and len(h)==35
print('两账逐条一致',len(h))
