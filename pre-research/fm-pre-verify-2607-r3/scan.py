from pathlib import Path
import json, subprocess as sp, re
root=Path(__file__).resolve().parent
repo=Path("/Volumes/AgentStorage/fm/work/verify-2607-r3")
d=repo.parent/'verify-2607-r3-devskim'
src=d/'changed'; allfiles=d/'identity'
b="a12c0e897f0361073503f9b34d051be8c5631173"; h="42fba2571d54e66ead584f25156190d3bea9fcdc"
def git(*a): return sp.check_output(['git','-C',repo,*a])
def extract(to,p):
    assert not p.startswith(('formal/','/')) and '..' not in Path(p).parts
    dest=to/p; dest.parent.mkdir(parents=True,exist_ok=True); dest.write_bytes(git('show',h+':'+p))
changed=git('diff','--name-only','-z',b,h).decode().strip('\0').split('\0')
allow_name='.github/devskim-reviewed-1488.json'
allow=json.loads(git('show',h+':'+allow_name))
for p in changed: extract(src,p)
for item in allow['files']: extract(allfiles,item['path'])
extract(allfiles,allow_name)
workflow=(repo/'.github/workflows/devskim.yml').read_text()
ignore=re.search(r'^\s*"([*][*]/\.git/[*][*],[^"\n]+)"',workflow,re.M)[1]
sarif=src/'devskim-results.sarif'
with (root/'scan.log').open('w') as out:
    sp.run(['docker','run','--pull=never','--rm','--network=none','-v',f'{src}:/workspace','-w','/workspace','devskim-scanner:1.0.90','/workspace','/workspace/devskim-results.sarif',ignore],check=True,stdout=out,stderr=sp.STDOUT)
args=['--sarif',str(sarif),'--false-positives',str(allfiles/allow_name),'--source-root',str(allfiles)]
fp=json.loads(sp.check_output(['python3',repo/'scripts/devskim_reviewed_false_positives.py',*args]))
baseline=repo/'.github/devskim-baseline.json'
basekeys=set(json.loads(baseline.read_text())['findings'])
counts={}
for run in json.loads(sarif.read_bytes())['runs']:
    for item in run['results']:
        key=item['locations'][0]['physicalLocation']['artifactLocation']['uri']
        counts[key]=counts.get(key,0)+1
print('逐文件原始结果',counts,'精确排除',fp['excluded_results'],'基线外新增',len(set(fp['keys'])-basekeys),flush=True)
with (root/'devskim-gate.log').open('w') as out:
    sp.run(['bash',repo/'scripts/devskim_sarif_gate.sh',*args,'--scanner-outcome','success','--artifact-name','devskim-sarif','--artifact-outcome','success','--retention-days','14','--expected-tool-name','devskim','--expected-tool-version','1.0.90+fb2d676ce4','--baseline',baseline],stdout=out,check=True)
print('门脚本退出 0')
