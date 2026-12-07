from facts import D,H,B,P
import json
import re
import subprocess
import sys
repo='Newchanlun/NewChanlun'
mirror=sys.argv[1]
assert re.fullmatch('[0-9a-f]{40}',mirror)
report=(D/'REPORT.md').read_text()
assert '{结论}' not in report and '{原始行}' not in report
assert '第二轮独立核验：PASS。' in report
pr=json.loads(subprocess.check_output(['gh','pr','view','2617','--repo',repo,'--json','headRefOid,headRefName,baseRefName,body']))
assert pr['headRefOid']==H and pr['headRefName']=='proof/fm-w3-foundation-batch2' and pr['baseRefName']=='main',('头或分支已变',pr['headRefOid'])
assert (pr['body']+'\n').encode()==(D/'body.md').read_bytes(),'正文与核验快照不符，停止发评'
main=subprocess.check_output(['gh','api','repos/'+repo+'/git/ref/heads/main','--jq','.object.sha']).decode().strip()
assert re.fullmatch('[0-9a-f]{40}',main)
print('发评前远端 main：'+main,flush=True)
state='，与绑定基线一致' if main==B else '，主干已前进，本结论仍绑定上述基线'
report+=f'\n发评前复读的头与正文未变。远端 \x60main\x60：\x60{main}\x60{state}。[本轮证据镜像](https://github.com/{repo}/tree/{mirror}/pre-research/fm-pre-verify-2617-r2)：\x60{mirror}\x60。\n'
report+=f'\nRESULT: PASS，head {H}，base {B}，patch-id {P}\n'
(D/'post-final.md').write_text(report)
subprocess.run(['gh','pr','comment','2617','--repo',repo,'--body-file',str(D/'post-final.md')],check=True)

