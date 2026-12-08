from pathlib import Path
from hashlib import sha256
import subprocess as sp,json,sys
repo='Newchanlun/NewChanlun'
def get(*args):
 return sp.check_output(['gh',*args])
query='query { repository(owner:"Newchanlun",name:"NewChanlun"){ ref(qualifiedName:"refs/heads/main"){target{oid}} pullRequest(number:2646){headRefOid baseRefName body} } }'
for attempt in range(4):
 try:
  data=json.loads(get('api','graphql','-f','query='+query))['data']['repository']
  break
 except sp.CalledProcessError:
  if attempt==3: raise
main=data['ref']['target']['oid']
pr=data['pullRequest']
h=pr['headRefOid']; raw=(pr['body']+'\n').encode()
digest=sha256(raw).hexdigest()
print('main',main,'head',h,'base_branch',pr['baseRefName'],'body',len(raw),digest,flush=True)
if (h,pr['baseRefName'],len(raw),digest)!=('e956ca00062f2fe2e4c91ec65f814017b205a08e','main',3641,'dd591ac8d3ccb1b4888ac94faf9cbd1c3deba6d87d705fc0bf250b696d815085'):sys.exit(78)
mirror=sys.argv[1]
txt=Path('COMMENT.md').read_text()+f'\n发评前再次取得头与正文，仍是绑定头、3641 字节及约定的正文摘要；远端 main 为 `{main}`。[镜像中的核验记录](https://github.com/{repo}/blob/{mirror}/pre-research/fm-pre-verify-2646-r1/REPORT.md)。\n'
Path('POST.md').write_text(txt)
sp.run(['gh','pr','comment','2646','--repo',repo,'--body-file','POST.md'],check=True)

