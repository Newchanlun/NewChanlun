from pathlib import Path
from hashlib import sha256
import json,re,subprocess as sp,sys,time
mirror=sys.argv[1]
assert re.fullmatch('[0-9a-f]{40}',mirror)
repo='Newchanlun/NewChanlun'
query='{repository(owner:"Newchanlun",name:"NewChanlun"){ref(qualifiedName:"refs/heads/main"){target{oid}} pullRequest(number:2646){headRefOid baseRefName body}}}'
for i in range(5):
 p=sp.run(['gh','api','graphql','-f','query='+query],capture_output=True)
 if p.returncode==0:break
 time.sleep(i+1)
else:sys.exit('读取最终头和正文失败，未发评')
d=json.loads(p.stdout)['data']['repository']
main=d['ref']['target']['oid']; pr=d['pullRequest']
actual=(pr['body']+'\n').encode()
digest=sha256(actual).hexdigest()
snapshot={'main':main,'head':pr['headRefOid'],'base_branch':pr['baseRefName'],'bytes':len(actual),'body_sha256':digest}
print(snapshot,flush=True)
if (pr['headRefOid'],pr['baseRefName'],len(actual),digest)!=('396e3232616b7fea5cf39b066b63e27ef42913ef','main',4347,'d21a5b76bd0af79ce69e067a1f608ee4ec15f20f08b4639a137ce270d083e7d2') or actual!=Path('pr-body.md').read_bytes():
 sys.exit('绑定改变，未发评')
post=Path('REPORT.md').read_text()+f'\n发评前读回：头与绑定相同；正文 4347 字节，SHA-256 为 `{digest}`；同次查询的远端 main 为 `{main}`。[镜像核验记录](https://github.com/{repo}/blob/{mirror}/pre-research/fm-pre-verify-2646-r2/REPORT.md)。\n'
Path('COMMENT.md').write_text(post)
p=sp.run(['gh','pr','comment','2646','--repo',repo,'--body-file','COMMENT.md'],capture_output=True)
if p.returncode:sys.exit('gh pr comment 未报告成功，先查 PR 实际评论再决定，不自动重发')
print(p.stdout.decode().strip())
