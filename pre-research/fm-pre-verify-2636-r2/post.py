from pathlib import Path
import hashlib, json, re, subprocess, sys
def cmd(*args): return subprocess.check_output(args)
sha=sys.argv[1]
assert re.fullmatch('[0-9a-f]{40}',sha)
repo='Newchanlun/NewChanlun'
state=json.loads(cmd('gh','pr','view','2636','--repo',repo,'--json','headRefOid,headRefName,baseRefName,body'))
data=(state['body']+'\n').encode()
digest=hashlib.sha256(data).hexdigest()
print("发评前头、正文长度、摘要",state['headRefOid'],len(data),digest,flush=True)
assert (state['headRefOid'],state['headRefName'],state['baseRefName'])==('dc50ea726ed52eeab5741b63b15dc9564ddc0634','audit/fm-w4-wave1','main')
assert len(data)==13412 and digest=='353a613a483d09e54319a0f77a6e1d196b4f4a3ee4b953984c8fe26cf0ea73c7'
main=cmd('gh','api','repos/'+repo+'/git/ref/heads/main','--jq','.object.sha').decode().strip()
assert re.fullmatch('[0-9a-f]{40}',main)
print('远端 main',main,flush=True)
target=Path('posted-comment.md')
target.write_text(Path('COMMENT.md').read_text()+f'\n发评前读回的 PR 头、正文 13412 字节及约定的 SHA-256 均未变；远端 main 为 `{main}`。[镜像核验记录](https://github.com/{repo}/tree/{sha}/pre-research/fm-pre-verify-2636-r2)。\n')
print(cmd('gh','pr','comment','2636','--repo',repo,'--body-file',str(target)).decode().strip())
