from pathlib import Path
import subprocess as s,hashlib,json,sys
D=Path(__file__).parent
repo='Newchanlun/NewChanlun'
H='7171ee197302ab0a101903ffd29b2ff4ec73a53e'
h,b=s.check_output(['gh','pr','view','2617','--repo',repo,'--json','headRefOid,baseRefName','-q','[.headRefOid,.baseRefName]|@tsv']).decode().strip().split('\t')
body=s.check_output(['gh','pr','view','2617','--repo',repo,'--json','body','-q','.body'])
d=hashlib.sha256(body).hexdigest()
if h!=H or b!='main' or d!='6384e0e3377fc3c2211fa735e92c8704c1bda28cf72157d1f02a553f908054d1' or len(body)!=15445:
 sys.exit(f'停止：当前头 {h}，目标分支 {b}，正文 {len(body)} 字节，SHA-256 {d}。')
mirror=sys.argv[1]
if len(mirror)!=40 or not all(x in 'abcdef0123456789' for x in mirror):sys.exit('无有效镜像提交')
main=s.check_output(['gh','api','repos/'+repo+'/git/ref/heads/main','--jq','.object.sha']).decode().strip()
print('镜像提交',mirror,'发评前远端 main',main,flush=True)
tail=f'\n发评前复读 PR 头及正文，与上述绑定相同。远端 main：`{main}`。\n[核验证据镜像](https://github.com/{repo}/tree/{mirror}/pre-research/fm-pre-verify-2617-r1)，提交 `{mirror}`。\n'
f=D/'post-final.md'
result='RESULT: BLOCK，head 7171ee197302ab0a101903ffd29b2ff4ec73a53e，base 47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295，patch-id 6781555745278e90b69a33a53a9b61816fb789c9'
f.write_text((D/'REPORT.md').read_text()+tail+'\n'+result+'\n')
s.run(['gh','pr','comment','2617','--repo',repo,'--body-file',str(f)],check=True)

