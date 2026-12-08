from pathlib import Path
from hashlib import sha256
import json,subprocess as sp,sys
repo='Newchanlun/NewChanlun'
pr=['gh','pr','view','2621','--repo',repo]
d=json.loads(sp.check_output(pr+['--json','headRefOid,headRefName,baseRefName,baseRefOid,body']))
# gh -q .body 在原始正文字串后另加一个换行。
body=(d['body']+'\n').encode()
print('发评前远端 main：'+d['baseRefOid'])
print('头：'+d['headRefOid']+'；正文字节：'+str(len(body))+'；SHA-256：'+sha256(body).hexdigest())
if d['headRefOid']!='1bcce746b8c4c419299472561f1a925aa3f0fb88' or d['baseRefName']!='main' or d['headRefName']!='proof/fm-w3-rhythm-timeline':
    sys.exit('绑定已改变，未发评')
if body!=Path('正文.md').read_bytes() or len(body)!=9840 or sha256(body).hexdigest()!='68279809ebff1dcb034f9897738a134959c7dc5d36bba1f7ac84e09956dab8d4':
    sys.exit('正文已改变，未发评')
if d['baseRefOid']!='eada287b647bdebdf77bff5877e7a50d576484f3':
    sys.exit('更新远端主干观察后再发评')
