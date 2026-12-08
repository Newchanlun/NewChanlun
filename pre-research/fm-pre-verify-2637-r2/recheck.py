from pathlib import Path
from subprocess import check_output
import hashlib,json,sys
r='Newchanlun/NewChanlun'
pr=json.loads(check_output(['gh','pr','view','2637','--repo',r,'--json','headRefOid,baseRefName,body']))
b=(pr['body']+'\n').encode()
digest=hashlib.sha256(b).hexdigest()
print(pr['headRefOid'],pr['baseRefName'],len(b),digest)
ok=(pr['headRefOid']=='05352f98e8ecba6f5c013ce3e626a69a597daea4' and pr['baseRefName']=='main' and len(b)==13063 and digest=='759802490f7eed07799dd823d12f1156113b1999daec66f217e530665e420269' and b==(Path(__file__).parent/'BODY.md').read_bytes())
if not ok:sys.exit('头或正文已改变，停止发评')

