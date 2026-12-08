import hashlib
import json
from pathlib import Path
from subprocess import check_output

repo = 'Newchanlun/NewChanlun'
pr = json.loads(check_output(['gh', 'pr', 'view', '2636', '--repo', repo, '--json', 'headRefOid,baseRefOid,baseRefName,body']))
body = pr.pop('body').encode('utf-8') + b'\n'
digest = hashlib.sha256(body).hexdigest()
print(pr)
print('正文字节',len(body),'正文 SHA-256',digest)
assert (pr['headRefOid'],pr['baseRefOid'],pr['baseRefName']) == ('dc50ea726ed52eeab5741b63b15dc9564ddc0634','6ee0c9cdf6ba31283d94883f2830aa833cde8109','main')
assert len(body)==14739 and digest=='29df4e9b9c5fc749c13a77a5263514c61c1f24bf5aed0dc91b99847b6b656edc'
assert body == Path('body-r3.md').read_bytes()
remote_main = check_output(['gh','api',f'repos/{repo}/git/ref/heads/main','--jq','.object.sha']).decode().strip()
print('发评前远端 main',remote_main)
