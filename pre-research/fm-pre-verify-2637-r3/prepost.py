import hashlib,json,sys
from pathlib import Path
p=json.load(sys.stdin)
h=p['head']['sha']
b=(p['body']+'\n').encode()
digest=hashlib.sha256(b).hexdigest()
print('head',h,'base_branch',p['base']['ref'],'main',p['base']['sha'],'bytes',len(b),'sha256',digest)
assert h=='69eba28b275f6512b3423a0a5cc75033322d4752' and p['base']['ref']=='main'
assert b==Path('body.md').read_bytes() and len(b)==13063 and digest=='759802490f7eed07799dd823d12f1156113b1999daec66f217e530665e420269'
