import hashlib,json,sys
from pathlib import Path
p=json.load(sys.stdin)
data=(p['body']+'\n').encode()
assert p['headRefOid']=='3d41ce2a727127a7068b85c2ec1b55c929cd5c78',p['headRefOid']
assert p['baseRefName']=='main'
assert data==(Path(__file__).parent/'pr-body.log').read_bytes()
digest=hashlib.sha256(data).hexdigest()
assert digest=='a8c20040845b76c6fd18af0abe41a920dccfa0d0b3fe255487810cd95bb87a83'
print(p['headRefOid'],len(data),digest)

