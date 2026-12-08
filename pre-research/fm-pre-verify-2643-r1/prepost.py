from pathlib import Path
import hashlib,json,subprocess as sp,sys,time
q='query {repository(owner:"Newchanlun",name:"NewChanlun"){main:ref(qualifiedName:"refs/heads/main"){target{oid}} pr:pullRequest(number:2643){headRefOid baseRefName body}}}'
for i in range(10):
 a=sp.run(['gh','api','graphql','-f','query='+q],capture_output=True)
 if a.returncode==0:break
 time.sleep(2)
else:sys.exit('读取远端失败')
r=json.loads(a.stdout)['data']['repository'];p=r['pr']
body=(p['body']+'\n').encode()
assert body==Path('body.md').read_bytes()
assert p['baseRefName']=='main' and p['headRefOid']=='9a120fdc3f69ea4256afaa41f14f261ca90f85dc'
assert len(body)==6538 and hashlib.sha256(body).hexdigest()=='5ec01644fb5c80b6fa106e6b58200c45dd785eeea872049f6a73ad1fd4342e49'
print('PR 头与正文复读一致，正文 6538 字节，SHA-256 '+hashlib.sha256(body).hexdigest()+'。远端 main：'+r['main']['target']['oid']+'。')
