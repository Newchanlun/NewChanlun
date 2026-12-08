import json, re, difflib
from pathlib import Path
ed=json.loads(Path('edits.log').read_bytes())['data']['repository']['pullRequest']['userContentEdits']
assert ed['totalCount']==len(ed['nodes'])==2 and not ed['pageInfo']['hasNextPage']
current,old=[(node['diff']+'\n').encode() for node in ed['nodes']]
assert current==Path('pr-body.md').read_bytes()
assert old==Path('../fm-pre-verify-2646-r1/body.log').read_bytes()
review=Path('first-review.md').read_text().split('**10. PR 正文第 32 行')[1]
before,after=[re.search(k+r'：([^\n]*)',review)[1].encode() for k in ('原句','替换')]
para=next(x for x in current.splitlines() if x.startswith('第一轮独审（'.encode()))+b'\n\n'
assert old.count(before)==1 and current.count(para)==1
assert old.replace(before,after)==current.replace(para,b'')
print([(n['editedAt'],len((n['diff']+'\n').encode())) for n in ed['nodes']])
print('精确还原两处变更。')
