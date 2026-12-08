import json,re
from pathlib import Path
first=Path('first.md').read_text()
pairs=re.findall(r'原句：「([^\n]+)」\n\n替换：「([^\n]+)」',first)
edits=json.loads(Path('edits.json').read_text())['data']['repository']['pullRequest']['userContentEdits']
n,o=[k['diff']+'\n' for k in edits['nodes']]
assert o.encode()==Path('../fm-pre-verify-2643-r1/body.md').read_bytes()
assert n.encode()==Path('body.md').read_bytes()
for src,dst in pairs[2:]:
 assert o.count(src)==1
 o=o.replace(src,dst)
added=next(l for l in n.splitlines() if l.startswith('第一轮独审（'))
assert n.replace(added+'\n\n','',1)==o
print('历史正文逐字相符。仅两处指定替换和独审补段。')
