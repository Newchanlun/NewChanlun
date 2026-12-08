import json
from pathlib import Path
from difflib import unified_diff

r1, r2 = [json.loads(Path(f'round{i}.json').read_text()) for i in (1,2)]
old, middle, new = [Path(p).read_bytes().decode() for p in ('body-r1.log','body-r2.log','body-r3.md')]
print('首轮评论',r1['html_url'])
print('第二轮评论',r2['html_url'])
pairs = []
for para in r2['body'].split('\n\n'):
    if para.startswith('原句：'):
        pairs.append([para[3:]])
    elif para.startswith('替换：'):
        pairs[-1].append(para[3:])
expected = middle
for i,(before,after) in enumerate(pairs,1):
    assert expected.count(before) == 1 and before not in new
    assert new.count(after) == 1
    line = new[:new.index(after)].count('\n')+1
    print(f'第 {i} 处现句，原样匹配，正文第 {line} 行', after)
    expected = expected.replace(before,after)
assert len(pairs)==3
left,sep,tail = new.partition('## 第二轮独审与正文订正\n\n')
assert sep
assert left+tail[tail.index('🤖'):] == expected
print('从第二轮正文依序应用三处逐字替换、插入末节后，除此之外字节未变。')
print('第一轮五处所在段的逐行差分：')
def scope(body):
    return body.split('## 这些见证没有说的事\n',1)[1].split('## 草稿的来源与返修\n',1)[0]
assert scope(middle) == scope(new)
print(''.join(unified_diff(scope(old).splitlines(True),scope(new).splitlines(True),n=0)))
for line in r1['body'].splitlines():
    if line.startswith(('5. 第 37 行','6. 第 37','7. 第 44','8. 第 44','9. 第 44')):
        print(line)
