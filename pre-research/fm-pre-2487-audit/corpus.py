from pathlib import Path
import re
root=Path(__file__).parent
blog=root/'build/docs/chanlun/text/blog'
patterns={'起点':'起点','首枢之前':'第(?:一|1)个?中枢.{0,12}(?:之前|以前|前面)|(?:之前|以前).{0,10}第一个中枢','a段':r'(?<![A-Za-z])[aａ]\s*段','无核':'不构成中枢|不构成.{1,9}中枢|不能构成中枢|不形成中枢','进入':'进入(?:该|第一个|这个)?中枢|进入段','结构':r'a\s*[+＋]\s*A\s*[+＋]\s*b','起算':'从.{0,9}(?:开始算|开始计算|算起)|第一个中枢|第一段.{0,12}中枢'}
clean=re.compile(r'[(（](?:娇注|注[:：]|娇[:：]).*?[)）]')
with (root/'logs/全文检索.log').open('w') as out:
 for name,pat in patterns.items():
  hits=[];post=[];unknown=[]
  for p in sorted(blog.glob('[0-9]*.md')):
   lines=p.read_text().splitlines()
   bound=next((i for i,s in enumerate(lines) if '↑正文' in s),None)
   for i,s in enumerate(lines):
    if not re.search(pat,s):continue
    if bound is None: unknown.append(f'{p.name[:3]}:{i+1}');continue
    if i>=bound:post.append(f'{p.name[:3]}:{i+1}');continue
    if re.match(r'\s*[(（]?\s*(?:娇注|注[:：]|娇[:：])',s):continue
    for m in [re.search(pat,clean.sub('',s))]:
     if m: hits.append((f'{p.name[:3]}:{i+1}',m.string[max(0,m.start()-35):m.end()+68]))
  print(name,pat,len(hits),'界后',len(post),'无界',len(unknown))
  print(name,pat,'界前候选',len(hits),'界后',len(post),'无界',len(unknown),file=out)
  for k,v in hits:print(k,v,file=out)
  print('界后位置',' '.join(post),file=out)
  print('无界位置',' '.join(unknown),file=out)

