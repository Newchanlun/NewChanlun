from pathlib import Path
import subprocess,re,os
git=lambda path:subprocess.check_output(['git','-C',os.environ['R'],'show','origin/main:'+path]).decode().splitlines()
sel={17:[38],18:[24],20:[36,44,58],33:[14,16,18],36:[28,30],57:[32,42],92:[18,20,22],99:[26],56:[54],38:[22]}
pat=r'(?:[九9６6六五5]\s*(?:[个個]\s*)?(?:段|次级别|次級別|次震荡|个次级别|个数据)|每\s*[三3]\s*(?:段|个)|三.{0,8}三.{0,8}三.{0,24}(?:组|重合|分解)|子窗|子中枢|不.{0,5}成.{0,4}中枢.{0,30}(?:组|段|延伸)|(?:段|延伸).{0,16}不.{0,4}(?:重叠|重合))'
with open('logs/108课命中.txt','w') as o,open('logs/课文引证.txt','w') as q,open('logs/正文界.txt','w') as b:
 for n in range(1,109):
  ls=git(f'docs/chanlun/text/blog/{n:03d}-第{n}课.md')
  mark=next((i for i,x in enumerate(ls,1) if '↑正文' in x),None)
  boundary=mark or {4:28,5:24,6:30,46:36,85:52}.get(n,len(ls)+1)
  print(n,boundary,len(ls),'正文界' if mark else '无箭头，按章节及回复界或文件末尾',file=b)
  for i,l in enumerate(ls[:boundary-1],1):
   if i in sel.get(n,[]):print(f'{n:03}:{i} 界{boundary} {l}',file=q)
   if re.search(pat,l) and not re.match(r'^\s*[（(](?:娇注|注|编者注)',l):print(f'{n:03}:{i} {l}',file=o)
