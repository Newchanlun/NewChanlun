from pathlib import Path
import re
here=Path(__file__).parent
r=(here/"round1.log").read_text()
r4=r.split("### 第 4 项：源码中需要替换的文字",1)[1].split("### 第 5 项",1)[0]
r5=r.split("### 第 5 项：PR 正文中需要替换的文字",1)[1]
body=(here/"body.log").read_text().splitlines()
for no,path,n,old,new in re.findall(r'(?m)^(\d+)\. `([^`]+?):(\d+)`：「([^」]+)」改为「([^」]+)」',r4):
 line=(Path('formal_math')/path).read_text().splitlines()[int(n)-1]
 stmt=re.sub(r'^/[-! ]+(?:## )?| -/$', '',line)
 norm=re.sub(r'^[二五七]、','',stmt)
 assert norm==new, (no,norm,new)
 print('源码',no,path+':'+n,stmt)
for no,n,line in re.findall(r'(?m)^(\d+)\. 第 (\d+) 行([^\n]+)',r5):
 new=re.findall('改为「([^」]+)」',line)
 assert new and all(s in body[int(n)-1] for s in new),(no,new)
 print('正文',no,n,new)
assert len(re.findall(r'(?m)^\d+\. ',r4))==11 and len(re.findall(r'(?m)^\d+\. ',r5))==7

