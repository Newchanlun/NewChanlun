from pathlib import Path
import subprocess,re
ref='d30836a667445adfa75ea4193db4a38af032f03f'
repo='/Users/silencehan/Projects/NewChanlun'
def git(*a):return subprocess.check_output(['git','-C',repo,*a])
p=Path('sources')
report=Path('../fm33-pre-2474-step4/REPORT.md').read_text()
for k,n in [(62,26),(65,48),(65,50),(77,62),(77,64),(78,20)]:
 f=next(p.glob(f'{k:03d}-*'));ls=f.read_text().splitlines()
 bound=next(i for i,l in enumerate(ls,1) if '↑正文' in l)
 line=ls[n-1]; assert line in report and n<bound and not re.search(r'[(（]\s*(?:娇(?:注)?|注|编者|按语)',line)
 print(f'{k:03d}:{n} 界{bound} 全行逐字相同，无行首注、行内注。\n{line}')
files=git('ls-tree','-r','--name-only','-z',ref,'docs/chanlun/text/blog').decode().split('\0')
hits=[]
for f in files:
 if not re.search(r'/\d{3}-[^/]+\.md$',f):continue
 ls=git('show',ref+':'+f).decode().splitlines();bound=next((i for i,x in enumerate(ls) if '↑正文' in x),len(ls))
 for i,line in enumerate(ls[:bound],1):
  if line.startswith(('!','>')) or re.match(r'^[（(]\s*(?:娇(?:注)?|注|编者|按语)\s*[:：]',line):
   continue
  author=re.split(r'[（(]\s*(?:娇(?:注)?|注|编者|按语)\s*[:：]',line,maxsplit=1)[0]
  if re.search('包含|包住|并入|吞并|合并为|合成一笔',author) and re.search('笔|转折点|特征序列|合并|顺序|两次|多次',author):
   hits.append(f'{Path(f).name[:3]}:{i}\t{author}')
Path('logs/包含正文.txt').write_text('\n'.join(hits)+'\n')
print('固定提交教学文件数',len([f for f in files if re.search(r'/\d{3}-[^/]+\.md$',f)]),'候选正文检索行数',len(hits))
