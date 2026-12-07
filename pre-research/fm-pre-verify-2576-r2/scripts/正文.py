from pathlib import Path
import re,subprocess as sp
q=Path('PR.md').read_text().splitlines()
fm=Path('checkout/formal_math')
author=Path('作者记录/logs')
gate=(author/'gate.log').read_text()
local=(author/'local_compile.log').read_text()
for n in range(17,29):
 cells=[x.strip().strip('`') for x in q[n-1].strip('|').split('|')]
 path,mod,lines,pub,priv,lin,mac,rss=cells
 src=Path('checkout',path).read_text()
 print(n,mod,len(src.splitlines()),len(re.findall('^theorem ',src,re.M)),len(re.findall('^private theorem ',src,re.M)))
 assert [int(lines),int(pub),int(priv)]==[len(src.splitlines()),len(re.findall('^theorem ',src,re.M)),len(re.findall('^private theorem ',src,re.M))]
 x=re.search(r'Built '+re.escape(mod)+r' \(([^)]+)\)',gate); y=re.search('NEW +'+re.escape(mod)+r' +([.\d]+s) +MaxRSS= +([.\d]+ MiB)',local)
 if not x or not y or (x[1],*y.groups())!=(lin,mac,rss): print('读数不符', x and x.groups(),y and y.groups(),lin,mac,rss)
for sh in ('67f766b','027f207','9281315'):
 print(sp.check_output(['git','-C','checkout','show','-s','--format=%H %P %ci',sh],text=True).strip())
for f in ('local_compile','audit_checks','gate'):
 print(sp.check_output(['stat','-f','%N %Sm','-t','%Y-%m-%d %H:%M:%S %z',str(Path('../fm-pre-2570-rework/logs')/(f+'.log'))],text=True).strip())
for f in ('check_docrefs','check_shortrefs'):
 print(f, sum(l.startswith('#check') for l in Path('作者记录/scripts',f+'.lean').read_text().splitlines()))
