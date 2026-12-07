from pathlib import Path
import re
files=['targeted.log','targeted2.log','legs.log','skew.log']
rs=[[int(x) for x in next(l for l in Path(f).read_text().splitlines() if l.startswith('统计')).split()[1:]] for f in files]
print('针对性原始列',sum(r[0] for r in rs),'折算配置',sum(r[4]*16 for r in rs))
print('原始与合并长度',min(r[1] for r in rs),max(r[2] for r in rs),max(r[3] for r in rs))
print('初始策略、发生合并、极值位置不同、末个候选折栈回退、尾端跳历史',*[sum(r[i] for r in rs) for i in range(4,9)])
for f in ['full3.log','full4.log','full4_10.log']:
 s=Path(f).read_text()
 if not s:continue
 arr=[[int(x) for x in g.split(', ')] for g in re.findall(r'#\[([^\]]+)\]',s)]
 hist,mat=arr
 print(f,'原始列',sum(hist)//2,'配置',sum(mat),'合并长度分布',hist,'禁格',*[sum(mat[k*25+u*5+v] for k in range(6)) for u,v in [(0,1),(1,0),(2,1),(3,0)]])

