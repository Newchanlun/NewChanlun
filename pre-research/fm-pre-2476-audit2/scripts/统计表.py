import re,os
from pathlib import Path
records=[]
for f in ['全量','随机']:
 lines=Path(f'logs/{f}.log').read_text().splitlines()
 for i in range(0,len(lines),3):
  v=[list(map(int,re.findall(r'\d+',l))) for l in lines[i:i+3]]
  records.append(v)
def ratio(x,n):return f'{x:,}/{n:,} ({x/n:.3%})'
with open('logs/统计分母.md','w') as o:
 def pr(x=''):print(x,file=o)
 pr('# 独立计数：每个百分比的分子与分母\n')
 for v,c,s in records:
  l,n,tr,al,y,k,strict,ay,ak,r,d,ot=v;pr(f'## {l} 段，输入 {n:,}\n')
  for name,x,m in [('D1 首层触发输入',tr,n),('D1 任一层触发输入',al,n),('D1 首层升级块中三分',y,y+k),('D1 首层升级块中保留',k,y+k),('D1 洁净规则全层升级块中三分',ay,ay+ak),('D1 洁净规则全层升级块中保留',ak,ay+ak),('D4 整塔异于重组的输入',r,n),('D4 整塔异于跳窗的输入',d,n),('配对：现行一层变成两层及以上',ot,n)]:pr(f'* {name}：{ratio(x,m)}')
  for name,z in [('现行',c),('洁净',s)]:
   seed,alt,pair,ap,ev,nl,eb,nb,*depth=z
   for label,x,m in [('D2 上层成核',seed,n),('D2 塔深至少二',sum(depth[2:]),n),('D3 上层方向交替',alt,n),('D3 上层交替，限至少两段',ap,pair),('D3 首层含偶块',ev,n),('D3 首层含非末偶块',nl,n),('D3 首层偶块占块',eb,nb)]+[(f'D2 塔深{j}',h,n) for j,h in enumerate(depth[:4])]:pr(f'* {name} {label}：{ratio(x,m)}')
  pr()
with open('logs/严格分母.md','w') as o:
 o.write('| 段数 | 严格口径至少一组失败 | 占闭区间洁净升级块 | 占全部 nineAt 升级块 |\n|:---|---:|:---|:---|\n')
 xs=[v for v,c,s in records[:4]]
 for name,X in [(str(v[0]),[v]) for v in xs]+[('合计',xs)]:
  y,k,strict=(sum(v[i] for v in X) for i in (4,5,6));o.write(f'| {name} | {strict:,} | {ratio(strict,y)} | {ratio(strict,y+k)} |\n')
# 比对作者原计数日志（非报告中四舍五入值）。
author=(Path(os.environ['A'])/'logs/measure.log').read_text()
for v,*zs in records[:4]:
 l,n,tr,al,y,k,strict,ay,ak,r,d,ot=v
 b=author.split(f'BATCH: Exhaustive 0..5 len={l} |')[1].split('BATCH:')[0]
 for val in [f'total={n} ',f'L0 : {tr} / {n}',f'All: {al} / {n}',f'total={y+k} split={y} ',f'kept={k} ',f'total={ay+ak} split={ay} ',f'Clean vs Regroup: tower={r}(',f'Clean vs Drop   : tower={d}(']:assert val in b,(l,val)
 for name,z in zip(['CarryNine','CleanSplit'],zs):
  m=b.split(name+' |')[1].split('\n')[:3];s=' '.join(m)
  sd,alt,pair,ap,ev,nl,eb,nb,*ds=z
  for val in [f'L1seed={sd}(',f'L1Pair={pair}(',f'L1Alt(all)={alt}(',f'L1Alt(pair)={ap}/{pair}(',f'L0HasEven={ev}(',f'L0NonLastEven={nl}(',f'L0EvenBlks={eb}/{nb}(', 'depth=['+','.join(f'{i}:{x}' for i,x in enumerate(ds[:5]))+']']:assert val in s,(l,val)
 print(l,'原始日志 D1 至 D4 指定计数均相同')
