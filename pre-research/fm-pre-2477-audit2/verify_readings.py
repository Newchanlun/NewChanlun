from pathlib import Path
import re
rep=Path('REPORT.md').read_text()
old=Path('pinned/zhongshu.md').read_text()
for lesson,line in [(18,64),(20,44),(20,58),(20,60),(21,34),(36,30),(18,40),(18,44),(20,24),(20,30),(20,32),(20,38),(21,32)]:
 p=next(Path('pinned').glob(f'{lesson:03d}-*'));ls=p.read_text().splitlines();v=ls[line-1];bound=next(i for i,s in enumerate(ls,1) if '↑正文' in s)
 notes=re.findall(r'[（(](?:娇注|注)[：:].*?[）)]',v)
 q=v if lesson!=36 else v[v.index('有人可能要问，那么中枢扩展'):v.index('(注：')]
 print(f'{lesson:03d}:{line} 正文界={bound} 界前={line<bound} 行首注={bool(re.match(r"^[（(](?:娇注|注)",v))} 行内注数={len(notes)}')
 print(v);print('逐字摘引在报告',q in rep,'；逐字摘引在原行',q in v)
 if lesson==21 and line==34:
  print('旧教义摘引是去掉“也就是说，”并加粗中段，去格式后其余是连续原文',v.split('，',1)[1] in old.replace('**',''))
 if notes: print('行内注',notes)
a=[list(map(int,l.split())) for l in Path('logs/btc-segs.txt').read_text().splitlines()]
geom=[(r[2],r[3]) if r[4]==1 else (r[3],r[2]) for r in a]
print('行情几何：邻接',len(a)-1,'方向重复',sum(x[4]==y[4] for x,y in zip(a,a[1:])), '实际端点不接',sum(x[1]!=y[0] for x,y in zip(a,a[1:])), '模型端点不接',sum(x[1]!=y[0] for x,y in zip(geom,geom[1:])), '至少一端不同的段数',sum(tuple(x[:2])!=y for x,y in zip(a,geom)))
print('48、49 号原始行',a[48:50])
