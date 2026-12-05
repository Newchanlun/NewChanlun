sets={'整齐九段':[0,1,0,1,0,1,0,1,0,1],'指定见证':[0,2,0,2,0,3,2,3,0,1]}
for name,ps in sets.items():
 rs=[(min(a,b),max(a,b)) for a,b in zip(ps,ps[1:])]
 bounds=lambda r:(max(a for a,b in r),min(b for a,b in r))
 low,high=bounds(rs[:3]); assert all(a<=high and b>=low for a,b in rs[3:])
 print(name,ps)
 for k in (0,3,6):
  sl=rs[k:k+3];a,b=bounds(sl)
  print(k,sl,'重算',a,b,'严格',a<b,'闭区间',a<=b,'生产继承',(low,high))
