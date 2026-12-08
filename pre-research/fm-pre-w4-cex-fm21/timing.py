from itertools import product
from collections import Counter
ct=Counter()
# 二叉树深度 2，每个节点独立选（下，上）= (0,0),(1,0),(1,1)
for label in product(range(3),repeat=7):
 for i in range(7):
  reach=[[0,1,2,3,4,5,6],[1,3,4],[2,5,6],[3],[4],[5],[6]][i]
  upper=lambda a:label[a]==2
  lower=lambda a:label[a]>0
  ct['观察']+=1
  if all(upper(j) for j in reach):
   ct['高层稳定存在']+=1
   assert all(lower(j) for j in reach)
  if all(upper(j)==upper(i) for j in reach) and any(lower(j)!=lower(i) for j in reach):
   ct['删存在即假']+=1
print(ct)
