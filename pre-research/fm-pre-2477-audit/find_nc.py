from geometry import geom,seams
import random
rng=random.Random(2477)
def find(v):
 xs=[(min(a,b),max(a,b)) for a,b in zip(v,v[1:])]
 i=0;m=[0]
 while i+3<len(xs):
  while i+3<=len(xs):
   a=max(x[0] for x in xs[i:i+3]);b=min(x[1] for x in xs[i:i+3])
   if a<=b:break
   i+=1
  else:break
  j=i+3
  while j<len(xs) and xs[j][0]<=b and xs[j][1]>=a:j+=1
  if j<len(xs) and j-i>=4 and (j-m[-1])%2:
   m.append(j);i=j
   if len(m)>=4 and not seams(geom(v,m)):
    return v[:j+2],m
  else:break
for test in range(1000000):
 v=[0]
 for t in range(44):v.append(v[-1]+(1 if t%2==0 else -1)*rng.randint(1,13))
 out=find(v)
 if out:
  print(test,*out);break
