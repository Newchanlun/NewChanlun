import functools,random,itertools,json,time
random.seed(2320)
# s: (lo,hi,dir,entry,exit,closing)
def hull(ss):return (min(s[0] for s in ss),max(s[1] for s in ss))
def overlap(a,b):return a[0]<=b[1] and b[0]<=a[1]
def co(ss):return (*hull(ss),ss[0][2],ss[0][3],ss[-1][4],ss[-1][5])
def toX(pr):return [(min(a,b),max(a,b),1 if b>a else -1,a,b,1 if b>a else -1) for a,b in zip(pr,pr[1:])]
class Model:
 def __init__(self,x,req=True,seeded=True):
  self.x=x;self.N=len(x);self.req=req;self.seeded=seeded
  self.core=[];self.end=[];self.next=[]
  for i in range(self.N):
   y=x[i:i+3];c=(max(v[0] for v in y),min(v[1] for v in y))
   if len(y)<3 or c[0]>c[1]:self.core.append(None);self.end.append(i);continue
   self.core.append(c);j=i+3
   while j<self.N and overlap(c,x[j]):j+=1
   self.end.append(j)
  n=None
  for i in reversed(range(self.N)):
   if self.core[i]:n=i
   self.next.append(n)
  self.next=list(reversed(self.next))+[None,None]
 def nine(self,i):
  x=self.x;return self.end[i]>=i+9 and max(hull(x[t:t+3])[0] for t in [i,i+3,i+6]) <= min(hull(x[t:t+3])[1] for t in [i,i+3,i+6])
 def shape(self,s,t,k,d):
  if k+1>=self.N:return False
  c=self.core[s];a,b=self.x[k:k+2]
  return b[2]==-d and ((a[1]>c[1] and b[0]>c[1] and (k+1==t or (k==t and a[0]>c[1]))) if d==1 else (a[0]<c[0] and b[1]<c[0] and (k+1==t or (k==t and a[1]<c[0]))))
 def pull(self,i,s):
  x=self.x;out=set()
  for t in range(s+3,min(self.end[s],s+9)+1):
   ds=[]
   for d in [1,-1]:
    ks=[k for k in [t-1,t] if self.shape(s,t,k,d)]
    if ks and ks[0]>=s+3:ds.append(ks[0])
   if not ds:continue
   k=ds[0];n=self.next[k+1]
   if n is None:continue
   c=self.core[s];cc=self.core[n]
   if overlap(c,cc):continue
   a=hull([u for u in x[s:t] if u[2]==x[s][2]])
   for j in range(n+3,min(self.end[n],n+9)+1):
    b=hull([u for u in x[n:j] if u[2]==x[n][2]])
    if overlap(a,b) and not any(min(j,self.end[w])-w>9+self.req for w in range(i,j)):
     out.add(j)
  return out
 def cut(self,i):
  s=self.next[i+self.req]
  if s is None:return None
  cap=s+9
  if self.end[s]>=cap:
   ups=[j for j in self.pull(i,s) if j<cap]
   if self.nine(s):ups.append(cap)
   if ups:return min(ups)
   return s+3 if self.seeded else cap
  ups=self.pull(i,s)
  if ups:return min(ups)
  return s+3 if self.seeded else (self.end[s] if self.end[s]<self.N else None)
 def cuts(self):
  row=[0]
  while (j:=self.cut(row[-1])) is not None:row.append(j)
  return row
def scan(px,req,seeded):
 x=toX(px);m=Model(x,req,seeded);row=m.cuts()
 if len(row)<9:return
 xs=[co(x[i:j]) for i,j in zip(row,row[1:])];q=Model(xs,req,seeded);r=q.cuts()
 for idx,(i,j) in enumerate(zip(r,r[1:])):
  if j-i<8:continue
  c=xs[j-1];closing=c[5]
  for a in range(i,j-7):
   if not q.core[a]:continue
   for az in range(a+3,min(q.end[a],j-5)+1):
    for b in range(az+1,j-3):
     if not q.core[b]:continue
     for bz in range(b+3,min(q.end[b],j-1)+1):
      if any(q.core[k] and not (k<az and a<k+3 or k<bz and b<k+3) for k in range(i,j-2)):continue
      h1=hull([u for u in xs[a:az] if u[2]==xs[a][2]]);h2=hull([u for u in xs[b:bz] if u[2]==xs[b][2]])
      if not (h1[0]>h2[1] and closing==-1 and c[4]<q.core[b][0] or h1[1]<h2[0] and closing==1 and c[4]>q.core[b][1]):continue
      for k in range(az,b):
       u=xs[k]
       if (u[2]==closing)!=(u[5]==closing) or (u[2]==closing)!=((u[4]-u[3])*closing>0):
        return dict(px=px,req=req,seeded=seeded,row=row,r=r,block=[i,j],zs=[[a,az],[b,bz]],k=k,closing=closing,xs=xs)
def gen():
 # 三段较高的摆动，接一段跌势，之后多组低位的来回折返。
 starts=random.choice([40,45,50]);p=[starts]
 for lo,hi,reps in [(40,55,random.randint(5,14)),(27,51,random.randint(2,5)),(10,26,random.randint(10,27)),(5,21,random.randint(3,10))]:
  for a in range(reps):
   p += [random.randint(max(hi-8,p[-1]+1),max(hi,p[-1]+2)),random.randint(lo,lo+5)]
 return p
if __name__=='__main__':
 for n in range(35000):
  p=gen()
  for req,timing in [(True,True),(True,False),(False,True)]:
   v=scan(p,req,timing)
   if v:
    print('命中',n,flush=True);open('candidate.json','w').write(json.dumps(v));quit()
 print('未命中')
