import search,json
v=json.load(open('candidate.json'));p=v['px']
while True:
 good=False
 for span in [12,10,8,6,4,2]:
  for i in range(len(p)-span+1):
   q=p[:i]+p[i+span:]
   if any((b-a)*(c-b)>=0 for a,b,c in zip(q,q[1:],q[2:])): continue
   w=search.scan(q,True,True)
   if w and w['block'][0]==0:
    p=q;v=w;good=True;break
  if good:break
 if not good:break
print(v);json.dump(v,open('short.json','w'))
