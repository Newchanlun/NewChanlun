from pathlib import Path
import re,ast
s=Path('NEW4/ChanExplore/NoCapUpperWitnesses.lean').read_text()
def witnesses():
 for match in re.finditer(r'def ps_(\w+) .*?:=\s*(\[[^\]]+\])',s):
  n,v=match.groups();v=ast.literal_eval(v)
  m=ast.literal_eval(re.search(r'mkCutChain \d+ (\[[^\]]+\])',s[match.end():]).group(1))
  yield n,v,m
def geom(v,m):
 return [(v[i]<v[i+1],min(v[i:j+1]),max(v[i:j+1])) for i,j in zip(m,m[1:])]
def seams(ys):
 # 在每条段的两个端点应用方向不等式，递推出可行接缝价格的闭区间。
 l,r=ys[0][1:]
 for i,(d,a,b) in enumerate(ys):
  l,r=max(l,a),min(r,b)
  if l>r:return False
  l,r=(l,b) if d else (a,r)
 return True
if __name__=='__main__':
 for n,v,m in witnesses():
  y=geom(v,m);alt=all(a[0]!=b[0] for a,b in zip(y,y[1:]))
  joined=all((a[2] if a[0] else a[1])==(b[1] if b[0] else b[2]) for a,b in zip(y,y[1:]))
  print(n,'段',len(v)-1,'块长',[j-i for i,j in zip(m,m[1:])],'交替/缝单调/共端',alt,seams(y),joined,'凸包',y)
