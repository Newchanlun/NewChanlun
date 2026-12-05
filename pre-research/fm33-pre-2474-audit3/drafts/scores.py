from pathlib import Path
import re,collections
t=Path('NEW4/ChanTest')
cells={}
for f in sorted(t.glob('Table2474*.lean')):
 for key,c,r in re.findall(r'theorem cell_(\w+)_c(8b|\d+)\s*:.*?= (\[[^\n]*?\]) :=',f.read_text()):
  cells[key,c]=[(int(a),int(b),{'some .noGap':'N','some .secondFractal':'F','none':'O'}[z]) for a,b,z in re.findall(r'\((\d+), (\d+), (none|some \.\w+)\)',r)]
assert len(cells)==234
orig=['79_upper','79_lower','79_lower_mod','81_1a','81_1d','81_1g','81_2a','81_2d','81_2g','78_52','67_28_up','67_28_down']; plots={orig[i] for i in (0,1,3,6)}
def checks(k,r):
 n=len(r); conf=sum(x[2]!='O' for x in r); o=n-conf
 t=r+[(None,None,None)]*2
 a,b=t[:2]; a3=a[1]==3 and a[2] in ('N','F'); b8=b[1]==8 and b[2] in ('N','F'); no=a[2]=='N'; no2=b[2]=='N'
 if k.startswith('79_upper'):
  return [n==3,a3,no,b8,no2],[],[n==3,no,no2]
 if k=='79_lower':
  return [conf==1 and o==1 and n==2,a3,no],[b[1]==10],[n>=2,b[2]=='O' and conf==1,no]
 if k=='79_lower_mod':return [n==3,a3,no],[b8,no2],[n==3]
 if k.startswith('67'):return [conf>=1,a3,no],[n==2],[]
 if k.startswith('81') and k[-1] in 'ghi':
  return [n==3,a3,a[2]=='F'],[b[1]==6 and b[2] in ('N','F'),no2],[n==3,a[2]=='F']
 return [conf==0 and o==1 and n==1],[],[n==1]
print('候选 原12格 原28字段 原12加乙 派生14 合26 实画4 正文情形9')
for c in '1 2 3 4 5 6 7 8 8b'.split():
 S=[0]*7
 for (k,col),r in cells.items():
  if col!=c:continue
  a,b,l=checks(k,r)
  if k in orig:S[0]+=all(a);S[1]+=sum(a);S[2]+=all(a+b)
  else:S[3]+=all(a+b)
  S[4]+=all(a+b)
  if k in plots:S[5]+=all(l)
  if k in orig[:9]:S[6]+=all(l)
 print(c,*S)

