from bounded import *
import math
names=re.findall(r'^theorem (\S+)',(D/'Fm20Stmts.lean').read_text(),re.M)
bars=[(a,b) for a in range(4) for b in range(a,4)]
wt=lambda ab:12*(ab[1]-ab[0]+1)**2
nseg=sum(map(wt,bars))
nxs=sum(nseg**h for h in range(8))
nz=0
for a,b,c in product(bars,repeat=3):
 l=max(a[0],b[0],c[0]);h=min(a[1],b[1],c[1])
 if l>h:continue
 nt=sum(wt(r) for r in bars if r[0]<=h and l<=r[1])
 nz+=9*wt(a)*wt(b)*wt(c)*sum(nt**m for m in range(5))
sizes=dict(Z=nz,Y=nz,X=nxs,B=10,S=nseg,U=nseg,V=nseg,i=9,j=9,k=9,K=9,d=2,F=2)
VARS={'Z':validCenter(Z,N,T),'X':And(within(M,0,7),ALL(Implies(t<M,legal(X(t))) for t in R)),'Y':validCenter(Z2,N2,T2),'B':And(within(bl,0,3),within(bh,bl,3)),'S':legal(s),'U':legal(u),'V':legal(v),'d':True,'F':True,**{a:within(q,0,8) for a,q in zip('ijkK',[i,j,k,k2])}}
src=['核字段由折叠原样保留。','Z 段折叠也保留初始核。','三段公共交分别含于三个种子段。','种子包含核，后续覆盖段与核重叠。','全段包络与从核起算的凸包相等。','只对同向覆盖段求凸包。','初始首段已经包含核。','每个覆盖段均含在全包络内。','每个 Z 段均含在 Z 包络内。','从核起算的包络不会缩小。','同向子列的凸包不越过全覆盖凸包。','同时包含所有覆盖段的闭区间包含其凸包。','首段属于 Z 段并含核，故只需包含 Z 段。','种子首段与自身同向。','按方向筛选不改变原先次序，重复元素保留。','成员身份既须来自覆盖段，又须同向。','方向交替时同向位置恰为从零起的偶数位。','成功窗口的左端和覆盖段与输入一致。','成功窗口继承输入段列的交替性。','按截出的窗口重新编号，不按全列奇偶位筛。','逐项展开买方向的覆盖匹配、候选位置与回试。','逐项展开卖方向的覆盖匹配、候选位置与回试。','几何候选只有末覆盖段与下一段两个位置。','正式事件必须先通过几何定位。','正式离开段最早为成核起点加三。','首个几何定位前无同方向定位。','同方向正式离开段唯一。','两个位置按先后筛选，然后检查时序。','交替列表不能出现连续两个同向回试。','交替消除几何竞争，不消除时序门。','末覆盖段作正式离开段必须晚于第三个种子段。','三段窗在右端形成正式事件还要排除左候选。','离开下标查询恰定位同向正式事件。','买方向查询与正式三买相符。','卖方向查询与正式三卖相符。','破坏等价于存在任一方向的正式事件。','有序闭区间不能同时整段在核上下两侧。','同一回试段不能同时取相反起笔方向。','改变离开段也不能消除回试方向冲突。','同一下标的两种几何定位互斥。','即使下标不同，两事件也要求 stop 处段在核的相反侧。','三买与三卖的两个包装继承跨位置互斥。','两个方向的离开下标不能同时存在。','闭区间不重叠等价于两个严格分离方向之一。','相触、严格在上与严格在下构成三个互斥分支。','段上沿等于核下沿时仍重叠。','段下沿等于核上沿时仍重叠。','三买回试整段在核上方。','三卖回试整段在核下方。','回试段上沿等于核下沿排除三卖。','回试段下沿等于核上沿排除三买。','段存在时，窗口可增一恰当且仅当该段触核。','连续两个成功窗口共用前三段。','成功增窗增加的正是 xs[j]。','成功窗的下一段存在时，增窗失败等价于严格离核。','静态破坏时可定位紧随离开的严格核外回试。','三段成核布尔值等于长度三窗口成功值。','全覆盖凸包随严格保序嵌入变换。','全覆盖凸包取对偶交换上下界。','换价保持接触闭核。','换价保持整段严格在上。','换价保持整段严格在下。','换价保留三买事件的三项条件。','换价保留三卖事件的三项条件。','换价保持任一方向的正式破坏。','对偶保持重叠。','对偶的上方对应原价的下方。','对偶的下方对应原价的上方。','对偶三买对应原价三卖。','对偶三卖对应原价三买。','对偶三买定位是原价三卖定位。','对偶三卖定位是原价三买定位。','两方向互换后破坏布尔值不变。']
assert len(src)==73
probes={t:[r.split()[-1]=='通过' for r in (D/(t+'.txt')).read_text().splitlines()] for t in ['rfl','decide','simp','omega','grind','aesop']}
def getmodel(m,keys):
 def val(x):
  a=m.eval(x,model_completion=True)
  return is_true(a) if is_bool(a) else a.as_long()
 def segval(x):return [int(val(f(x))) for f in (up,lo,hi,en,ex,begin,end)]
 out={}
 for key,valx in zip('ijkKd',[i,j,k,k2,d]):
  if key in keys:out[key]=val(valx)
 for key,q in zip('SUV',[s,u,v]):
  if key in keys:out[key]=segval(q)
 for key,arr,n,t in [('Z',Z,N,T),('X',X,M,None),('Y',Z2,N2,T2)]:
  if key in keys:
   out[key]=[segval(arr(b)) for b in range(val(n))]
   if t is not None:out[key+'起']=val(t)
 if 'B' in keys:out['B']=[val(bl),val(bh)]
 return out
def solve(keys,h,q):
 sol=Solver();sol.set(timeout=28000)
 sol.add(*[VARS[c] for c in keys],simplify(And(h,q)))
 status=sol.check()
 if status==sat:return '有解',getmodel(sol.model(),keys)
 if status==unsat:return '无解',{}
 return '未知',{'原因':sol.reason_unknown()}
def run(n):
 name=names[n-1];keys,h,q,drops,good=rows[n]
 res,m=solve(keys,h,Not(q))
 pos,model=solve(keys,h,good)
 alt={a:solve(keys,b,Not(q)) for a,b in drops.items()}
 ans={'编号':n,'名':name,'域':keys,'赋值数':math.prod(sizes[a] for a in keys),'否定':res,'反例':m,'前提':pos,'实例':model,'撤前提':alt}
 with (D/'models.jsonl').open('a') as f:f.write(json.dumps(ans,ensure_ascii=False)+'\n')
 ts='、'.join(t for t in probes if probes[t][n-1]) or '均不能'
 summary={'无解':'无反例','未知':'未检完','有解':'有反例'}[res]
 verdict=('可冻结' if res=='无解' and pos=='有解' else ('须改' if res=='有解' else '待核'))
 item=1 if n<=13 else 2 if n<=20 else 3 if n<=36 else 4 if n<=43 else (7 if n==56 else 6 if n>=58 else ('5、8' if n in [46,47,50,51] else 5))
 extra='；'+ '；'.join(('去'+a+'：'+{'无解':'前提可去','有解':'有分离例','未知':'未检完'}[x[0]]) for a,x in alt.items()) if alt else ''
 with (D/'REPORT.md').open('a') as f:f.write(f'| {name} | {summary}，{keys}，{ans["赋值数"]} | {ts} | {verdict} | 票面 {item}。{src[n-1]}{extra} |\n')
 print(n,name,res,pos,[x[0] for x in alt.values()],flush=True)
if __name__=='__main__':
 targets=list(map(int,sys.argv[1:])) or range(1,74)
 for n in targets:run(n)

