from fractions import Fraction as Q
from pathlib import Path
import re

src = Path("/var/tmp/fm-pre-w4-delta-fm40b/StructImpulseWitnesses.lean").read_text()
cases = {
    "B": ((0,1),(11,13),((1,2),(2,3),(3,7)),((13,15),(15,16),(16,18)),
          ("-2","3/10","3/2","13/10","1","21/50","6","71/10")),
    "C": ((0,1),(11,12),((1,7),),((12,14),(14,15),(15,17)),
          ("0","1/10","11/2","8/5","5","17/50","30","307/10")),
}
def step(ema, target, period):
    return ema + Q(2,period+1)*(target-ema)

for tag,(pred_b,pred_c,b,c,expected) in cases.items():
    segment = src.split(f"def case{tag}PathReadings",1)[1]
    block = re.search(r"let qs : List ℚ := \[([^\]]+)\]",segment)
    qs = [Q(s.strip()) for s in block[1].split(",")]
    vel = lambda x: (qs[x[1]]-qs[x[0]]) / (x[1]-x[0])
    bounds = lambda x: (x[0][0],x[-1][1])
    for legs, pred in ((b,pred_b),(c,pred_c)):
        full = (pred,)+legs
        assert all(0<=a<b<len(qs) for a,b in full)
        assert all(x[1]==y[0] and vel(x)*vel(y)<0 for x,y in zip(full,legs))
    vb,vc = [vel(x) for x in b], [vel(x) for x in c]
    bb,cb = bounds(b),bounds(c)
    terminal_means = [vel(x) for x in (bb,cb)]
    result = (vb[-1]-vb[0],vc[-1]-vc[0],vb[-1]-vel(pred_b),vc[-1]-vel(pred_c),
              *terminal_means,qs[bb[1]],qs[cb[1]])
    assert result == tuple(map(Q, expected))
    f = s = qs[0]
    dea = Q(0)
    posbars = [Q(0)]
    for x in qs[1:]:
        f, s = step(f,x,12),step(s,x,26)
        dea = step(dea,f-s,9)
        posbars.append(max(0,2*(f-s-dea)))
    area = lambda ab: sum(posbars[ab[0]:ab[1]+1])
    a1, a2 = area(bb), area(cb)
    assert 0<a2<a1
    print(f"{tag} 入价列：", [str(x) for x in qs])
    print("窗、前驱跨度：",b,c,pred_b,pred_c)
    print("投影速度：",[[str(v) for v in x] for x in (vb,vc,[vel(pred_b),vel(pred_c)])])
    print("结构八项：",[str(x) for x in result])
    print("红柱闭窗：", bb,cb)
    print("红柱正和精确值：",a1,a2)
    print("红柱正和近似值：",f"{float(a1):.9f}",f"{float(a2):.9f}")
