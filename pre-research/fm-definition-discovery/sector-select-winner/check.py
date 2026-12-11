"""Reread the actual returned trees with exact amounts; do not enumerate alternative trees."""
import json
from pathlib import Path
from fractions import Fraction as F

def load(p):
    return json.loads(p.read_text(encoding="utf-8"))

def verify_tree(t, prices):
    if isinstance(t, str):
        a,b = prices[t]
        return {t}, a, b, {t:[b/a]}
    assert len(t)>=2
    seen, start, end, paths = set(), F(0), F(0), {}
    for z in t:
        keys, a,b, routes = verify_tree(z, prices)
        assert seen.isdisjoint(keys)
        seen.update(keys)
        start,end = start+a, end+b
        paths.update(routes)
    return seen,start,end,{k:[end/start,*vals] for k,vals in paths.items()}

for p in sorted(Path("evidence").glob("*.json")):
    if p.stem.rsplit("-", 1)[-1] not in {"select", "guarantee", "certify"}:
        continue
    case,cmd=p.stem.rsplit("-",1)
    data=load(Path("cases",case+".json"))
    prices={k:(F(q)*F(a),F(q)*F(b)) for k,q,a,b in data["quotes"]}
    root=sum(b for a,b in prices.values())/sum(a for a,b in prices.values())
    out=load(p)
    if cmd=="guarantee":
        assert out["guaranteed"] == (case in {"rotation-A","below","single"})
        if out["guaranteed"]:
            assert F(out["rootRate"])==root
            continue
    if cmd!="select":
        A,B=map(set,(out["A"],out["B"]))
        assert A and B and A.isdisjoint(B) and (A | B) <= prices.keys()
        def rate(group):
            return sum(prices[k][1] for k in group)/sum(prices[k][0] for k in group)
        assert rate(A)==F(out["rateA"])==F(out["rateB"])==rate(B)>=root
        assert set(out["outside"])==prices.keys()-(A|B)
        assert (out["outsideRate"] is None if not out["outside"] else F(out["outsideRate"])==rate(out["outside"]))
        out=out["actual"]
    names,a,b,routes=verify_tree(out["tree"],prices)
    assert names==prices.keys() and b/a==root==F(out["rootRate"])
    st=[k for k in prices if all(x<y for x,y in zip(routes[k],routes[k][1:]))]
    wk=[k for k in prices if all(x<=y for x,y in zip(routes[k],routes[k][1:]))]
    assert wk and out["strictAll"]==st and out["weakAll"]==wk
    assert out["strictWinner"]==(st[0] if st else None) and out["weakWinner"]==wk[0]
    for field, winners in [("strictPath",st),("weakPath",wk)]:
        path=out[field]
        if not winners:
            assert path is None
        else:
            who=winners[0]
            assert [F(x["rate"]) for x in path]==routes[who]
            assert all(who in x["members"] for x in path) and path[-1]["members"]==[who]
    if cmd!="select": assert not st
    else:
        required={"rotation-A":["A"],"rotation-B":["B"],"greedy":["C"],"two-cuts":[],"single":["A"]}
        assert st==required[case]
    print(case, cmd, root, ','.join(st) or '∅', ','.join(wk), sep="\t")
