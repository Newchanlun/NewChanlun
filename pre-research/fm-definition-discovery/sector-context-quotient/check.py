"""Check exact emitted prices, both native readouts and the concrete controls."""
import csv
import sys
from fractions import Fraction as F
from pathlib import Path

out = Path(sys.argv[1])


def read(name):
    with (out / name).open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def records(name):
    rows = read(name)
    assert [int(r["tick"]) for r in rows] == list(range(242))
    return {k: [F(r[k]) for r in rows] for k in rows[0] if k != "tick"}


for case, axis in (("scale", 0), ("second", 1), ("alias", None)):
    leaves = records(f"{case}.tsv")
    raw_rows = read(f"{case}-book.tsv")
    decision = raw_rows.pop()
    assert decision["行"] == "判决"
    if axis is None:
        assert decision["p96"] == "等价"
        tapes = leaves
        assert tapes["A"][96] != tapes["B"][96]
    else:
        assert decision["p96"] == "不等价" and decision["p180"] == f"分离拍={(180, 228)[axis]}"
        tapes = records(f"{case}-witness.tsv")
        for k in leaves:
            assert tapes[k] == leaves[k]
            assert tapes[k + "S"] == [(x + s) / 2 for x, s in zip(tapes[k], tapes["S"])]
    expected = ["A", "B"] if axis is None else ["A", "B", "S", "A+S 等权", "B+S 等权"]
    assert [r["行"] for r in raw_rows] == expected
    coords = {}
    for name, r in zip(tapes, raw_rows):
        v = tapes[name]
        assert min(v) > 0 and r["正价"] == "true" and r["段数"] == "10" and r["笔数"] == "56"
        m = coords[name] = (v[180] - v[96], v[228] - v[96])
        assert (F(r["m1"]), F(r["m2"])) == m
        assert tuple(F(r[x]) for x in ["p96", "p180", "p228"]) == tuple(v[i] for i in [96, 180, 228])
        u = min(m) > 0
        assert r["完整签名"] == ("U" if u else "E")
        assert r["全窗分支"] == r["去尾分支"] == ("上涨" if u else "向上扩展")
        assert "[6,10)@144:(some 240)" in r["全窗实枢"] and "[6,9)@144:(some 228)" in r["去尾实枢"]
    if case == "scale":
        assert tapes["B"] == [2*x for x in tapes["A"]]
    if axis is None:
        assert coords["A"] == coords["B"]
    else:
        assert coords["AS"][axis] == 0 < coords["BS"][axis]
        assert min(coords["AS"][1-axis], coords["BS"][1-axis]) >= F(1, 16)
        if case == "second":
            assert coords["A"][0] == coords["B"][0]
    print(case, decision["p96"], *[str(tuple(map(str, m))) for m in coords.values()], sep="\t")

# Still-positive, same three source prices, but one of the other 239 quotes violates the domain.
data = (out / "scale.tsv").read_text().splitlines()
t, a, b = data[1].split("\t")
data[1] = f"{t}\t{F(a)+1}\t{b}"
(out / "outside.tsv").write_text("\n".join(data) + "\n")
