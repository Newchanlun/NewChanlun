import csv
from collections import Counter
from pathlib import Path

rules = ("C", "N", "S0C", "S0N", "S1C", "S1N")
families = ("Z4", "Z5", "U")
lens = {"Z4": (170, 492, 1414, 4074, 11728, 33772, 97240, 279994),
        "Z5": (380, 1342, 4706, 16544, 58112, 204182, 717342, 2520286),
        "U": (64, 256, 1024, 4096, 16384, 65536, 262144)}
old_ref = {"Z4": (960, 21140, 14638, 14638, 960, 21140),
           "Z5": (7200, 219454, 168186, 168186, 7200, 219454),
           "U": (1188, 14419, 175596, 175596, 1188, 14419)}
fields = ("total", "old_yes", "old_no", "empty", "empty_old_yes", "empty_old_no",
          "nonempty_old_no", "empty_nonzero_start", "min_start_1", "min_start_2", "min_start_ge3")

def read_tsv(name):
    return list(csv.reader(Path(name).read_text().splitlines(), delimiter="\t"))

totals, lengths = {}, {}
examples = {r: [] for r in rules}
for f in families:
    for tag, family, rule, n, *data in read_tsv(f"{f}.raw.tsv"):
        n = int(n)
        assert family == f
        if tag == "Q":
            assert data[0] == "0" and data[2:4] == ["1", "0"]
            examples[rules[int(rule)]].append((n, family, data[-1], int(data[1]),
                                               [tag, family, rule, str(n), *data]))
        else:
            assert tag == "L" and (rule, f, n) not in lengths
            c = tuple(map(int, data))
            t, yes, no, empty, ey, en, nn, alt, i1, i2, i3 = c
            assert t == lens[f][n-3] and t == yes+no
            assert empty == ey+en and no == en+nn and alt == en == i1+i2+i3
            lengths[rule, f, n] = c
    for rid, r in enumerate(rules):
        c = tuple(map(sum, zip(*(lengths[r, f, n] for n in range(3, 3+len(lens[f]))))))
        assert c[2] == old_ref[f][rid], (r, f, c[2], old_ref[f][rid])
        totals[r, f] = c

selected = {}
for r in rules:
    selected[r] = sorted(examples[r])[:2]
    assert len(selected[r]) == 2
    # 每个例子的长度也是任一输入族第一次出现非零起点的长度。
    assert {e[0] for e in selected[r]} == {min(n for (rr, _, n), c in lengths.items() if rr == r and c[7])}

with Path("witnesses.tsv").open("w", newline="") as f:
    csv.writer(f, delimiter="\t", lineterminator="\n").writerows(e[4] for r in rules for e in selected[r])

def fmt(n):
    return f"{n:,}"

def shares(c):
    return tuple(c[i]/c[0] for i in (3, 4, 5))

with Path("counts.tsv").open("w", newline="") as f:
    w = csv.writer(f, delimiter="\t", lineterminator="\n")
    w.writerow(("scope", "rule", "family", "segments", *fields, "empty_fraction",
                "empty_old_yes_fraction", "empty_old_no_fraction"))
    for (r, fam), c in totals.items():
        w.writerow(("all", r, fam, "", *c, *(f"{p:.12f}" for p in shares(c))))
    for (r, fam, n), c in sorted(lengths.items(), key=lambda x: (rules.index(x[0][0]), families.index(x[0][1]), x[0][2])):
        w.writerow(("length", r, fam, n, *c, *(f"{p:.12f}" for p in shares(c))))

def table(rows):
    rows = list(rows)
    return ["| " + " | ".join(str(v) for v in row) + " |" for row in rows]

def render_example(item):
    n, f, s, i, _ = item
    assert f == "U"
    letters = {"2": "W", "100": "L", "111": "M", "122": "H"}
    return "".join(letters[c] for c in s.split()), n, i

def percent_cell(c):
    return " / ".join(f"{fmt(c[i])}（{p:.2%}）" for i, p in zip((3, 4, 5), shares(c)))

print_source = Path("oracle.log").read_text()
assert "通过 6624 条" in print_source
counts = Counter()
distinct = set()
for _, f, ri, n, *xs in read_tsv("samples.tsv"):
    key = (f, int(ri), int(n), xs[-1])
    assert key not in distinct
    distinct.add(key)
    counts[key[:3]] += 1
assert counts == Counter({(f, ri, n): 48 for f in families for ri in range(6)
                          for n in range(3, 3+len(lens[f]))})

if __name__ == "__main__":
    import sys
    if sys.argv[1:] == ["--stage-witnesses"]:
        sys.exit(0)
    assert "通过 12 条" in Path("witnesses.log").read_text()
    assert not any(c[6] for c in totals.values())
    conclusion = "三个输入族的 18 个规则组合中，旧规范无塔的输入全部恢复成空塔，恢复为非空塔的条数均为 0；新空塔中还能从非零起点成块的条数，与旧无塔条数逐格相等。"
    out = ["# 塔顶只查起点 0：空塔普查", "", conclusion, "", "## 表一：规则 × 输入族", "",
           "C＝默认九段；N＝无上限；S0C/S0N、S1C/S1N＝目标深度 0、1，末字母为子规则。Z4/Z5 是价位 0–4/0–5 的交替共端链（3–10 段）；U 是四字母一般段列（3–9 段），作为初始 Stage、深度 0。粗化取首段方向。",
           "「偏移」指新空塔在初始段列的某个非零起点有非空 `ends`；后三栏按最小起点分箱。空塔的切点行表是 `[]`。", ""]
    head = ("规则", "族", "总数", "旧有塔", "旧无塔", "新空塔", "空·旧有", "空·旧无", "新非空·旧无", "偏移", "1", "2", "≥3")
    tab1 = table([head, ("---", "---", *("---:",)*len(fields)),
                  *((r, fam, *map(fmt, totals[r, fam])) for r in rules for fam in families)])
    out += tab1
    out += ["", "旧无塔数 18 格全部与前序报告相同。", "", "## 表二：各长度的新空塔", "",
            "每格为「全部空塔 / 空·旧有 / 空·旧无」的条数与占比，三个占比的分母均为该输入族该长度的总条数；百分比保留两位。"]
    for r in rules:
        out += ["", f"### {r}", ""]
        out += table([("段数", "Z4", "Z5", "U"), ("---:", "---:", "---:", "---:"),
                      *((n, *(percent_cell(lengths[r, f, n]) if (r, f, n) in lengths else "—" for f in families))
                        for n in range(3, 11))])
    validation = ("固定种子 `mt19937_64(229604)`，在每个族的各长度内无放回蓄水池抽样 48 条。每条规则 Z4、Z5 各 384/384，U 336/336，合计 6,624/6,624。"
                  "逐条比较空塔标记和全部原坐标切点行，并比对旧规范接受性及空塔的最小可成块起点。"
                  "Z4、Z5 由 Lean 从规则重新求行、构造真实 `LevelTower` 并直接调用 `IsTopZeroCanonical`；"
                  "U 在一般 `Stage` 上用原 `realize`、`DeterministicBlocks`、`ends` 检查同一条款。")
    out += ["", "## Lean 对拍", "", validation, "", "## 每规则的两个最短见证", "",
            "按三族合并后的最短段数取例，同长按枚举次序取前两条。12 个规则×见证另经 Lean 逐条复核。"
            "U 的字母：W＝↓[0,2]，L＝↑[0,0]，M＝↑[1,1]，H＝↑[2,2]。所有见证的最小可成块起点都是 1。", ""]
    witnesses = [f"- {r}（{render_example(items[0])[1]} 段）："
                 + "、".join(f"`{render_example(e)[0]}`" for e in items) for r, items in selected.items()]
    out += witnesses
    wall = {f: Path(f"{f}.time").read_text().splitlines()[0].split()[1] for f in families}
    sample_time = Path("sample.time").read_text().splitlines()[0].split()[1]
    oracle_time = print_source.split("\nreal ")[-1].splitlines()[0]
    witness_time = Path("witnesses.log").read_text().split("\nreal ")[-1].splitlines()[0]
    out += ["", "## 复现", "",
            "在本目录运行。C++ 继承前序 `enumerate.cpp` 的规则、粗化与输入生成；`lean.sh` 只读使用 TopZero 原树的预编译库。", "",
            "```sh", "set -e", "clang++ -O3 -std=c++17 enumerate.cpp -o enum-empty",
            "/usr/bin/time -p bash -ec 'for f in Z4 Z5 U; do ./enum-empty sample \"$f\"; done' > samples.tsv 2>sample.time",
            "/usr/bin/time -p ./lean.sh --run Oracle.lean samples.tsv > oracle.log 2>&1",
            'for f in Z4 U Z5; do /usr/bin/time -p ./enum-empty count "$f" >"$f.raw.tsv" 2>"$f.time"; done',
            "python3 report.py --stage-witnesses",
            "/usr/bin/time -p ./lean.sh --run Oracle.lean witnesses.tsv > witnesses.log 2>&1",
            "python3 report.py", "```",
            f"墙钟：抽样 {sample_time} 秒，样本对拍 {oracle_time} 秒；计数 Z4 {wall['Z4']} 秒、Z5 {wall['Z5']} 秒、U {wall['U']} 秒；见证对拍 {witness_time} 秒。",
            "机器可读结果：`counts.tsv`；验证明细：`samples.tsv`、`oracle.log`、`witnesses.tsv`、`witnesses.log`。三个输入族均已跑完。"]
    assert len(out) <= 150, len(out)
    Path("REPORT.md").write_text("\n".join(out)+"\n")
