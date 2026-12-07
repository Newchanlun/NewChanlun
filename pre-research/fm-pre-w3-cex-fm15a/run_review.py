from pathlib import Path
import subprocess, json
from datetime import datetime
here = Path(__file__).resolve().parent
results = json.loads((here / "probe-results.json").read_text())
notes = [
"甲 1 辅助。四个切点 [1,2,4,5] 确有三个块，单切点有零块。",
"甲 1 辅助。同一行的 [2,4) 实际检验左端严格小于右端。",
"甲 1 辅助。取 n=5，[4,5) 的右端可等于 n。",
"甲 1 辅助。[1,2) 与 [2,4) 只共边界，按右开语义不交。",
"甲 3 基础界。n=3、切点 [0,1,2,3] 取到等号。",
"甲 2 唯一性。i=3 时 [2,4) 的两个候选块号都只能是 1。",
"甲 2 覆盖域。切点 [1,2,4,5]，i=1 在内，i=0、5 在外。",
"甲 1 辅助。跨两行仍是高行切点包含于低行切点，未倒置。",
"甲 1 主结论。低行 [2,4) 可真包含于高行 [1,5)，不要求所有块互不相交。",
"甲 1 辅助。陈述排除高块截断低块；命名比实际结论强，见观察。",
"甲 2 辅助。每行一个 Option，空地址也占一格；是 List.length_map 的特例。",
"甲 2 主结论。块号按半开端点取值，与单行唯一覆盖合用。",
"甲 2 无地址情形。行内无覆盖返回 some none；行越界返回外层 none。",
"甲 2 辅助。同一行 i=1、j=4 的块号 0、2 确可严格增加。",
"甲 2 辅助。若高行覆盖 i，则被保留的左右边界间必有低行块覆盖 i。",
"甲 3 相邻行引理。有两个有效行时比较它们，不涉及原始段到首行。",
"甲 3 主结论。原式只累计行间的 r 次粗化，少计生成首行的一次。",
"甲 3 深度推论。非空行 r 对应深度 r+1，原界只约束 r 次行间粗化。"]
for i, (name, tactics) in enumerate(results.items(), 1):
    if any("| \x60"+name+"\x60 |" in line for line in (here / "REPORT.md").read_text().splitlines()):
        continue
    logfile = here / f"enum-{i:02}.log"
    with logfile.open("w") as log:
        proc = subprocess.run(["orb", "bash", "lean.sh", "--run", "Enumerate.lean", str(i)],
                               cwd=here, stdout=log, stderr=subprocess.STDOUT)
    if proc.returncode:
        raise SystemExit(f"{name} 未完成，请读 {logfile}")
    rows = [list(map(int,l.split())) for l in logfile.read_text().splitlines()]
    limit = 6 if i < 16 else 9
    assert len(rows) == limit+1 and [r[1] for r in rows] == list(range(limit+1))
    assert all(r[0] == i and len(r)==7 for r in rows)
    total, qualified, live = [sum(r[col] for r in rows) for col in (2,3,4)]
    space = f"n≤{limit}，{total:,} 条链" if i<=7 else f"n≤{limit}，0 至 3 行，{total:,} 座塔"
    if i>=16:
        space += f"；ThreeFold 成立 {qualified:,}，其中存在满足行前提的取值 {live:,}"
    verdict = "须改" if i in (17,18) else "可冻结"
    row = f"| \x60{name}\x60 | 无反例，{space} | {('、'.join(tactics) or '均未闭合')} | {verdict} | {notes[i-1]} |\n"
    with (here/"REPORT.md").open("a") as f:
        f.write(row)
    print(f"{i}/18 {name} {total}", flush=True)
