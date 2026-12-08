"""从已核对的运行日志汇总报告中的穷举数据。"""
from pathlib import Path
import re

root = Path(__file__).parent
data = (root / "enumeration.log").read_text()
parts = re.split(r"^价格域 (\d+)，初始方向 (上|下)，按长度的历史数 #\[([^\]]*)\]\s*$", data, flags=re.M)
scans = {}
for q, d, counts, chunk in zip(parts[1::4], parts[2::4], parts[3::4], parts[4::4]):
    byk = {int(k): {name: int(n) for name, n in re.findall(r"(\w+) := (\d+)", row)}
           for k, row in re.findall(r"延迟 (\d+)：\{([^}]+)\}", chunk)}
    anchor = tuple(map(int, re.search(r"差异）：\((\d+), \((\d+), (\d+)\)\)", chunk).groups()))
    scans[int(q), d] = ([int(n) for n in counts.split(",")], byk, anchor)
assert len(scans) == 10
for q in range(5):
    assert scans[q, "上"] == scans[q, "下"]
fields = ["checks", "rangeRewrite", "spanRewrite", "countDiff",
          "sealedDiff", "sealedPresent", "sealedRewrite"]
s = [
    "## 独立穷举：全历史至长度 6",
    "",
    "[脚本](Enumerate.lean) 生成每个 `Fin q` 上所有合法闭区间，再取长度 0 至 6 的全部有序历史。对归属直接调用草稿读数，余项从基线规范化结果投影。分别跑两种初始策略，表列每种策略的结果；两种计数一致。",
    "",
    "| 价格域 | 合法单根种数 | 每策略历史数 | 每策略零延迟下标比较 | 归属差异 |",
    "| :-- | --: | --: | --: | --: |",
]
for q in range(5):
    lengths, byk, _ = scans[q, "上"]
    s.append(f"| `Fin {q}` | {lengths[1]:,} | {sum(lengths):,} | {byk[0]['checks']:,} | {byk[0]['ownerDiff']:,} |")
both = 2 * sum(scans[q, "上"][1][0]["checks"] for q in [2, 3, 4])
s += [
    "",
    f"要求的三个非平凡价格域、两种方向合计 **{both:,} 次**有效零延迟归属比较，差异为 0。",
    "另专门试了空历史、单根、首对包含、连续包含、包含链后反向、等值多组。首对 `[0,3],[1,2]` 向上归成 `[1,3]`，向下归成 `[0,2]`，两根的归属却都为 0；反向例 `[0,0],[1,3],[2,2],[0,0]` 的归属为 0、1、1、2。完整轨迹见 [enumeration.log](enumeration.log)。",
    "",
    "下表取 `Fin 4`，每种策略分别得到这些数。真实改写要求两次读取都为 `some`；落定读数为去掉末项后按输出下标取值域。",
    "",
    "| 延迟 | 有效比较 | 已有值域改写 | 已有跨度改写 | 总根数变化 | 落定读数变化 | 两边均已落定 | 已落定值域改写 |",
    "| --: | --: | --: | --: | --: | --: | --: | --: |",
]
for k, row in scans[4, "上"][1].items():
    s.append("| " + " | ".join([str(k), *(f"{row[f]:,}" for f in fields)]) + " |")
s += [
    "",
    "长度上限是 6，因而 `k=5` 只剩自比，不支持有限上界。其余价格域逐项计数见 [原始日志](enumeration.log)；[计数交叉检查](counts.log) 独立用每长度的笛卡尔积大小和有效下标数核对覆盖。",
    "",
]
obs = [
    "对每个完整历史中已落定的项，取其实际来源末端 `i`，分别在读到 `i` 和 `i+1` 时按同一输出下标读落定值域。每种初始策略得到：",
    "",
    "| 价格域 | 已落定项比较数 | 零步差异 | 一步差异 |",
    "| :-- | --: | --: | --: |",
]
for q in [2, 3, 4]:
    a, b, c = scans[q, "上"][2]
    obs.append(f"| `Fin {q}` | {a:,} | {b:,} | {c:,} |")
obs += [""]
p = root / "REPORT.md"
r = p.read_text()
r = r.replace("## 内核与单步战术探针", "\n".join(s) + "\n## 内核与单步战术探针", 1)
r = r.replace("## 环境与复跑", "\n".join(obs) + "\n## 环境与复跑", 1)
p.write_text(r)
