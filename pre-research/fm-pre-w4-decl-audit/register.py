from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
import re
import subprocess

import yaml

BASE = "dbb91e0dbb40e51c31210d7258e54891cb4b56ec"
wave1 = "ce46b9dbd552095e368e2dd0253bb966b048b5d2"
here = Path(__file__).resolve().parent
yaml_path = Path("formal_math/formalization.yaml")
history_path = Path("formal_math/HISTORY.md")
source = yaml_path.read_text()
before = yaml.safe_load(source)
assert subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip() == BASE
assert subprocess.check_output(["git", "show", f"{BASE}:{yaml_path}"], text=True) == source
assert [d["id"] for d in before] == [f"B-{i}" for i in range(1, 47)]

prefix = "Chan.Audit."
paths = ["formal_math/Chan/Audit/" + d for d in ("Math", "Separation", "Cases")]
paths += ["formal_math/ChanTest/Closeout2322Witnesses.lean"]
grep = subprocess.check_output(["git", "grep", "-nE", r"^(namespace|theorem) ", BASE, "--", *paths], text=True)
namespace, found = {}, {}
for line in grep.splitlines():
    _, path, lineno, decl = line.split(":", 3)
    kind, name = decl.split()[:2]
    if kind == "namespace":
        namespace[path] = name
    else:
        name = name.rstrip(":")
        found[f"{namespace[path]}.{name}"] = (path, int(lineno))

entries = {}
for line in (here / "ledger-data.txt").read_text().splitlines():
    idx, status, names, scope = line.split("|")
    entries[int(idx)] = (status, [prefix + n for n in names.split()], scope)

requested = {1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21,
             23, 24, 25, 26, 28, 29, 31, 32, 36, 38, 41, 42, 43, 44, 45}
partial = {6, 10, 17, 22, 37}
assert entries.keys() == requested | partial
assert {i for i, (status, _, _) in entries.items() if not status} == partial
assert all(before[i - 1]["target_audit_status"] == entries[i][0] for i in requested)
assert all(before[i - 1]["audit_status"] is None for i in partial)

chunks = re.split(r'(?=^- id: "B-\d+"$)', source, flags=re.M)
assert chunks[0] == "" and len(chunks) == 47
expected = deepcopy(before)
planned = set()
all_refs = {}
report = ["# W4 审计线台账登记", "", f"基线：`{BASE}`。", "",
          "| 组 | 原状态 | 新状态 | 主干证据 | 台账范围原句 |",
          "|---|---|---|---|---|"]
sync = []

def change(i, key, old_bytes, new_bytes, new_value):
    assert chunks[i].count(old_bytes) == 1, (i, key)
    chunks[i] = chunks[i].replace(old_bytes, new_bytes, 1)
    planned.add((i, key))
    expected[i - 1][key] = new_value

for i, (status, names, scope) in entries.items():
    row = before[i - 1]
    a = row["audit_status"]
    assert not status or a in (None, status)
    b = status or a
    if b != a:
        change(i, "audit_status", "  audit_status: null\n",
               f'  audit_status: "{b}"\n', b)
    current = row["history_revision"]
    for name in names:
        all_refs[name] = found[name]
    new_names = [name for name in names if not current or name not in current]
    if scope:
        ticket = 2626 if i <= 5 else 2627 if i <= 9 else 2628 if i <= 14 else 2629 if i <= 23 else 2630 if i <= 40 else 2631
        pr = 2636 if ticket <= 2628 else 2637
        lead = f"依 #{ticket} 与 PR #{pr}，"
        addition = lead + scope
        if new_names:
            addition += "证据：" + "、".join(new_names) + "。"
        line = re.search(r"^  history_revision: (.*)$", chunks[i], re.M).group(1)
        value = f"{current}{addition}" if current else addition
        if current:
            assert line.startswith('"') and line.endswith('。"'), i
            new_line = line[:-1] + json.dumps(addition, ensure_ascii=False)[1:]
        else:
            assert line == "null", i
            new_line = json.dumps(addition, ensure_ascii=False)
        change(i, "history_revision", f"  history_revision: {line}\n",
               f"  history_revision: {new_line}\n", value)
    else:
        assert not new_names and current
        scope = current.split("已由 PR #2561 入库：")[-1]
    report.append(f"| B-{i} | {a or '空'} | {b or '空'} | " +
                  ("、".join(f"`{name}`" for name in names) or "无对应 Lean 声明") +
                  f" | {scope} |")

old = "待下游 Chan/Audit/Math 证成对应 043:30 的分离见证 b16_exAnteAndExPostSeparated。"
new = ("对应 043:30 的分离以主干行情见证 Chan.Audit.Separation.Fm83Consol.b16_samePrefixDifferentConfirmation"
       " 与 Chan.Audit.Separation.Fm83Consol.b16_postHocCannotBePrefixSignal"
       " 替代 b16_exAnteAndExPostSeparated 的 DivergenceObs 标签级对照：同一前缀的在线信号不能被随后缀而变的后验确认所替代。")
change(16, "exact_proposition", old, new, before[15]["exact_proposition"].replace(old, new))
sync.append(("B-16 exact_proposition 末句", old, new))

old = "待证反例陈述"
new = "已入库否证"
change(42, "delivery_state", f'  delivery_state: "{old}"\n',
       f'  delivery_state: "{new}"\n', new)
sync.append(("B-42 delivery_state", old, new))

d2 = "ChanTest.Closeout2322Witnesses.thm_returnUnderBudget_refuted_all_deadlines"
all_refs[d2] = found[d2]
old = "（#2322 留待项 L11）"
new = "（#2322 留待项 L11；前一条为计划附录 D2 否定结果，证据保留在原声明位置）"
assert f"{d2} 与 ChanTest.Closeout2322Witnesses.thm_overshoot_satisfies_crossing{old}" in chunks[17]
change(17, "history_revision", old, new, expected[16]["history_revision"].replace(old, new))
sync.append(("B-17 history_revision 的 D2 处", old, new))
sync.append(("B-25 history_revision 的 M14 处", "null", expected[24]["history_revision"]))

unchanged = {
    27: "术语治理，不以行情作真假检验；保留原说明。",
    30: "命题分类，不以行情作真假检验；保留原说明。",
    33: "原为不可证伪，保留原值和原文。",
    34: "原为不可证伪，保留原值和原文。",
    35: "原为不可证伪，保留原值和原文。",
    39: "量词与概率措辞登记，不以行情作真假检验；不动原条目。",
    40: "总计划排除，原样保留。",
    46: "辅助方法不纳入主线，原样保留。",
}
assert set(unchanged) | entries.keys() == set(range(1, 47))
report += ["", "## 其余不动组", ""]
report += [f"* B-{i}：{note}" for i, note in unchanged.items()]
report += ["", "## 四处同步", ""]
for item, prev, post in sync:
    report += [f"* {item}：", f"  原：{prev}", f"  新：{post}"]

candidate = "".join(chunks)
after = yaml.safe_load(candidate)
assert after == expected
assert [tuple(row) for row in after] == [tuple(row) for row in before]
diff = {(i, k) for i, (a, b) in enumerate(zip(before, after), 1) for k in a if a[k] != b[k]}
assert diff == planned
assert {i for i, _ in diff}.isdisjoint(unchanged)
assert all(before[i - 1]["audit_status"] == after[i - 1]["audit_status"] for i in partial)
for i, (_, names, _) in entries.items():
    assert all(name in after[i - 1]["history_revision"] for name in names)

history = (
    f"- **B-1 至 B-46 审计线台账登记**（2026-12-08，#2626 至 #2631）：依 PR #2636"
    f"（合入提交 `{wave1}`）与 PR #2637（合入提交 `{BASE}`），"
    "将 B-1、B-4、B-5、B-7、B-8、B-11、B-12、B-13、B-14、B-15、B-16、B-18、B-19、B-20、B-21、B-24、B-25、B-26、B-28、B-29、B-31、B-32 记为已分离；"
    "B-2、B-3、B-9、B-23、B-36、B-38 维持已否证，B-42 维持已否证并同步交付状态；"
    "B-41、B-44 保持判例记录，B-43、B-45 保持不可证伪。"
    "B-41 只重算 FM60A-026 局部折线与另两例各一处接口，其余部分不可回归。"
    "B-16 改用主干行情的在线信号与后验确认分离，B-25 的 M14 子项为已否证。"
    "B-6 缺历史逆势跳空两读法的共同输入，B-10 缺旧字面载体所需的均线字段读取，B-17 未直接对照早晚两种保证，"
    "B-22 未证成非背驰类向上，B-37 缺实际终结层接口；五组只记部分证据，实际状态留空。"
    "B-17 的计划附录 D2 否定结果仍在原处。B-27、B-30、B-39 分属术语治理、命题分类、量词与概率措辞登记，实际状态留空，目标状态不改。"
    "B-33、B-34、B-35 保持不可证伪。B-40 按总计划排除，B-46 属不纳入主线的辅助方法，两组实际状态留空。"
)
raw_history = history_path.read_text()
assert raw_history.endswith("\n") and history not in raw_history
yaml_path.write_text(candidate)
assert yaml.safe_load(yaml_path.read_text()) == expected
history_path.write_text(raw_history + history + "\n")

keys = Counter(k for _, k in diff)
report += ["", "## HISTORY.md 新条目", "", history, "", "## 结构差分", "",
           f"实际变更 {len(diff)} 个组字段：{dict(sorted(keys.items()))}。"
           "已用 yaml.safe_load 前后解析，并逐组核对预设值。字段布局、引文及其余键值不变。",
           "", "## 声明定位", ""]
report += [f"* `{name}`：`{path}:{ln}`" for name, (path, ln) in sorted(all_refs.items())]
(here / "REPORT.md").write_text("\n".join(report) + "\n", encoding="utf-8")
print(f"yaml.safe_load：{len(after)} 组；结构差分 {len(diff)} 个字段：{dict(sorted(keys.items()))}；未计划差分 0；{len(all_refs)} 个不同全限定名核符")
