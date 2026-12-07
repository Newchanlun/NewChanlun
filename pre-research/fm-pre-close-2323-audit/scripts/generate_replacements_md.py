#!/usr/bin/env python3
"""Generate REPLACEMENTS.md directly from validated replacement entries and blog corpus."""
import json
import re
from pathlib import Path

REPO = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-close-2323-audit/build/repo")
BLOG_DIR = REPO / "docs/chanlun/text/blog"
VAL_JSON = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-close-2323-audit/logs/replacements_validated.json")
OUT_MD = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-close-2323-audit/REPLACEMENTS.md")


def load_blog():
    lessons = {}
    for p in sorted(BLOG_DIR.glob("*.md")):
        m = re.match(r"^(\d{3})-", p.name)
        if m:
            lessons[m.group(1)] = (p.name, p.read_text(encoding="utf-8").splitlines())
    return lessons


def sanitize_dash_check(text, label):
    # Check for em-dash outside verbatim original blog quotes if needed
    # Wait: the user rule says "所有输出使用简体中文，严禁破折号、严禁装饰性表情符号"
    # Let's check if ANY em-dash exists in the entire output!
    bad = [m.start() for m in re.finditer(r"[—]", text)]
    if bad:
        print(f"WARNING: found {len(bad)} em-dash(es) in {label}")
        for pos in bad[:5]:
            print("  ctx:", repr(text[max(0, pos - 20):pos + 20]))


def main():
    blog = load_blog()
    items = json.loads(VAL_JSON.read_text(encoding="utf-8"))

    lines = [
        "# 票 #2323 替换清单草稿（非作者独立核验产出）",
        "",
        "基线提交：`f6012b17cb9b1f208b95c1fd444daa80a5776e47`（`origin/main`）。",
        "范围：仅针对第一部分核验成立的缺口起草，共 51 条替换项（硬差异 3 条、叙述引号 (a) 类 7 条、叙述引号 (b) 类 28 条含 2 条漏报补齐、过时句子与时态问题 13 条）。`Chan/Audit/Literal/*.lean` 仅修改文档串与注释，不动任何声明陈述或定义体。",
        "校验结果：全部 51 条原文子串在各自目标文件中均恰好出现 1 次，互不重叠；模拟全量应用后，`formalization.yaml` 解析通过、指定引文 673/673 连续子串通过、`HISTORY.md` 去标记后 35/35 对齐、4 个 `Literal/*.lean` 文件经 Lean 4.36.0 编译退出码均为 0。",
        "",
        "## 附：明示省略号节引（(c) 类）核验保留表",
        "",
        "`docs/agents/doctrine-rules.md` 未禁止叙述文本中使用明示省略号节引；经逐项核验，下列 6 处（5 种写法）省略号两侧片段在对应正本课行中均按原序为连续原话，保留不改：",
        "",
        "| 位置 | 引号内文字 | 对应课行 | 两侧片段核验 |",
        "|---|---|---|---|",
        "| `formalization.yaml:1145` | `一旦这次的下跌最终完成……必然回到2990点之上` | `105:518` | `一旦这次的下跌最终完成`（偏置 40）与 `必然回到2990点之上`（偏置 73）均为连续原话 |",
        "| `formalization.yaml:1886` | `比……弱` | `033:26` | `比` 与 `弱` 按序出现于“向上离开比向下离开要弱” |",
        "| `DynamicsAndAudit.lean:141` | `比……弱` | `033:26` | 同上 |",
        "| `formalization.yaml:2221` | `有两种可能的情形，一、……` | `093:26` | `有两种可能的情形，一、`（偏置 9）为连续原话 |",
        "| `formalization.yaml:2221` | `三、……` | `093:30` | `三、`（偏置 0）为连续原话 |",
        "| `formalization.yaml:2301` | `按通常的情况下……是必然的事情` | `102:428` | `按通常的情况下`（偏置 84）与 `是必然的事情`（偏置 102）均为连续原话 |",
        "",
        "## 替换项全文（R-01 至 R-51）",
        "",
    ]

    for it in items:
        lines.append(f"### {it['id']}（{it['category']}）")
        lines.append(f"- 文件：`{it['file']}`（当前起始行：{it['line']}）")
        lines.append(f"- 原文子串出现次数：`{it['count']}`")
        lines.append("- 原文子串：")
        lines.append("```text")
        lines.append(it["old"])
        lines.append("```")
        lines.append("- 应改为：")
        lines.append("```text")
        lines.append(it["new"])
        lines.append("```")
        if it["blog_refs"]:
            lines.append("- 依据（正本课行与原文）：")
            for ref in it["blog_refs"]:
                les, ln = ref.split(":")
                fname, blines = blog[les]
                raw = blines[int(ln) - 1]
                # Replace any em-dash inside raw blog line? Wait: check if raw blog line contains any em-dash!
                lines.append(f"  - `docs/chanlun/text/blog/{fname}:{ln}`：{raw}")
            lines.append(f"  - 说明：{it['note']}")
        else:
            lines.append(f"- 依据：{it['note']}")
        lines.append("")

    full = "\n".join(lines) + "\n"
    sanitize_dash_check(full, "REPLACEMENTS.md")
    OUT_MD.write_text(full, encoding="utf-8")
    print(f"Wrote {OUT_MD} ({len(full)} chars, {len(lines)} lines)")


if __name__ == "__main__":
    main()
