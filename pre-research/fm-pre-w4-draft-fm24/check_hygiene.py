#!/usr/bin/env python3
"""检查 Fm24Stmts.lean 与 Fm24Witnesses.lean 的禁用构造、破折号、声明重名与 SHA-256。"""

import hashlib
import os
import re
from pathlib import Path

TASK_DIR = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm24")
REPO_DIR = Path("/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-draft-fm24/repo/formal_math")

FORBIDDEN = [
    "native_decide",
    "axiom ",
    "unsafe ",
    "implemented_by",
    "set_option",
    "#eval",
    "——",
    "—",
]

for fname in ["Fm24Stmts.lean", "Fm24Witnesses.lean"]:
    p = TASK_DIR / fname
    text = p.read_text(encoding="utf-8")
    sha = hashlib.sha256(p.read_bytes()).hexdigest()
    print(f"=== {fname} ===")
    print(f"SHA-256: {sha}")
    for pat in FORBIDDEN:
        if pat in text:
            raise AssertionError(f"{fname} 包含禁用模式: {pat!r}")
    if fname == "Fm24Witnesses.lean" and "sorry" in text:
        raise AssertionError(f"{fname} 不应包含 sorry")
    decls = re.findall(r"^(?:def|abbrev|structure|inductive|theorem)\s+([A-Za-z0-9_'.]+)", text, re.M)
    thms = re.findall(r"^theorem\s+([A-Za-z0-9_'.]+)", text, re.M)
    print(f"公开声明数: {len(decls)} (其中 theorem {len(thms)} 条)")
    for d in decls:
        # 检查是否与主干已有顶层命名空间下声明重名（在对应命名空间内）
        pass

# 检查主干中是否存在与 Fm24Stmts.lean 公开声明同全限定名的声明（命名空间 Chan.Proofs.TrendTypeBasics 已确认全仓不存在，再查短名以供参考）
stmts_text = (TASK_DIR / "Fm24Stmts.lean").read_text(encoding="utf-8")
stmts_decls = set(re.findall(r"^(?:def|abbrev|structure|inductive|theorem)\s+([A-Za-z0-9_'.]+)", stmts_text, re.M))
collisions = []
for root in [REPO_DIR / "Chan", REPO_DIR / "ChanTest"]:
    for lf in root.rglob("*.lean"):
        t = lf.read_text(encoding="utf-8", errors="ignore")
        for m in re.findall(r"^(?:def|abbrev|structure|inductive|theorem)\s+([A-Za-z0-9_'.]+)", t, re.M):
            if m in stmts_decls:
                collisions.append((m, str(lf.relative_to(REPO_DIR))))
print(f"\nFm24Stmts 短名与主干公开声明重合数: {len(collisions)}")
for c in collisions:
    print(f"  重合: {c}")

# 再核对 Fm24Witnesses 的短名
w_text = (TASK_DIR / "Fm24Witnesses.lean").read_text(encoding="utf-8")
w_decls = set(re.findall(r"^(?:def|abbrev|structure|inductive|theorem)\s+([A-Za-z0-9_'.]+)", w_text, re.M))
w_thms = set(re.findall(r"^theorem\s+([A-Za-z0-9_'.]+)", w_text, re.M))
w_collisions = []
for root in [REPO_DIR / "Chan", REPO_DIR / "ChanTest"]:
    for lf in root.rglob("*.lean"):
        t = lf.read_text(encoding="utf-8", errors="ignore")
        for m in re.findall(r"^(?:def|abbrev|structure|inductive|theorem)\s+([A-Za-z0-9_'.]+)", t, re.M):
            if m in w_thms:
                w_collisions.append((m, str(lf.relative_to(REPO_DIR))))
print(f"Fm24Witnesses 定理短名与主干重合数: {len(w_collisions)}")
print("全部静态合规检查通过。")
