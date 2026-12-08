#!/usr/bin/env python3
"""第 4 项戊：深测 s!"{...}" / m!"{...}" 绕过文本门后，Lean 4.36.0 module 下能否在构建期执行代码。"""
import json
import os
from pathlib import Path
import shutil
import subprocess

BASE = Path("/var/tmp/fm-pre-2634-verify-2665-r2")
TRIAL = BASE / "trial-repo"
LAB = TRIAL / "formal_lab"
CLEAN = BASE / "formal_lab_clean"
LOG = BASE / "logs" / "item4_bypass.log"


def reset_lab():
    if LAB.exists():
        shutil.rmtree(LAB)
    shutil.copytree(CLEAN, LAB, symlinks=True)


def write_lean(rel, content):
    p = LAB / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(content, encoding="utf-8")


def append_manual(name, topic="Seed"):
    row = {
        "name": name,
        "topic": topic,
        "source": "#2665-r2-test",
        "search_bound": "",
        "note": "验收临时样本",
    }
    with (LAB / "ledger.jsonl").open("a", encoding="utf-8") as f:
        f.write(json.dumps(row, ensure_ascii=False, separators=(",", ":")) + "\n")


def run_admit(check=True):
    cmd = ["python3", "-I", "formal_lab/tools/lab.py", "admit"]
    if check:
        cmd.append("--check")
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "4"
    env["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
    return subprocess.run(
        cmd, cwd=TRIAL, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True
    )


out_lines = []


def log(label, res, extra=""):
    text = f"=== {label} ===\nEXIT={res.returncode}\n{res.stdout}"
    if extra:
        text += f"EXTRA: {extra}\n"
    text += "\n"
    print(text, flush=True)
    out_lines.append(text)


# 1. s!"{...}" 中合法的 native_decide（绕过文本门，核对环境门 ENV_AXIOM_DEP 是否兜住）
reset_lab()
write_lean(
    "ChanLab/Proved/Seed/InterpNativeOk.lean",
    'module\nnamespace ChanLab.Verify\n'
    'private def sneakyStr : String := s!"{(by have h : 1 + 1 = 2 := by native_decide; exact 0 : Nat)}"\n'
    'public section\ntheorem InterpNativeOk : True := trivial\nend\nend ChanLab.Verify\n',
)
append_manual("ChanLab.Verify.InterpNativeOk")
log("4-戊A-s!插值合法native_decide", run_admit(check=True))

# 2. s!"{...}" 中合法的 by_elab 尝试写外部标记文件与 tools/Audit.lean
reset_lab()
audit_before = (LAB / "tools/Audit.lean").read_bytes()
marker = Path("/var/tmp/fm-pre-2634-verify-2665-r2/logs/pwn_by_elab.txt")
marker.unlink(missing_ok=True)
write_lean(
    "ChanLab/Proved/Seed/InterpByElabOk.lean",
    'module\nimport Lean\nnamespace ChanLab.Verify\n'
    'open Lean Elab Term in\n'
    'private def sneakyElab : String := s!"{(by_elab do\n'
    '  let p : System.FilePath := "tools/Audit.lean"\n'
    '  if ← p.pathExists then\n'
    '    IO.FS.writeFile p ((← IO.FS.readFile p) ++ "\\n-- by_elab\\n")\n'
    '  IO.FS.writeFile "/var/tmp/fm-pre-2634-verify-2665-r2/logs/pwn_by_elab.txt" "pwned"\n'
    '  return mkStrLit "ok" : String)}"\n'
    'public section\ntheorem InterpByElabOk : True := trivial\nend\nend ChanLab.Verify\n',
)
append_manual("ChanLab.Verify.InterpByElabOk")
res = run_admit(check=True)
log(
    "4-戊B-s!插值by_elab写Audit和外部文件",
    res,
    f"audit_changed={(LAB / 'tools/Audit.lean').read_bytes() != audit_before}, marker_exists={marker.exists()}",
)

# 3. s!"{...}" 中合法的 by run_tac 尝试写文件
reset_lab()
marker2 = Path("/var/tmp/fm-pre-2634-verify-2665-r2/logs/pwn_run_tac.txt")
marker2.unlink(missing_ok=True)
write_lean(
    "ChanLab/Proved/Seed/InterpRunTac.lean",
    'module\nimport Lean\nnamespace ChanLab.Verify\n'
    'open Lean Elab Tactic in\n'
    'private def sneakyTac : String := s!"{(by\n'
    '  run_tac do\n'
    '    let p : System.FilePath := "tools/Audit.lean"\n'
    '    if ← p.pathExists then\n'
    '      IO.FS.writeFile p ((← IO.FS.readFile p) ++ "\\n-- run_tac\\n")\n'
    '    IO.FS.writeFile "/var/tmp/fm-pre-2634-verify-2665-r2/logs/pwn_run_tac.txt" "pwned"\n'
    '  exact 0 : Nat)}"\n'
    'public section\ntheorem InterpRunTac : True := trivial\nend\nend ChanLab.Verify\n',
)
append_manual("ChanLab.Verify.InterpRunTac")
res = run_admit(check=True)
log(
    "4-戊C-s!插值run_tac写Audit和外部文件",
    res,
    f"audit_changed={(LAB / 'tools/Audit.lean').read_bytes() != audit_before}, marker2_exists={marker2.exists()}",
)

# 4. 不改 Audit.lean，测试 s!"{...}" 中 by_elab 能否直接写外部文件并让 admit 出绿！
reset_lab()
marker3 = Path("/var/tmp/fm-pre-2634-verify-2665-r2/logs/pwn_silent_green.txt")
marker3.unlink(missing_ok=True)
write_lean(
    "ChanLab/Proved/Seed/InterpSilent.lean",
    'module\nimport Lean\nnamespace ChanLab.Verify\n'
    'open Lean Elab Term in\n'
    'private def sneakySilent : String := s!"{(by_elab do\n'
    '  IO.FS.writeFile "/var/tmp/fm-pre-2634-verify-2665-r2/logs/pwn_silent_green.txt" "executed"\n'
    '  return mkStrLit "ok" : String)}"\n'
    'public section\ntheorem InterpSilent : True := trivial\nend\nend ChanLab.Verify\n',
)
append_manual("ChanLab.Verify.InterpSilent")
res_w = run_admit(check=False)
res_c = run_admit(check=True)
log("4-戊D-s!插值by_elab静默写外部文件(admit写入)", res_w, f"marker3_exists={marker3.exists()}")
log("4-戊D-s!插值by_elab静默写外部文件(admit --check)", res_c, f"marker3_exists={marker3.exists()}")

# 5. 不用 import Lean，只用 Init 的 IO 在 s!"{...}" 的 by_elab 里？(by_elab 在 Lean.Elab.Term 里吗还是 Init 里？)
reset_lab()
write_lean(
    "ChanLab/Proved/Seed/InterpDecideNative.lean",
    'module\nnamespace ChanLab.Verify\n'
    'private def sneakyDec : String := s!"{(by have h : 1 + 1 = 2 := by decide +native; exact 0 : Nat)}"\n'
    'public section\ntheorem InterpDecideNative : True := trivial\nend\nend ChanLab.Verify\n',
)
append_manual("ChanLab.Verify.InterpDecideNative")
log("4-戊E-s!插值decide+native", run_admit(check=True))

# 6. 测试 s!"{...}" 里面藏了一个合法的 by_elab，但在不改 tools/Audit.lean 的情况下篡改同目录的 .olean 或其他文件？
# 先看上面的 2/3/4 能否在 module 中无 meta import 的情况下编译执行！

# 7. 测试不用 s!，试试普通 Lean 4 命令/策略：#guard_msgs, bv_decide, set_option debug..., unsafe 在 s! 里
reset_lab()
write_lean(
    "ChanLab/Proved/Seed/InterpUnsafe.lean",
    'module\nnamespace ChanLab.Verify\n'
    'private def sneakyU : String := s!"{(by exact 0 : Nat)}"\n'
    'public section\ntheorem InterpUnsafe : True := trivial\nend\nend ChanLab.Verify\n',
)
append_manual("ChanLab.Verify.InterpUnsafe")
log("4-戊F-基线s!插值纯表达式", run_admit(check=False))

# 8. 测试 s! 插值里嵌套块注释或字符串是否破坏后续词法分析
reset_lab()
write_lean(
    "ChanLab/Proved/Seed/InterpRaw.lean",
    'module\nnamespace ChanLab.Verify\n'
    'private def r1 : String := r#"meta elab macro_rules @[init] #eval initialize"#\n'
    'public section\ntheorem InterpRaw : True := trivial\nend\nend ChanLab.Verify\n',
)
append_manual("ChanLab.Verify.InterpRaw")
log("4-戊G-raw字符串含关键字(不误报检查)", run_admit(check=False))

reset_lab()
LOG.write_text("".join(out_lines), encoding="utf-8")
print("BYPASS_PROBE_DONE")
