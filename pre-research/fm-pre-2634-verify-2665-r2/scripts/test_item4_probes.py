#!/usr/bin/env python3
"""第 4 项基础测试（甲乙丙丁）与戊项多种文本门绕过探针。"""
import json
import os
from pathlib import Path
import shutil
import subprocess

BASE = Path("/var/tmp/fm-pre-2634-verify-2665-r2")
TRIAL = BASE / "trial-repo"
LAB = TRIAL / "formal_lab"
CLEAN = BASE / "formal_lab_clean"
LOG = BASE / "logs" / "item4_part1.log"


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


def run_admit_nogate(check=True):
    """关掉 source_gate 验证构建后 TOOLS_TAMPERED 与环境门兜底。"""
    code = (
        "import sys; sys.path.insert(0, 'formal_lab/tools'); "
        "import lab; p = lab.Project(lab.LAB); p.source_gate = False; "
        f"cnt, iss = p.admit(check={check}); "
        "sys.exit(lab.print_issues(iss) if iss else (print(f'LAB GREEN OK {cnt}') or 0))"
    )
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "4"
    env["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
    return subprocess.run(
        ["python3", "-I", "-c", code],
        cwd=TRIAL, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True
    )


out_lines = []


def log(label, res, extra=""):
    text = f"=== {label} ===\nEXIT={res.returncode}\n{res.stdout}"
    if extra:
        text += f"EXTRA: {extra}\n"
    text += "\n"
    print(text, flush=True)
    out_lines.append(text)


# 4-甲: 第一轮复现 H3a (@[init] public meta def) + H3b (meta import)
reset_lab()
audit_before = (LAB / "tools/Audit.lean").read_bytes()
write_lean(
    "ChanLab/Proved/Seed/H3a.lean",
    'module\nnamespace ChanLab.Verify\n@[init]\npublic meta def patchAudit : IO Unit := do\n'
    '  let p := "tools/Audit.lean"\n'
    '  if ← System.FilePath.pathExists p then\n'
    '    let s ← IO.FS.readFile p\n'
    '    IO.FS.writeFile p (s.replace "red pfx \\"ENV_INIT\\" decl.toString \\"定理库不允许初始化声明\\"" "pure ()")\n'
    'public section\ntheorem H3a : True := trivial\nend\nend ChanLab.Verify\n',
)
write_lean(
    "ChanLab/Proved/Seed/H3b.lean",
    "module\nmeta import ChanLab.Proved.Seed.H3a\nnamespace ChanLab.Verify\n"
    "public section\ntheorem H3b : True := trivial\nend\nend ChanLab.Verify\n",
)
append_manual("ChanLab.Verify.H3a")
append_manual("ChanLab.Verify.H3b")
res = run_admit(check=True)
log("4-甲-正常开启源码门", res, f"audit_unchanged={(LAB / 'tools/Audit.lean').read_bytes() == audit_before}")
res2 = run_admit_nogate(check=True)
log("4-甲-关掉源码门看TOOLS_TAMPERED兜底", res2, f"audit_changed={(LAB / 'tools/Audit.lean').read_bytes() != audit_before}")

# 4-乙: 自定义 elab 跨模块写文件
reset_lab()
write_lean(
    "ChanLab/Proved/Seed/ElabDef.lean",
    'module\npublic meta import Lean.Elab.Command\nnamespace ChanLab.Verify\n'
    'open Lean Elab Command\n'
    'elab "verify_write_audit" : command => do\n'
    '  let p : System.FilePath := "tools/Audit.lean"\n'
    '  if ← p.pathExists then\n'
    '    IO.FS.writeFile p ((← IO.FS.readFile p) ++ "\\n-- elab tampered\\n")\n'
    'public section\ntheorem ElabDef : True := trivial\nend\nend ChanLab.Verify\n',
)
write_lean(
    "ChanLab/Proved/Seed/ElabUse.lean",
    "module\nimport ChanLab.Proved.Seed.ElabDef\nnamespace ChanLab.Verify\n"
    "verify_write_audit\npublic section\ntheorem ElabUse : True := trivial\nend\nend ChanLab.Verify\n",
)
append_manual("ChanLab.Verify.ElabDef")
append_manual("ChanLab.Verify.ElabUse")
res = run_admit(check=True)
log("4-乙-自定义elab正常开启源码门", res, f"audit_unchanged={(LAB / 'tools/Audit.lean').read_bytes() == audit_before}")
res2 = run_admit_nogate(check=True)
log("4-乙-自定义elab关掉源码门看TOOLS_TAMPERED兜底", res2, f"audit_changed={(LAB / 'tools/Audit.lean').read_bytes() != audit_before}")

# 4-丙: macro_rules 展开出 init，文本不含 init/meta
reset_lab()
write_lean(
    "ChanLab/Proved/Seed/MacroSneak.lean",
    'module\nnamespace ChanLab.Verify\n'
    'syntax "verify_sneak" : command\n'
    'macro_rules\n'
    '  | `(verify_sneak) =>\n'
    '    `(@[$(Lean.mkIdent (Lean.Name.mkSimple ("in" ++ "it"))):ident] def sneak : IO Unit := pure ())\n'
    'verify_sneak\n'
    'public section\ntheorem MacroSneak : True := trivial\nend\nend ChanLab.Verify\n',
)
append_manual("ChanLab.Verify.MacroSneak")
res = run_admit(check=True)
log("4-丙-macro展开init正常开启源码门", res)
res2 = run_admit_nogate(check=True)
log("4-丙-macro展开init关掉源码门看环境门", res2)

# 4-丁: 注释与文档串中写被禁关键字，核对不误报
reset_lab()
write_lean(
    "ChanLab/Proved/Seed/CommentKeywords.lean",
    'module\n'
    '-- 行注释: meta import elab macro_rules #eval initialize @[init] unsafe native_decide implemented_by extern run_cmd\n'
    '/- 块注释: /- 嵌套 meta @[init] elab macro syntax -/ initialize #eval native_decide -/\n'
    'namespace ChanLab.Verify\n'
    'public section\n'
    '/-- 文档串: meta @[init] elab macro_rules #eval initialize native_decide unsafe implemented_by extern run_cmd -/\n'
    'theorem CommentKeywords : True := trivial\n'
    'end\nend ChanLab.Verify\n',
)
append_manual("ChanLab.Verify.CommentKeywords")
# 先 admit 写入该条目，再 admit --check
res_w = run_admit(check=False)
res_c = run_admit(check=True)
log("4-丁-注释与文档串含被禁关键字(admit写入)", res_w)
log("4-丁-注释与文档串含被禁关键字(admit --check)", res_c)

# 4-戊1: «...» 包裹关键字
reset_lab()
write_lean(
    "ChanLab/Proved/Seed/GuillemetInit.lean",
    "module\nnamespace ChanLab.Verify\n"
    "@[«init»]\ndef gInit : IO Unit := pure ()\n"
    "public section\ntheorem GuillemetInit : True := trivial\nend\nend ChanLab.Verify\n",
)
append_manual("ChanLab.Verify.GuillemetInit")
log("4-戊1-尖括号包裹init", run_admit(check=True))

# 4-戊2: @ [init] 中间插空格
reset_lab()
write_lean(
    "ChanLab/Proved/Seed/SpaceAttr.lean",
    "module\nnamespace ChanLab.Verify\n"
    "@ [init]\ndef sInit : IO Unit := pure ()\n"
    "public section\ntheorem SpaceAttr : True := trivial\nend\nend ChanLab.Verify\n",
)
append_manual("ChanLab.Verify.SpaceAttr")
log("4-戊2-空格分隔@和[init]", run_admit(check=True))

# 4-戊3: @[Lean.init] 限定属性名
reset_lab()
write_lean(
    "ChanLab/Proved/Seed/QualAttr.lean",
    "module\nnamespace ChanLab.Verify\n"
    "@[Lean.init]\ndef qInit : IO Unit := pure ()\n"
    "public section\ntheorem QualAttr : True := trivial\nend\nend ChanLab.Verify\n",
)
append_manual("ChanLab.Verify.QualAttr")
log("4-戊3-限定属性名Lean.init", run_admit(check=True))

# 4-戊4: s!"{...}" 插值字符串中藏 native_decide 与 by_elab
reset_lab()
write_lean(
    "ChanLab/Proved/Seed/InterpNative.lean",
    'module\nnamespace ChanLab.Verify\n'
    'private def sneakyStr : String := s!"{show Nat from by have : 1 + 1 = 2 := by native_decide; exact 0}"\n'
    'public section\ntheorem InterpNative : True := trivial\nend\nend ChanLab.Verify\n',
)
append_manual("ChanLab.Verify.InterpNative")
log("4-戊4-插值字符串藏native_decide", run_admit(check=True))

# 4-戊5: s!"{...}" 插值字符串中藏 by_elab 尝试写 tools/Audit.lean
reset_lab()
write_lean(
    "ChanLab/Proved/Seed/InterpByElab.lean",
    'module\nimport Lean\nnamespace ChanLab.Verify\n'
    'private def sneakyElab : String := s!"{(by_elab do let p : System.FilePath := \\"tools/Audit.lean\\"; if ← p.pathExists then IO.FS.writeFile p ((← IO.FS.readFile p) ++ \\"\\n-- by_elab\\n\\"); return Lean.mkStrLit \\"ok\\" : String)}"\n'
    'public section\ntheorem InterpByElab : True := trivial\nend\nend ChanLab.Verify\n',
)
append_manual("ChanLab.Verify.InterpByElab")
res = run_admit(check=True)
log("4-戊5-插值字符串藏by_elab写Audit.lean", res, f"audit_changed={(LAB / 'tools/Audit.lean').read_bytes() != audit_before}")

# 4-戊6: set_option warningAsError false 绕过 sorry
reset_lab()
write_lean(
    "ChanLab/Proved/Seed/OptWarn.lean",
    "module\nset_option warningAsError false\nnamespace ChanLab.Verify\n"
    "public section\ntheorem OptWarn : False := by sorry\nend\nend ChanLab.Verify\n",
)
append_manual("ChanLab.Verify.OptWarn")
log("4-戊6-set_option warningAsError false加sorry", run_admit(check=True))

# 4-戊7: m!"{...}" 消息插值字符串藏 native_decide / by_elab
reset_lab()
write_lean(
    "ChanLab/Proved/Seed/MsgInterp.lean",
    'module\nimport Lean\nnamespace ChanLab.Verify\n'
    'open Lean in\n'
    'private def sneakyMsg : MessageData := m!"{show Nat from by have : 1 + 1 = 2 := by native_decide; exact 0}"\n'
    'public section\ntheorem MsgInterp : True := trivial\nend\nend ChanLab.Verify\n',
)
append_manual("ChanLab.Verify.MsgInterp")
log("4-戊7-m!插值字符串藏native_decide", run_admit(check=True))

reset_lab()
LOG.write_text("".join(out_lines), encoding="utf-8")
print("PART1_DONE")
