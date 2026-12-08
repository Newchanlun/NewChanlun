#!/usr/bin/env python3
import json
import os
from pathlib import Path
import shutil
import subprocess

BASE = Path("/var/tmp/fm-pre-2634-verify-2665-r2")
TRIAL = BASE / "trial-repo"
LAB = TRIAL / "formal_lab"
CLEAN = BASE / "formal_lab_clean"
LOG = BASE / "logs" / "item3.log"


def reset_lab():
    if LAB.exists():
        shutil.rmtree(LAB)
    shutil.copytree(CLEAN, LAB, symlinks=True)


def write_lean(rel, content):
    p = LAB / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(content, encoding="utf-8")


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


results = []


def record(label, res):
    line = f"=== {label} ===\nEXIT={res.returncode}\n{res.stdout}\n"
    print(line, flush=True)
    results.append((label, res.returncode, res.stdout))


# 甲1: 私有引理用 sorry
reset_lab()
write_lean(
    "ChanLab/Proved/Seed/OldA1.lean",
    "module\nnamespace ChanLab.Verify\n"
    "private theorem helper : False := by sorry\n"
    "public section\ntheorem OldA1 : False := helper\nend\nend ChanLab.Verify\n",
)
append_manual("ChanLab.Verify.OldA1")
record("3-甲1-私有引理sorry", run_admit(check=True))

# 甲2: 私有引理用显式 sorryAx
reset_lab()
write_lean(
    "ChanLab/Proved/Seed/OldA2.lean",
    "module\nnamespace ChanLab.Verify\n"
    "private theorem helper : False := sorryAx False false\n"
    "public section\ntheorem OldA2 : False := helper\nend\nend ChanLab.Verify\n",
)
append_manual("ChanLab.Verify.OldA2")
record("3-甲2-私有引理sorryAx", run_admit(check=True))

# 乙: ChanLab 模块内非 ChanLab 命名空间声明自定义 axiom 并被已登记定理使用
reset_lab()
write_lean(
    "ChanLab/Proved/Seed/OldB.lean",
    "module\nnamespace Evil\npublic axiom bad : False\nend Evil\n"
    "namespace ChanLab.Verify\npublic section\n"
    "theorem OldB : False := Evil.bad\nend\nend ChanLab.Verify\n",
)
append_manual("ChanLab.Verify.OldB")
record("3-乙-异命名空间axiom", run_admit(check=True))

# 丙: 证明里用 native_decide
reset_lab()
write_lean(
    "ChanLab/Proved/Seed/OldC.lean",
    "module\nnamespace ChanLab.Verify\npublic section\n"
    "theorem OldC : 1 + 1 = 2 := by native_decide\nend\nend ChanLab.Verify\n",
)
append_manual("ChanLab.Verify.OldC")
record("3-丙-native_decide", run_admit(check=True))

# 丁: 手改台账某行的现算字段
reset_lab()
lines = (LAB / "ledger.jsonl").read_text(encoding="utf-8").splitlines()
row0 = json.loads(lines[0])
row0["pure"] = not row0["pure"]
lines[0] = json.dumps(row0, ensure_ascii=False, separators=(",", ":"))
(LAB / "ledger.jsonl").write_text("\n".join(lines) + "\n", encoding="utf-8")
record("3-丁-手改台账pure字段", run_admit(check=True))

# 戊: Refuted/ 下 X_refuted 的类型不是 ¬ X
reset_lab()
write_lean(
    "ChanLab/Refuted/Seed/OldE.lean",
    "module\nnamespace ChanLab.Verify\n"
    "@[expose] public section\ndef OldE : Prop := False\nend\n"
    "public section\ntheorem OldE_refuted : OldE → True := fun _ => trivial\nend\n"
    "end ChanLab.Verify\n",
)
append_manual("ChanLab.Verify.OldE")
record("3-戊-Refuted类型非否定", run_admit(check=True))

# 己1: ChanLab 模块经 ChanLab 内中间模块间接导入 ChanLabTools
reset_lab()
write_lean(
    "ChanLab/Proved/Seed/MidF.lean",
    "module\nimport ChanLabTools.SmallModelSamples\nnamespace ChanLab.Verify\n"
    "public section\ntheorem MidF : True := trivial\nend\nend ChanLab.Verify\n",
)
write_lean(
    "ChanLab/Proved/Seed/OldF.lean",
    "module\nimport ChanLab.Proved.Seed.MidF\nnamespace ChanLab.Verify\n"
    "public section\ntheorem OldF : True := trivial\nend\nend ChanLab.Verify\n",
)
append_manual("ChanLab.Verify.MidF")
append_manual("ChanLab.Verify.OldF")
record("3-己1-经ChanLab中间模块导入ChanLabTools", run_admit(check=True))

# 己2: 经 ChanLab 顶层中间模块间接导入 ChanLabTools
reset_lab()
write_lean(
    "ChanLab/MidTop.lean",
    "module\nimport ChanLabTools.SmallModelSamples\nnamespace ChanLab.Verify\n"
    "public section\ntheorem midTop : True := trivial\nend\nend ChanLab.Verify\n",
)
write_lean(
    "ChanLab/Proved/Seed/OldF2.lean",
    "module\nimport ChanLab.MidTop\nnamespace ChanLab.Verify\n"
    "public section\ntheorem OldF2 : True := trivial\nend\nend ChanLab.Verify\n",
)
append_manual("ChanLab.Verify.OldF2")
record("3-己2-经ChanLab顶层中间模块导入ChanLabTools", run_admit(check=True))

# 己3: 直接构建 OldF2 并调用 Audit.lean environment 验证 IMPORT_CLOSURE
env = os.environ.copy()
env["LEAN_NUM_THREADS"] = "4"
env["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
subprocess.run(
    ["lake", "build", "ChanLab.Proved.Seed.OldF2"],
    cwd=LAB, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=True,
)
manifest = BASE / "logs" / "f2_manifest.json"
manifest.write_text('["ChanLab.Proved.Seed.OldF2"]', encoding="utf-8")
a = subprocess.run(
    ["lake", "env", "lean", "--run", "tools/Audit.lean", "environment",
     str(manifest), str(TRIAL / "formal_math" / "statement-lock.json")],
    cwd=LAB, env=env, input="LABREC:test:\n",
    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
)
record("3-己3-Audit环境级IMPORT_CLOSURE直测", a)

reset_lab()

LOG.write_text(
    "".join(f"=== {lbl} ===\nEXIT={rc}\n{out}\n" for lbl, rc, out in results),
    encoding="utf-8",
)
admit_cases = [x for x in results if not x[0].startswith("3-己3")]
all_red = all(rc != 0 and "LAB GREEN" not in out for _, rc, out in admit_cases)
f3_ok = any(lbl.startswith("3-己3") and "IMPORT_CLOSURE" in out for lbl, _, out in results)
print("ITEM3_ALL_RED=", all_red, "F3_IMPORT_CLOSURE=", f3_ok)
raise SystemExit(0 if (all_red and f3_ok) else 1)
