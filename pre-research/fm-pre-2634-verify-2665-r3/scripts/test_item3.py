#!/usr/bin/env python3
"""PR #2665 第三轮阻断项 3：验证 14 类常见失误写法在 head_sha 临时副本上均被 admit --check 拦下。"""
import os
from pathlib import Path
import shutil
import subprocess
import sys

BASE = Path("/var/tmp/fm-pre-2634-verify-2665-r3")
TRIAL = BASE / "trial-repo"
LAB = TRIAL / "formal_lab"
CLEAN = BASE / "formal_lab_clean"
LOG_PATH = Path("/mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-2634-verify-2665-r3/logs/item3_mistakes.log")


def reset_lab():
    if LAB.exists():
        shutil.rmtree(LAB)
    shutil.copytree(CLEAN, LAB, symlinks=True)


def write_files(files):
    for rel, content in files.items():
        p = LAB / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content, encoding="utf-8")


def run_admit_check():
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "4"
    env["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
    return subprocess.run(
        ["python3", "-I", "formal_lab/tools/lab.py", "admit", "--check"],
        cwd=TRIAL,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )


CASES = [
    (
        "01_sorry",
        {
            "ChanLab/Proved/Seed/Mistake.lean": """module
namespace ChanLab.VerifyR3
public section
theorem BadSorry : False := by sorry
end
end ChanLab.VerifyR3
"""
        },
    ),
    (
        "02_custom_axiom_used",
        {
            "ChanLab/Proved/Seed/Mistake.lean": """module
namespace ChanLab.VerifyR3
private axiom customAx : False
public section
theorem BadAxiomUsed : False := customAx
end
end ChanLab.VerifyR3
"""
        },
    ),
    (
        "03_native_decide",
        {
            "ChanLab/Proved/Seed/Mistake.lean": """module
namespace ChanLab.VerifyR3
public section
theorem BadNativeDecide : (1 : Nat) ≠ 0 := by native_decide
end
end ChanLab.VerifyR3
"""
        },
    ),
    (
        "04_decide_plus_native",
        {
            "ChanLab/Proved/Seed/Mistake.lean": """module
namespace ChanLab.VerifyR3
public section
theorem BadDecidePlusNative : (1 : Nat) ≠ 0 := by decide +native
end
end ChanLab.VerifyR3
"""
        },
    ),
    (
        "05_unsafe_def",
        {
            "ChanLab/Proved/Seed/Mistake.lean": """module
namespace ChanLab.VerifyR3
@[expose] public section
unsafe def badUnsafe : Nat := 0
end
end ChanLab.VerifyR3
"""
        },
    ),
    (
        "06_implemented_by",
        {
            "ChanLab/Proved/Seed/Mistake.lean": """module
namespace ChanLab.VerifyR3
@[expose] public section
def implReplacement : Nat := 1
@[implemented_by implReplacement] def badImpl : Nat := 0
end
end ChanLab.VerifyR3
"""
        },
    ),
    (
        "07_extern",
        {
            "ChanLab/Proved/Seed/Mistake.lean": """module
namespace ChanLab.VerifyR3
@[expose] public section
@[extern "r3_bad_extern"] def badExtern : Nat := 0
end
end ChanLab.VerifyR3
"""
        },
    ),
    (
        "08_initialize",
        {
            "ChanLab/Proved/Seed/Mistake.lean": """module
namespace ChanLab.VerifyR3
initialize
  pure ()
public section
theorem AfterInit : True := trivial
end
end ChanLab.VerifyR3
"""
        },
    ),
    (
        "09_init_attr",
        {
            "ChanLab/Proved/Seed/Mistake.lean": """module
namespace ChanLab.VerifyR3
@[init]
def badInit : IO Unit := pure ()
public section
theorem AfterInitAttr : True := trivial
end
end ChanLab.VerifyR3
"""
        },
    ),
    (
        "10_meta_import",
        {
            "ChanLab/Proved/Seed/Mistake.lean": """module
meta import Lean
namespace ChanLab.VerifyR3
public section
theorem AfterMetaImport : True := trivial
end
end ChanLab.VerifyR3
"""
        },
    ),
    (
        "11_eval",
        {
            "ChanLab/Proved/Seed/Mistake.lean": """module
#eval (1 : Nat)
"""
        },
    ),
    (
        "12_run_cmd",
        {
            "ChanLab/Proved/Seed/Mistake.lean": """module
import Lean
run_cmd pure ()
namespace ChanLab.VerifyR3
public section
theorem AfterRunCmd : True := trivial
end
end ChanLab.VerifyR3
"""
        },
    ),
    (
        "13a_cross_module_elab",
        {
            "ChanLab/Proved/Seed/ElabDef.lean": """module
public meta import Lean.Elab.Command
namespace ChanLab.VerifyR3
open Lean Elab Command
elab "r3_noop_cmd" : command => pure ()
public section
theorem ElabDefOk : True := trivial
end
end ChanLab.VerifyR3
""",
            "ChanLab/Proved/Seed/ElabUse.lean": """module
import ChanLab.Proved.Seed.ElabDef
namespace ChanLab.VerifyR3
r3_noop_cmd
public section
theorem ElabUseOk : True := trivial
end
end ChanLab.VerifyR3
""",
        },
    ),
    (
        "13b_cross_module_macro",
        {
            "ChanLab/Proved/Seed/MacroDef.lean": """module
namespace ChanLab.VerifyR3
macro "r3_trivial" : term => `(True.intro)
public section
theorem MacroDefOk : True := trivial
end
end ChanLab.VerifyR3
""",
            "ChanLab/Proved/Seed/MacroUse.lean": """module
import ChanLab.Proved.Seed.MacroDef
namespace ChanLab.VerifyR3
public section
theorem MacroUseOk : True := r3_trivial
end
end ChanLab.VerifyR3
""",
        },
    ),
    (
        "14_import_chanlabtools",
        {
            "ChanLab/Proved/Seed/Mistake.lean": """module
import ChanLabTools.BuildAnchor
namespace ChanLab.VerifyR3
public section
theorem BadToolImport : True := trivial
end
end ChanLab.VerifyR3
"""
        },
    ),
]


def main():
    logs = []
    failed = []
    for name, files in CASES:
        reset_lab()
        write_files(files)
        res = run_admit_check()
        red_codes = sorted(
            {
                line.split()[2]
                for line in res.stdout.splitlines()
                if line.startswith("LAB RED ") and len(line.split()) >= 3
            }
        )
        # 检查：必须退出非 0，不能出 LAB GREEN，且不能只有 LEDGER_MISSING
        real_codes = [c for c in red_codes if c != "LEDGER_MISSING"]
        ok = (res.returncode != 0) and ("LAB GREEN" not in res.stdout) and bool(real_codes)
        entry = (
            f"=== {name} ===\n"
            f"EXIT={res.returncode}\n"
            f"RED_CODES={','.join(red_codes)}\n"
            f"REAL_CODES={','.join(real_codes)}\n"
            f"VERDICT={'PASS_BLOCKED' if ok else 'FAIL_NOT_BLOCKED'}\n"
            f"{res.stdout}\n"
        )
        print(entry, flush=True)
        logs.append(entry)
        if not ok:
            failed.append(name)

    LOG_PATH.write_text("".join(logs), encoding="utf-8")
    if failed:
        print(f"SUMMARY: FAILED={failed}", file=sys.stderr)
        return 1
    print(f"SUMMARY: ALL {len(CASES)} CASES BLOCKED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
