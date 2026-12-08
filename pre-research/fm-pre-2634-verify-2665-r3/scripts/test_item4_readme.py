#!/usr/bin/env python3
"""PR #2665 第三轮阻断项 4 辅助实测与观察探针：
1. 核对 README 第 50 行关于 `import Lean` 后在项里写 `by_elab` 能在编译期做任意文件读写的说法；
2. 同时核对裸写 `by_elab` 在 `admit --check` 下的实际行为；
3. 核对 `by admit`、`#check`、`#print`、`#reduce`、`decide (config := { native := true })` 等工位常见失误写法在 `admit --check` 下的实际表现。
"""
import os
from pathlib import Path
import shutil
import subprocess

BASE = Path("/var/tmp/fm-pre-2634-verify-2665-r3")
TRIAL = BASE / "trial-repo"
LAB = TRIAL / "formal_lab"
CLEAN = BASE / "formal_lab_clean"
LOG_PATH = Path("/mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-2634-verify-2665-r3/logs/item4_readme_and_obs.log")


def reset_lab():
    if LAB.exists():
        shutil.rmtree(LAB)
    shutil.copytree(CLEAN, LAB, symlinks=True)


def run_cmd(cmd, cwd):
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "4"
    env["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
    return subprocess.run(
        cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True
    )


def main():
    logs = []

    # 1. 验证 README 说法：import Lean 后在项里写 by_elab，在 lake env lean 编译期确实可执行任意文件写入
    reset_lab()
    marker = BASE / "by_elab_probe_marker.txt"
    if marker.exists():
        marker.unlink()
    probe_file = BASE / "by_elab_probe.lean"
    probe_file.write_text(
        f'''import Lean
open Lean Elab Term in
def probeVal : Nat := by_elab do
  IO.FS.writeFile "{marker}" "written_at_compile_time\\n"
  return mkNatLit 0
''',
        encoding="utf-8",
    )
    res_lean = run_cmd(["lake", "env", "lean", str(probe_file)], cwd=LAB)
    marker_exists = marker.exists()
    marker_text = marker.read_text(encoding="utf-8").strip() if marker_exists else ""
    logs.append(
        "=== probe_by_elab_lake_env_lean ===\n"
        f"EXIT={res_lean.returncode}\n"
        f"MARKER_EXISTS={marker_exists}\n"
        f"MARKER_TEXT={marker_text!r}\n"
        f"{res_lean.stdout}\n"
    )

    # 2. 核对裸写 by_elab 在 admit --check 下会被文本门拦截（而字符串插值内则如 r2 绕过）
    reset_lab()
    p = LAB / "ChanLab/Proved/Seed/BareByElab.lean"
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(
        '''module
import Lean
namespace ChanLab.VerifyR3
open Lean Elab Term in
private def bareByElab : Nat := by_elab do
  return mkNatLit 0
public section
theorem BareByElabThm : True := trivial
end
end ChanLab.VerifyR3
''',
        encoding="utf-8",
    )
    res_bare = run_cmd(["python3", "-I", "formal_lab/tools/lab.py", "admit", "--check"], cwd=TRIAL)
    logs.append(
        "=== probe_bare_by_elab_admit_check ===\n"
        f"EXIT={res_bare.returncode}\n"
        f"{res_bare.stdout}\n"
    )

    # 3. 观察探针：其他可能无意写出的失误写法
    obs_cases = [
        (
            "obs_by_admit",
            '''module
namespace ChanLab.VerifyR3
public section
theorem BadAdmit : False := by admit
end
end ChanLab.VerifyR3
''',
        ),
        (
            "obs_hash_check",
            '''module
namespace ChanLab.VerifyR3
#check (1 : Nat)
end ChanLab.VerifyR3
''',
        ),
        (
            "obs_hash_print",
            '''module
namespace ChanLab.VerifyR3
#print Nat
end ChanLab.VerifyR3
''',
        ),
        (
            "obs_hash_reduce",
            '''module
namespace ChanLab.VerifyR3
#reduce (1 + 1 : Nat)
end ChanLab.VerifyR3
''',
        ),
        (
            "obs_decide_config_native",
            '''module
namespace ChanLab.VerifyR3
public section
theorem BadDecideCfg : (1 : Nat) ≠ 0 := by decide (config := { native := true })
end
end ChanLab.VerifyR3
''',
        ),
        (
            "obs_bv_decide",
            '''module
namespace ChanLab.VerifyR3
public section
theorem BadBvDecide (x : BitVec 8) : x = x := by bv_decide
end
end ChanLab.VerifyR3
''',
        ),
    ]
    for name, content in obs_cases:
        reset_lab()
        f = LAB / "ChanLab/Proved/Seed/ObsProbe.lean"
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_text(content, encoding="utf-8")
        res = run_cmd(["python3", "-I", "formal_lab/tools/lab.py", "admit", "--check"], cwd=TRIAL)
        logs.append(
            f"=== {name} ===\n"
            f"EXIT={res.returncode}\n"
            f"{res.stdout}\n"
        )

    out = "".join(logs)
    LOG_PATH.write_text(out, encoding="utf-8")
    print(out, flush=True)


if __name__ == "__main__":
    main()
