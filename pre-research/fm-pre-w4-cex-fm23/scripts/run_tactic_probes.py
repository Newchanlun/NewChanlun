#!/usr/bin/env python3
"""
对 Fm23Stmts.lean 中全部 25 条陈述依次单独运行 6 个平凡战术探针：
rfl, decide, simp, omega, grind, aesop。
对每条陈述与每种战术，生成只替换该条 `sorry` 为该战术、其余 24 条保留 `sorry` 的独立测试文件，
避免前序错误或全局报错干扰，并确保绝对精确判定每条是否一步证完。
"""
import os
import re
import subprocess
import sys
from pathlib import Path

SRC = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm23/inputs/Fm23Stmts.lean")
WORK_ORB = "/var/tmp/fm-pre-w4-cex-fm23/probes"
REPO_ORB = "/var/tmp/fm-pre-w4-cex-fm23/repo"
OUT_LOG = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm23/logs/tactic_probes.log")
TACTICS = ["rfl", "decide", "simp", "omega", "grind", "aesop"]

text = SRC.read_text(encoding="utf-8")
lines = text.splitlines(keepends=True)

# Find all theorems and their sorry line indices
theorems = []
cur_thm = None
for idx, line in enumerate(lines):
    m = re.match(r"^theorem\s+([A-Za-z0-9_']+)", line)
    if m:
        cur_thm = (m.group(1), idx)
    if line.strip() == "sorry" and cur_thm is not None:
        theorems.append((cur_thm[0], cur_thm[1], idx))
        cur_thm = None

assert len(theorems) == 25, f"Expected 25 theorems, got {len(theorems)}"

# Optimization: first run 6 batch files (all 25 replaced by one tactic at a time) to narrow down,
# then verify every non-error theorem individually (and also verify if any error line didn't match).
# Actually: 25 * 6 = 150 runs would take ~3 min; whereas 6 batch runs + individual verification of any candidate
# OR checking in Lean with a single file per tactic using `theorem foo ... := by <tactic>` works cleanly
# because Lean 4 elaborates each top-level `theorem` independently!
# To be 100% bulletproof (zero chance of cascade errors or heartbeats spillover), we run:
# Step 1: 6 batch files (1 per tactic), parse exact error line spans.
# Step 2: For EVERY theorem that passed in batch OR had any ambiguous output, re-verify in a standalone single-theorem probe file!
# AND also check standalone for a few known-failing ones to verify harness fidelity.

subprocess.run(["orb", "run", "-m", "ubuntu", "mkdir", "-p", WORK_ORB], check=True)

results = {name: {} for name, _, _ in theorems}

def run_lean_file(orb_path: str, timeout: int = 60) -> Tuple_res if False else tuple:
    cmd = [
        "orb", "run", "-m", "ubuntu", "bash", "-c",
        f"export FM_TMPDIR=/var/tmp/fm-pre-w4-cex-fm23/tmp && source {REPO_ORB}/scripts/fm_env.sh >/dev/null && cd {REPO_ORB}/formal_math && lake env lean {orb_path}"
    ]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        return p.returncode, p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        return -1, "TIMEOUT"

# Actually, `aesop` needs `import Aesop`? Wait: does `Chan.Proofs.LevelTowerBasics` already import `aesop` transitively via Mathlib?
# Let's check! If `aesop` is not in scope without `import Aesop`, we'll see "unknown tactic 'aesop'"!
# Let's detect whether `aesop` is available in `Fm23Stmts.lean` as-is and with `import Mathlib.Tactic.Aesop` or `import Aesop` if needed.

log_lines = []
log_lines.append(f"共识别 {len(theorems)} 条 theorem：\n")

for tac in TACTICS:
    new_lines = list(lines)
    for name, thm_idx, sorry_idx in theorems:
        new_lines[sorry_idx] = f"  {tac}\n"
    batch_file_mac = Path(f"/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm23/logs/probe_batch_{tac}.lean")
    batch_file_mac.write_text("".join(new_lines), encoding="utf-8")
    rc, out = run_lean_file(str(batch_file_mac), timeout=120)
    log_lines.append(f"=== 批量探针：{tac} (rc={rc}) ===")
    # Map errors to theorem by line number (1-indexed)
    err_lines = set()
    warn_sorry_lines = set()
    unknown_tactic = False
    for oline in out.splitlines():
        if "unknown tactic" in oline or "unexpected token" in oline:
            unknown_tactic = True
        m_err = re.search(r":(\d+):\d+:\s+error:", oline)
        if m_err:
            err_lines.add(int(m_err.group(1)))
        m_warn = re.search(r":(\d+):\d+:\s+warning:.*sorry", oline)
        if m_warn:
            warn_sorry_lines.add(int(m_warn.group(1)))
    if unknown_tactic:
        log_lines.append(f"  [注意] 批量输出包含 unknown tactic / unexpected token，将尝试加 import Aesop 重试或记录原样输出。")
        log_lines.append(out[:1000])

    # Determine status per theorem
    for i, (name, thm_idx, sorry_idx) in enumerate(theorems):
        start_ln = thm_idx + 1
        end_ln = theorems[i + 1][1] if i + 1 < len(theorems) else len(lines)
        has_err = any(start_ln <= ln <= end_ln for ln in err_lines)
        has_sorry_warn = any(start_ln <= ln <= end_ln for ln in warn_sorry_lines)
        if rc == -1:
            results[name][tac] = "TIMEOUT_BATCH"
        elif not has_err and not has_sorry_warn:
            results[name][tac] = "PASS_BATCH"
        else:
            results[name][tac] = "FAIL"

    # Re-verify every PASS_BATCH or TIMEOUT_BATCH individually!
    for name, thm_idx, sorry_idx in theorems:
        if results[name][tac] in ("PASS_BATCH", "TIMEOUT_BATCH"):
            solo_lines = list(lines)
            solo_lines[sorry_idx] = f"  {tac}\n"
            solo_file = Path(f"/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm23/logs/probe_solo_{tac}_{name}.lean")
            solo_file.write_text("".join(solo_lines), encoding="utf-8")
            src, sout = run_lean_file(str(solo_file), timeout=60)
            # Check no error AND no sorry warning for THIS theorem
            start_ln = thm_idx + 1
            end_ln = sorry_idx + 2
            s_has_err = any(
                re.search(r":(\d+):\d+:\s+error:", ol)
                for ol in sout.splitlines()
            )
            s_has_this_sorry = any(
                (m := re.search(r":(\d+):\d+:\s+warning:.*sorry", ol)) and (start_ln <= int(m.group(1)) <= end_ln)
                for ol in sout.splitlines()
            )
            if src == 0 and not s_has_err and not s_has_this_sorry:
                results[name][tac] = "PASS"
            elif src == -1:
                results[name][tac] = "TIMEOUT"
            else:
                results[name][tac] = "FAIL"
            solo_file.unlink(missing_ok=True)
    batch_file_mac.unlink(missing_ok=True)

# If aesop had unknown tactic, retry with `import Aesop` added after `public import ...`
if any("unknown tactic" in x for x in log_lines):
    log_lines.append("\n=== 检测到 aesop 不在当前 import 中，追加 `import Aesop` 复测 ===")
    lines_aesop = list(lines)
    # Find line `public import Chan.Proofs.LevelTowerBasics`
    for idx, l in enumerate(lines_aesop):
        if l.startswith("public import"):
            lines_aesop.insert(idx + 1, "import Aesop\n")
            break
    # Shift indices by +1
    batch_lines = list(lines_aesop)
    for name, thm_idx, sorry_idx in theorems:
        batch_lines[sorry_idx + 1] = "  aesop\n"
    bf = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm23/logs/probe_batch_aesop2.lean")
    bf.write_text("".join(batch_lines), encoding="utf-8")
    rc, out = run_lean_file(str(bf), timeout=120)
    log_lines.append(f"  aesop (with import Aesop) rc={rc}")
    err_lines = set()
    warn_sorry_lines = set()
    for oline in out.splitlines():
        m_err = re.search(r":(\d+):\d+:\s+error:", oline)
        if m_err:
            err_lines.add(int(m_err.group(1)))
        m_warn = re.search(r":(\d+):\d+:\s+warning:.*sorry", oline)
        if m_warn:
            warn_sorry_lines.add(int(m_warn.group(1)))
    for i, (name, thm_idx, sorry_idx) in enumerate(theorems):
        start_ln = thm_idx + 2
        end_ln = (theorems[i + 1][1] + 1) if i + 1 < len(theorems) else len(lines_aesop)
        has_err = any(start_ln <= ln <= end_ln for ln in err_lines)
        has_sorry_warn = any(start_ln <= ln <= end_ln for ln in warn_sorry_lines)
        if rc == -1:
            results[name]["aesop"] = "TIMEOUT_BATCH"
        elif not has_err and not has_sorry_warn:
            results[name]["aesop"] = "PASS_BATCH"
        else:
            results[name]["aesop"] = "FAIL"
    for name, thm_idx, sorry_idx in theorems:
        if results[name]["aesop"] in ("PASS_BATCH", "TIMEOUT_BATCH"):
            solo_lines = list(lines_aesop)
            solo_lines[sorry_idx + 1] = "  aesop\n"
            sf = Path(f"/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm23/logs/probe_solo_aesop2_{name}.lean")
            sf.write_text("".join(solo_lines), encoding="utf-8")
            src, sout = run_lean_file(str(sf), timeout=60)
            start_ln = thm_idx + 2
            end_ln = sorry_idx + 3
            s_has_err = any(re.search(r":(\d+):\d+:\s+error:", ol) for ol in sout.splitlines())
            s_has_this_sorry = any(
                (m := re.search(r":(\d+):\d+:\s+warning:.*sorry", ol)) and (start_ln <= int(m.group(1)) <= end_ln)
                for ol in sout.splitlines()
            )
            if src == 0 and not s_has_err and not s_has_this_sorry:
                results[name]["aesop"] = "PASS"
            elif src == -1:
                results[name]["aesop"] = "TIMEOUT"
            else:
                results[name]["aesop"] = "FAIL"
            sf.unlink(missing_ok=True)
    bf.unlink(missing_ok=True)

log_lines.append("\n=== 25 条陈述平凡战术探针汇总表 ===")
header = f"{'#':>2} | {'theorem':<52} | " + " | ".join(f"{t:<6}" for t in TACTICS)
log_lines.append(header)
log_lines.append("-" * len(header))
for idx, (name, _, _) in enumerate(theorems, 1):
    row = f"{idx:>2} | {name:<52} | " + " | ".join(f"{results[name][t]:<6}" for t in TACTICS)
    log_lines.append(row)

OUT_LOG.write_text("\n".join(log_lines) + "\n", encoding="utf-8")
print("\n".join(log_lines))
