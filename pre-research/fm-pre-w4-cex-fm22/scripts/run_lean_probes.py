#!/usr/bin/env python3
import concurrent.futures
import os
import re
import subprocess
from pathlib import Path

REPO = Path("/var/tmp/fm-pre-w4-cex-fm22/repo")
FM = REPO / "formal_math"
IN = Path("/mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm22/inputs")
LOGS = Path("/mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm22/logs")
WORK = Path("/var/tmp/fm-pre-w4-cex-fm22/probe_work")
WORK.mkdir(parents=True, exist_ok=True)


def run_lean(file_path: Path, timeout: int = 45):
    try:
        p = subprocess.run(
            ["lean", str(file_path)],
            cwd=str(FM),
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return -1, "", "TIMEOUT"


# 1. Axioms on Fm22Witnesses.lean + baseline theorems
witness_src = (IN / "Fm22Witnesses.lean").read_text()
witness_names = re.findall(r"^theorem\s+(\S+)", witness_src, re.M)
assert len(witness_names) == 8, f"Expected 8 witness theorems, got {len(witness_names)}"

axiom_file = WORK / "CheckWitnessAxioms.lean"
axiom_extra = "\n".join(f"#print axioms ChanTest.CarryNineWitnesses.{n}" for n in witness_names)
axiom_file.write_text(witness_src + "\n" + axiom_extra + "\n")
rc, out, err = run_lean(axiom_file, timeout=60)
(LOGS / "check_witness_axioms.log").write_text(f"RC={rc}\nSTDOUT:\n{out}\nSTDERR:\n{err}\n")
print("Witness axioms RC:", rc)
print(out)
if err.strip():
    print("STDERR:", err)

# 2. Check baseline theorems types & axioms
baseline_file = WORK / "CheckBaseline.lean"
baseline_file.write_text("""module

public import Chan.Proofs.InterfaceLaws
public import Chan.Proofs.CanonicalTowerExistence
public import Chan.Proofs.LevelTowerBasics

@[expose] public section

#check @Chan.Proofs.InterfaceLaws.carryNine_contracts
#check @Chan.Proofs.InterfaceLaws.carryNine_seeded
#check @Chan.Proofs.InterfaceLaws.carryNine_orderInvariant
#check @Chan.Proofs.InterfaceLaws.carryNine_mirrorInvariant
#check @Chan.Proofs.InterfaceLaws.carryNine_stable
#check @Chan.Proofs.InterfaceLaws.carryNine_interfaceLaws
#check @Chan.Proofs.InterfaceLaws.carryNine_default_interfaceLaws
#print axioms Chan.Proofs.InterfaceLaws.carryNine_interfaceLaws
#print axioms Chan.Proofs.InterfaceLaws.carryNine_default_interfaceLaws

#check @Chan.Proofs.CanonicalTower.carry_det_param
#check @Chan.Proofs.CanonicalTower.carry_det
#check @Chan.Proofs.CanonicalTower.localCanonical_carry_param_unique
#check @Chan.Proofs.CanonicalTower.localCanonical_carry_default_unique
#check @Chan.Proofs.CanonicalTower.canonicalUniqueSpec_carry_default
#check @Chan.Proofs.CanonicalTower.closed_unique_carry
#print axioms Chan.Proofs.CanonicalTower.carry_det_param
#print axioms Chan.Proofs.CanonicalTower.carry_det

#check @Chan.Proofs.LevelTowerBasics.DepthShiftRank
#check @Chan.Proofs.LevelTowerBasics.DepthShiftAgreement
#check @Chan.Proofs.LevelTowerBasics.local_canonical_restart_cuts_iff
#print axioms Chan.Proofs.LevelTowerBasics.local_canonical_restart_cuts_iff
""")
rc, out, err = run_lean(baseline_file, timeout=60)
(LOGS / "check_baseline.log").write_text(f"RC={rc}\nSTDOUT:\n{out}\nSTDERR:\n{err}\n")
print("Baseline check RC:", rc)
print(out)
if err.strip():
    print("STDERR:", err)

# 3. Trivial tactic probes on each of the 12 theorems in Fm22Stmts.lean
stmts_src = (IN / "Fm22Stmts.lean").read_text()
# Parse theorem blocks: locate each `theorem NAME ... := by\n  sorry`
pattern = re.compile(r"(theorem\s+(\S+)[\s\S]*?:= by\n)(  sorry)", re.M)
matches = list(pattern.finditer(stmts_src))
assert len(matches) == 12, f"Expected 12 theorems, got {len(matches)}"

tactics = ["rfl", "decide", "simp", "omega", "grind", "aesop"]
tasks = []
for idx, m in enumerate(matches):
    name = m.group(2)
    for tac in tactics:
        modified = stmts_src[:m.start(3)] + "  " + tac + stmts_src[m.end(3):]
        tf = WORK / f"Probe_{idx}_{name}_{tac}.lean"
        tf.write_text(modified)
        tasks.append((idx, name, tac, tf))

results = {}


def eval_task(item):
    idx, name, tac, tf = item
    rc, out, err = run_lean(tf, timeout=30)
    combined = out + "\n" + err
    sorry_cnt = combined.count("declaration uses `sorry`")
    if rc == 0 and sorry_cnt == 11:
        status = "CLOSED"
    elif rc == -1:
        status = "TIMEOUT"
    else:
        err_line = ""
        for ln in combined.splitlines():
            if "error:" in ln:
                err_line = ln.split("error:", 1)[1].strip()[:80]
                break
        status = f"FAIL({err_line})" if err_line else f"FAIL(rc={rc})"
    return (name, tac, status)


with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
    for name, tac, status in ex.map(eval_task, tasks):
        results[(name, tac)] = status

probe_lines = ["theorem\t" + "\t".join(tactics)]
for m in matches:
    name = m.group(2)
    row = [name] + [results[(name, tac)] for tac in tactics]
    probe_lines.append("\t".join(row))
    print(f"[{name}] " + " | ".join(f"{t}={results[(name, t)]}" for t in tactics))

(LOGS / "tactic_probes.tsv").write_text("\n".join(probe_lines) + "\n")
print("Saved tactic probes to logs/tactic_probes.tsv")
