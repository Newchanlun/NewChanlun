import re
import subprocess
import sys

def get_checks(lean_src, extra_imports, ns, prefix):
    names = re.findall(r"^(?:@\[expose\]\s+)?(?:theorem|def|abbrev)\s+(\S+)", lean_src, re.M)
    lines = list(extra_imports)
    for n in names:
        lines.append(f"#check @{ns}.{n}")
    return names, "\n".join(lines) + "\n"

with open("/Volumes/AgentStorage/fm/tmp/fm-pre-w3-l0-fm12/Fm12Stmts.lean", encoding="utf-8") as f:
    s1 = f.read()
with open("/Volumes/AgentStorage/fm/tmp/fm-pre-w3-l0-fm12/Fm12Witnesses.lean", encoding="utf-8") as f:
    s2 = f.read()

# For frozen files, append #check lines to a temp copy and run lean; for actual modules, import them and run #check
names1, checks1_actual = get_checks(s1, ["import Chan.Proofs.OrderIntervals"], "Chan.Proofs.OrderIntervals", "s1")
names2, checks2_actual = get_checks(s2, ["import ChanTest.OrderIntervalsWitnesses"], "ChanTest.OrderIntervalsWitnesses", "s2")

with open("/Volumes/AgentStorage/fm/tmp/fm-pre-w3-l0-fm12/frozen_check1.lean", "w", encoding="utf-8") as f:
    f.write(s1 + "\n" + "\n".join(f"#check @Chan.Proofs.OrderIntervals.{n}" for n in names1) + "\n")
with open("/Volumes/AgentStorage/fm/tmp/fm-pre-w3-l0-fm12/actual_check1.lean", "w", encoding="utf-8") as f:
    f.write(checks1_actual)

with open("/Volumes/AgentStorage/fm/tmp/fm-pre-w3-l0-fm12/frozen_check2.lean", "w", encoding="utf-8") as f:
    f.write(s2 + "\n" + "\n".join(f"#check @ChanTest.OrderIntervalsWitnesses.{n}" for n in names2) + "\n")
with open("/Volumes/AgentStorage/fm/tmp/fm-pre-w3-l0-fm12/actual_check2.lean", "w", encoding="utf-8") as f:
    f.write(checks2_actual)

def run_checks(path):
    cmd = [
        "orb", "run", "-m", "ubuntu", "bash", "-lc",
        f'export PATH="/home/silencehan/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"; '
        f'cd /Volumes/AgentStorage/fm/work/w3-fm12-proof/formal_math && lake env lean {path}'
    ]
    p = subprocess.run(cmd, capture_output=True, text=True, check=True)
    # Extract #check lines (everything starting with "@Chan" or "@ChanTest" or continuation lines)
    out = []
    cur = None
    for line in p.stdout.splitlines():
        if line.startswith("@Chan") or line.startswith("Chan.") or line.startswith("ChanTest."):
            if cur is not None:
                out.append(cur)
            cur = line
        elif line.startswith("  ") and cur is not None:
            cur += "\n" + line
        else:
            if cur is not None:
                out.append(cur)
                cur = None
    if cur is not None:
        out.append(cur)
    return out

f1 = run_checks("/Volumes/AgentStorage/fm/tmp/fm-pre-w3-l0-fm12/frozen_check1.lean")
a1 = run_checks("/Volumes/AgentStorage/fm/tmp/fm-pre-w3-l0-fm12/actual_check1.lean")
assert len(f1) == len(names1) == len(a1), (len(f1), len(names1), len(a1))
for n, x, y in zip(names1, f1, a1):
    assert x == y, f"MISMATCH {n}:\nFROZEN:\n{x}\nACTUAL:\n{y}"
print(f"OrderIntervals: ALL {len(names1)} elaborated types/binders/universes MATCH BIT-FOR-BIT!")

f2 = run_checks("/Volumes/AgentStorage/fm/tmp/fm-pre-w3-l0-fm12/frozen_check2.lean")
a2 = run_checks("/Volumes/AgentStorage/fm/tmp/fm-pre-w3-l0-fm12/actual_check2.lean")
assert len(f2) == len(names2) == len(a2), (len(f2), len(names2), len(a2))
for n, x, y in zip(names2, f2, a2):
    assert x == y, f"MISMATCH {n}:\nFROZEN:\n{x}\nACTUAL:\n{y}"
print(f"OrderIntervalsWitnesses: ALL {len(names2)} elaborated types/binders/universes MATCH BIT-FOR-BIT!")
