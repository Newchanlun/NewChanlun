from pathlib import Path
import re
import sys
d = Path(sys.argv[1])
stmts = (d / "Fm40cStmts.lean").read_text()
checks = (d / "Fm40cWitnesses.lean").read_text()
names = re.findall(r"^theorem (\w+)", stmts, re.M)
wnames = re.findall(r"^(?:private )?theorem (\w+)", checks, re.M)
assert len(names) == 18 and len(wnames) == 37
tactics = "rfl decide simp omega grind aesop linarith".split()
if len(sys.argv) == 2:
    p = checks.rindex("end ChanTest.ForceSpecWitnesses")
    after = "\n".join(f"#print axioms {name}" for name in wnames)
    (d / "CheckWitnesses.lean").write_text(checks[:p] + after + "\n" + checks[p:])
    for t in tactics:
        p = stmts.replace("import Mathlib.Tactic.Linarith",
                          "import Mathlib.Tactic.Linarith\nimport Aesop\nset_option maxHeartbeats 100000")
        (d / f"Probe_{t}.lean").write_text(p.replace(":= by sorry", ":= by\n  " + t))
else:
    out = Path(sys.argv[2])
    results = {}
    for t in tactics:
        p = d / f"Probe_{t}.lean"
        src = p.read_text().splitlines()
        starts = [i for i,l in enumerate(src,1) if l.startswith("theorem ")]
        errors = [
            (int(n), kind) for n,kind in re.findall(
                rf"(?m)^.*{p.name}:(\d+):\d+: (error|warning):", (out / f"probe-{t}.log").read_text())
        ]
        assert all(n >= starts[0] for n,_ in errors), (t, errors)
        ends = starts[1:] + [len(src)+1]
        results[t] = [not any(lo<=n<hi and kind=="error" for n,kind in errors) for lo,hi in zip(starts,ends)]
    print("定理 " + " ".join(tactics))
    for i,n in enumerate(names):
        print(n, " ".join("成" if results[t][i] else "未" for t in tactics))
