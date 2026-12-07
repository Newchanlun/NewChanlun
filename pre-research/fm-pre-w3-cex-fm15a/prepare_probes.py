from pathlib import Path
import re, json
task = Path(__file__).resolve().parent
source = (task / "Fm15AStmts.lean").read_text()
helper, rest = source.split("/-! ## 单行 -/", 1)
parts = list(re.finditer(r"^theorem\s+(\w+)(.*?):= by\s+sorry", rest, re.M | re.S))
assert len(parts) == 18
ts = ["rfl", "decide", "simp", "omega", "grind", "aesop"]
lines = (helper + "\nset_option Elab.async false\n").splitlines()
index = []
for p in parts:
    signature = p[2].rstrip()
    for t in ts:
        lines.append("")
        start = len(lines) + 1
        lines.extend(("example" + signature + " := by\n  " + t).splitlines())
        index.append([p[1], t, start, len(lines)])
lines.append("\nend Chan.Proofs.CutChainBasics")
(task / "Probes.lean").write_text("\n".join(lines) + "\n")
(task / "probe-index.json").write_text(json.dumps(index, indent=1))
