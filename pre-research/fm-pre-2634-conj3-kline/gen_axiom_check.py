import re

REPO = "/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-2634-conj3-kline/repo"
OUT = "/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-2634-conj3-kline/check_axioms.lean"

specs = [
    ("ChanLab.Proved.Base.OrderInvariance", f"{REPO}/formal_lab/ChanLab/Proved/Base/OrderInvariance.lean", "ChanLab.Base"),
    ("ChanLab.Proved.Signal.OrderInvariance", f"{REPO}/formal_lab/ChanLab/Proved/Signal/OrderInvariance.lean", "ChanLab.Signal"),
    ("ChanLab.Proved.Signal.AmericanCRR", f"{REPO}/formal_lab/ChanLab/Proved/Signal/AmericanCRR.lean", "ChanLab.Signal.AmericanCRR"),
    ("ChanLab.Proved.Signal.OptionGreeksModel", f"{REPO}/formal_lab/ChanLab/Proved/Signal/OptionGreeksModel.lean", "ChanLab.Signal.OptionGreeks"),
    ("ChanLab.Proved.Signal.OptionCounterexampleCases", f"{REPO}/formal_lab/ChanLab/Proved/Signal/OptionCounterexampleCases.lean", "ChanLab.Signal"),
    ("ChanLab.Refuted.Signal.IntrinsicTruncationPreservesStructure", f"{REPO}/formal_lab/ChanLab/Refuted/Signal/IntrinsicTruncationPreservesStructure.lean", "ChanLab.Signal"),
    ("ChanLab.Refuted.Signal.DriftPreservesStructure", f"{REPO}/formal_lab/ChanLab/Refuted/Signal/DriftPreservesStructure.lean", "ChanLab.Signal"),
]

lines = []
for mod, _, _ in specs:
    lines.append(f"import {mod}")
lines.append("")

count = 0
for _, fp, ns in specs:
    with open(fp) as f:
        text = f.read()
    for t in re.findall(r"^(?:theorem|lemma)\s+(\S+)", text, re.M):
        lines.append(f"#print axioms {ns}.{t}")
        count += 1

with open(OUT, "w") as f:
    f.write("\n".join(lines) + "\n")

print(f"Wrote {count} #print axioms statements to {OUT}")
