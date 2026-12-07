import re

def build_verify_lean():
    with open("/Volumes/AgentStorage/fm/tmp/fm-pre-w3-l0-fm12/Fm12Stmts.lean", encoding="utf-8") as f:
        stmts = f.read()
    with open("/Volumes/AgentStorage/fm/tmp/fm-pre-w3-l0-fm12/Fm12Witnesses.lean", encoding="utf-8") as f:
        wits = f.read()

    names1 = re.findall(r"^theorem\s+(\S+)", stmts, re.M)
    names2 = re.findall(r"^theorem\s+(\S+)", wits, re.M)
    assert len(names1) == 51, len(names1)
    assert len(names2) == 5, len(names2)

    out = [
        "import Chan.Proofs.OrderIntervals",
        "import ChanTest.OrderIntervalsWitnesses",
        "",
        "open Chan.Defs.Order Chan.Defs.Path",
        "",
    ]
    for n in names1:
        out.append(f"#print axioms Chan.Proofs.OrderIntervals.{n}")
    for n in names2:
        out.append(f"#print axioms ChanTest.OrderIntervalsWitnesses.{n}")

    with open("/Volumes/AgentStorage/fm/tmp/fm-pre-w3-l0-fm12/verify_axioms_56.lean", "w", encoding="utf-8") as f:
        f.write("\n".join(out) + "\n")
    print(f"Generated verify_axioms_56.lean for {len(names1)} + {len(names2)} = {len(names1)+len(names2)} theorems")

build_verify_lean()
