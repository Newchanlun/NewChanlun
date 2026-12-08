#!/usr/bin/env python3
"""Inspect sm.py mine --len 3..7 output: summary, always, classes, and rules involving the 8 new Break* properties."""
import json
import sys
from pathlib import Path

MINE_DIR = Path("/var/tmp/fm-pre-2634-verify-2663/mine-out")
NEW_PROPS = {
    "Break3Up+0", "Break3Down+0",
    "Break4Up+0", "Break4Down+0",
    "Break5Up+0", "Break5Down+0",
    "BreakW7Up+0", "BreakW7Down+0",
}


def involves_new(rule):
    lits = list(rule.get("premises", [])) + [rule.get("conclusion", "")]
    return any(l.lstrip("!") in NEW_PROPS for l in lits)


def main():
    summary = json.loads((MINE_DIR / "summary.json").read_text(encoding="utf-8"))
    print("summary.json:", json.dumps(summary, ensure_ascii=False, indent=2))

    always = json.loads((MINE_DIR / "always.json").read_text(encoding="utf-8"))
    print(f"\nalways.json ({len(always)} entries):")
    for a in always:
        if a["literal"].lstrip("!") in NEW_PROPS:
            print("  NEW:", a)

    classes = json.loads((MINE_DIR / "classes.json").read_text(encoding="utf-8"))
    print("\nclasses involving new props:")
    for cls in classes.get("classes", []):
        members = cls.get("members", [])
        if any(m.lstrip("!") in NEW_PROPS for m in members):
            print(" ", cls)

    basis = [json.loads(line) for line in (MINE_DIR / "basis.jsonl").read_text(encoding="utf-8").splitlines() if line.strip()]
    new_basis = [b for b in basis if involves_new(b)]
    print(f"\nbasis.jsonl total={len(basis)}, involving new props={len(new_basis)}:")
    for b in new_basis:
        print(f"  [{b['kind']}] {' ∧ '.join(b['premises'])} -> {b['conclusion']}  support={b['support']} by_len={b['support_by_length']} backed={b['backed']} probe={b.get('probe')}")

    cands = [json.loads(line) for line in (MINE_DIR / "candidates.jsonl").read_text(encoding="utf-8").splitlines() if line.strip()]
    target_rules = [
        (["!ExpansionDown+0"], "!Break4Down+0"),
        (["Break5Down+0"], "!CoresOverlap+0"),
        (["!Up+0"], "!Break4Down+0"),
    ]
    print("\nTarget 3 rules lookup in basis & candidates:")
    for prem, conc in target_rules:
        found_b = [b for b in basis if b["premises"] == prem and b["conclusion"] == conc]
        found_c = [c for c in cands if c["premises"] == prem and c["conclusion"] == conc]
        print(f"  {prem} -> {conc}: in_basis={len(found_b)} in_cands={len(found_c)}")
        for x in found_b or found_c[:1]:
            print(f"    support={x['support']} by_len={x['support_by_length']} span={x['span']} backed={x['backed']} id={x['id']}")


if __name__ == "__main__":
    main()
