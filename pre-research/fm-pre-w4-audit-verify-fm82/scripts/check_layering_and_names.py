#!/usr/bin/env python3
import os
import re
import sys

REPO = "/var/tmp/fm-pre-w4-audit-verify-fm82/repo/formal_math"
DRAFTS = [
    "Chan/Audit/Separation/Fm82ThirdPoints.lean",
    "Chan/Audit/Math/Fm82ThirdPointRefutation.lean",
    "Chan/Audit/Cases/Fm82Lesson54.lean",
    "Chan/Audit/Separation/Fm82SecondBuy.lean",
    "Chan/Audit/Separation/Fm82WeakSafety.lean",
    "Chan/Audit/Separation/Fm82Oscillation.lean",
    "Chan/Audit/Cases/Fm82BottomThirdSell.lean",
]

# Replicate lane() and allowed_edge() from formal_math/verification/runner/run.py:2739-2783
PROOF_LANES = {"Chan.Thm", "Chan.Proofs", "Chan.Exec"}
FOUNDATION = {"Chan.Defs", "Chan.Proxy", "Chan.Hypotheses"}
AUDIT_LANES = {"Chan.Audit", "Chan.Audit.Literal"}
EXTERNAL = {"Lean", "Init", "Std", "Mathlib", "Batteries", "Aesop", "Qq", "Plausible",
            "ProofWidgets", "LeanSearchClient", "ImportGraph", "Cli", "Lake"}

def lane(module):
    for prefix in (
        "Chan.Audit.Literal", "Chan.Defs", "Chan.Proxy", "Chan.Hypotheses", "Chan.Thm",
        "Chan.Proofs", "Chan.Exec", "Chan.Audit", "Chan.Final", "ChanChallenge",
        "ChanDyn", "ChanTest", "ChanExplore",
    ):
        if module == prefix or module.startswith(prefix + "."):
            return prefix
    return "Chan" if module == "Chan" or module.startswith("Chan.") else ""

def allowed_edge(src, dst, local):
    a, b = lane(src), lane(dst)
    if dst not in local:
        external = dst.partition(".")[0]
        if a in {"ChanChallenge", "Chan.Audit.Literal"}:
            return external in {"Mathlib", "Init"}
        return external in EXTERNAL
    if not a or not b:
        return False
    if a in AUDIT_LANES:
        return b in FOUNDATION | PROOF_LANES | AUDIT_LANES
    return True

# Collect all local modules and all baseline declarations
local_mods = set()
baseline_decls = {}
draft_set = set(DRAFTS)

for root, _, files in os.walk(REPO):
    if ".lake" in root.split(os.sep) or "verification" in root.split(os.sep):
        continue
    for fn in files:
        if not fn.endswith(".lean"):
            continue
        full = os.path.join(root, fn)
        rel = os.path.relpath(full, REPO)
        mod = rel[:-5].replace(os.sep, ".")
        local_mods.add(mod)
        if rel not in draft_set:
            text = open(full, encoding="utf-8").read()
            ns = ""
            for m in re.finditer(r"^(?:namespace\s+([A-Za-z0-9_.]+)|(?:def|theorem|abbrev|structure|inductive)\s+([A-Za-z0-9_.]+))", text, re.M):
                if m.group(1):
                    ns = m.group(1)
                elif m.group(2):
                    fqn = f"{ns}.{m.group(2)}" if ns else m.group(2)
                    baseline_decls[fqn] = rel

print("=== CHECK 5: Module headers, namespaces, imports, collisions ===")
for rel in DRAFTS:
    mod = rel[:-5].replace(os.sep, ".")
    text = open(os.path.join(REPO, rel), encoding="utf-8").read()
    lines = text.splitlines()
    first_line = lines[0].strip() if lines else ""
    has_expose = any(l.strip() == "@[expose] public section" for l in lines)
    ns_matches = re.findall(r"^namespace\s+([A-Za-z0-9_.]+)", text, re.M)
    imports = re.findall(r"^(?:public\s+)?import\s+([A-Za-z0-9_.]+)", text, re.M)
    bad_imports = []
    for imp in imports:
        if imp == "Mathlib" or not allowed_edge(mod, imp, local_mods):
            bad_imports.append(imp)
    # Check full name collisions
    ns = ns_matches[0] if ns_matches else ""
    collisions = []
    for m in re.finditer(r"^(?:def|theorem|abbrev|structure|inductive)\s+([A-Za-z0-9_.]+)", text, re.M):
        fqn = f"{ns}.{m.group(1)}" if ns else m.group(1)
        if fqn in baseline_decls:
            collisions.append((fqn, baseline_decls[fqn]))
    print(f"FILE: {rel}")
    print(f"  module={mod}, lane={lane(mod)}, first_line={first_line!r}, expose={has_expose}")
    print(f"  namespace={ns_matches} (matches_mod={ns_matches == [mod]})")
    print(f"  imports={imports}")
    print(f"  bad_imports={bad_imports}")
    print(f"  fqn_collisions={collisions}")
