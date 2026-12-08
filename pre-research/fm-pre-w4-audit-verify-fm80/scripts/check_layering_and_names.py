#!/usr/bin/env python3
import os, re, sys

REPO = "/var/tmp/fm-pre-w4-audit-verify-fm80/repo"
FM = os.path.join(REPO, "formal_math")

DRAFTS = [
    "Chan/Audit/Math/Fm80FixedExpansion.lean",
    "Chan/Audit/Math/Fm80LevelLiteral.lean",
    "Chan/Audit/Separation/Fm80Base.lean",
    "Chan/Audit/Separation/Fm80Centers.lean",
    "Chan/Audit/Separation/Fm80Decomp.lean",
    "Chan/Audit/Separation/Fm80LevelRules.lean",
    "Chan/Audit/Separation/Fm80UpperScan.lean",
]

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

def allowed_edge(src, dst, local, transitive=False):
    a, b = lane(src), lane(dst)
    if dst not in local:
        external = dst.partition(".")[0]
        if a in {"ChanChallenge", "Chan.Audit.Literal"}:
            return external in {"Mathlib", "Init"}
        return external in EXTERNAL
    if not a or not b:
        return False
    if a == "ChanExplore":
        return True
    if b == "ChanExplore":
        return False
    if a in {"ChanChallenge", "Chan.Audit.Literal"}:
        return b in {"Chan.Defs", "Chan.Hypotheses", "Chan.Audit.Literal"}
    if a == "Chan.Defs":
        return b == "Chan.Defs"
    if a in {"Chan.Proxy", "Chan.Hypotheses"}:
        return b in {a, "Chan.Defs"}
    if a in PROOF_LANES:
        return b in FOUNDATION | PROOF_LANES
    if a in AUDIT_LANES:
        return b in FOUNDATION | PROOF_LANES | AUDIT_LANES
    if a == "Chan.Final":
        return b == "Chan.Thm" or (transitive and b in FOUNDATION | PROOF_LANES)
    if a == "ChanDyn":
        return b in FOUNDATION | PROOF_LANES | AUDIT_LANES | {"Chan", "Chan.Final", "ChanDyn"}
    if a == "ChanTest":
        return b not in {"ChanChallenge", "ChanExplore"}
    return b not in {"ChanChallenge", "ChanDyn", "ChanTest"}

# Collect all local modules and their imports
local_imports = {}
for root, _, files in os.walk(FM):
    if "/.lake" in root or "/verification" in root:
        continue
    for fn in files:
        if not fn.endswith(".lean"):
            continue
        p = os.path.join(root, fn)
        rel = os.path.relpath(p, FM)
        mod = rel[:-5].replace("/", ".")
        imps = []
        with open(p, encoding="utf-8") as f:
            for line in f:
                m = re.match(r"^(?:public\s+)?(?:meta\s+)?import\s+([A-Za-z0-9_.]+)", line.strip())
                if m:
                    imps.append(m.group(1))
        local_imports[mod] = imps

local = set(local_imports.keys())

print("=== IMPORT & TRANSITIVE CLOSURE CHECK ===")
for rel in DRAFTS:
    mod = rel[:-5].replace("/", ".")
    direct = local_imports[mod]
    bad_direct = [d for d in direct if not allowed_edge(mod, d, local, transitive=False)]
    # BFS transitive
    seen = set()
    q = list(direct)
    while q:
        x = q.pop()
        if x in seen:
            continue
        seen.add(x)
        if x in local_imports:
            q.extend(local_imports[x])
    bad_trans = [d for d in seen if not allowed_edge(mod, d, local, transitive=True)]
    whole_mathlib = [d for d in seen if d == "Mathlib"]
    print(f"{mod}: direct={direct}")
    print(f"  bad_direct={bad_direct}, bad_trans={bad_trans}, whole_mathlib={whole_mathlib}")

print("\n=== DECLARATION NAME COLLISION CHECK ===")
# Extract fully-qualified decl names from all baseline files (excluding drafts)
draft_set = set(DRAFTS)
baseline_decls = {}
decl_re = re.compile(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom)\s+([A-Za-z0-9_.']+)")
ns_re = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.]+)")
end_re = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_.]+))?\s*$")

def extract_decls(path):
    ns_stack = []
    out = []
    with open(path, encoding="utf-8") as f:
        for lineno, line in enumerate(f, 1):
            m_ns = ns_re.match(line)
            if m_ns:
                ns_stack.append(m_ns.group(1))
                continue
            m_end = end_re.match(line)
            if m_end and ns_stack:
                if m_end.group(1) is None or m_end.group(1) == ns_stack[-1]:
                    ns_stack.pop()
                continue
            m_d = decl_re.match(line)
            if m_d:
                name = m_d.group(1)
                prefix = ".".join(ns_stack)
                fqn = f"{prefix}.{name}" if prefix else name
                out.append((fqn, lineno))
    return out

for root, _, files in os.walk(FM):
    if "/.lake" in root or "/verification" in root:
        continue
    for fn in files:
        if not fn.endswith(".lean"):
            continue
        p = os.path.join(root, fn)
        rel = os.path.relpath(p, FM)
        if rel in draft_set:
            continue
        for fqn, ln in extract_decls(p):
            baseline_decls.setdefault(fqn, []).append(f"{rel}:{ln}")

draft_decls = {}
for rel in DRAFTS:
    p = os.path.join(FM, rel)
    decls = extract_decls(p)
    print(f"{rel}: {len(decls)} decls")
    for fqn, ln in decls:
        if fqn in baseline_decls:
            print(f"  COLLISION WITH BASELINE: {fqn} ({rel}:{ln}) vs {baseline_decls[fqn]}")
        if fqn in draft_decls:
            print(f"  COLLISION BETWEEN DRAFTS: {fqn} ({rel}:{ln}) vs {draft_decls[fqn]}")
        draft_decls[fqn] = f"{rel}:{ln}"
print("Collision check done.")
