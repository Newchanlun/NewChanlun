#!/usr/bin/env python3
import pathlib, re

REPO = pathlib.Path("/var/tmp/fm-pre-w4-audit-verify-fm83/repo/formal_math")
DRAFT_FILES = [
    "Chan/Audit/Math/Fm83NestLiteral.lean",
    "Chan/Audit/Math/Fm83Return.lean",
    "Chan/Audit/Separation/Fm83Consol.lean",
    "Chan/Audit/Separation/Fm83Nest.lean",
    "Chan/Audit/Separation/Fm83TrendKind.lean",
    "Chan/Audit/Separation/Fm83Turn.lean",
    "Chan/Audit/Separation/Fm83Windows.lean",
]

# Exact definitions from formal_math/verification/runner/run.py:2733-2782
PROOF_LANES = {"Chan.Thm", "Chan.Proofs", "Chan.Exec"}
FOUNDATION = {"Chan.Defs", "Chan.Proxy", "Chan.Hypotheses"}
AUDIT_LANES = {"Chan.Audit", "Chan.Audit.Literal"}
EXTERNAL = {"Lean", "Init", "Std", "Mathlib", "Batteries", "Aesop", "Qq", "Plausible",
            "ProofWidgets", "LeanSearchClient", "ImportGraph", "Cli", "Lake"}
LIBRARY_ROOTS = {"Init", "Std", "Mathlib", "Batteries"}  # Headers.lean:26
TRUSTED_ROOTS = {"Chan", "ChanChallenge", "ChanDyn", "ChanTest"}  # Headers.lean:23
AUDIT_PREFIXES = ("Chan/Audit/Math/", "Chan/Audit/Separation/", "Chan/Audit/Cases/", "ChanTest/")  # precheck.py:36-37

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
        return b == "Chan.Thm" or transitive and b in FOUNDATION | PROOF_LANES
    if a == "ChanDyn":
        return b in FOUNDATION | PROOF_LANES | AUDIT_LANES | {"Chan", "Chan.Final", "ChanDyn"}
    if a == "ChanTest":
        return b not in {"ChanChallenge", "ChanExplore"}
    return b not in {"ChanChallenge", "ChanDyn", "ChanTest"}

# Parse all local modules and their imports
local_mods = {}
graph = {}
for p in sorted(REPO.rglob("*.lean")):
    if ".lake" in p.parts or "verification" in p.parts:
        continue
    rel = str(p.relative_to(REPO))
    mod = rel[:-5].replace("/", ".")
    local_mods[mod] = rel
    imps = []
    for lineno, line in enumerate(p.read_text(encoding="utf-8").splitlines(), 1):
        m = re.match(r"^(?:public\s+)?import\s+([A-Za-z0-9_.]+)", line.strip())
        if m:
            imps.append((m.group(1), lineno))
    graph[mod] = imps

def reachable(start):
    seen = set()
    stack = [start]
    while stack:
        cur = stack.pop()
        for dst, _ in graph.get(cur, []):
            if dst not in seen:
                seen.add(dst)
                if dst in local_mods:
                    stack.append(dst)
    return seen

for rel in DRAFT_FILES:
    mod = rel[:-5].replace("/", ".")
    role_ok = rel.startswith(AUDIT_PREFIXES)
    issues = []
    # Direct edges
    for dst, ln in graph[mod]:
        root = dst.partition(".")[0]
        if dst == "Mathlib":
            issues.append(f"L{ln} WHOLE_MATHLIB: {dst}")
        if dst not in local_mods and root not in LIBRARY_ROOTS:
            issues.append(f"L{ln} HEADER_IMPORT_DISALLOWED: {dst}")
        if not allowed_edge(mod, dst, local_mods, transitive=False):
            issues.append(f"L{ln} IMPORT_EDGE: {mod} -> {dst}")
    # Transitive closure
    reach = reachable(mod)
    for dst in sorted(reach):
        if dst == "Mathlib":
            issues.append(f"TRANSITIVE WHOLE_MATHLIB: {dst}")
        if not allowed_edge(mod, dst, local_mods, transitive=True):
            issues.append(f"IMPORT_CLOSURE: {mod} -*-> {dst} (lane {lane(dst)})")
    print(f"[{rel}] lane={lane(mod)} role_audit_ok={role_ok} direct={len(graph[mod])} transitive={len(reach)} issues={issues if issues else 'NONE'}")
