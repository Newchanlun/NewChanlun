import os, re, sys
from collections import deque

REPO = "/var/tmp/fm-pre-w4-audit-verify-fm84/repo/formal_math"

PROOF_LANES = {"Chan.Thm", "Chan.Proofs", "Chan.Exec"}
FOUNDATION = {"Chan.Defs", "Chan.Proxy", "Chan.Hypotheses"}
AUDIT_LANES = {"Chan.Audit", "Chan.Audit.Literal"}
EXTERNAL = {"Lean", "Init", "Std", "Mathlib", "Batteries", "Aesop", "Qq", "Plausible",
            "ProofWidgets", "LeanSearchClient", "ImportGraph", "Cli", "Lake"}
LIBRARY_ROOTS = {"Init", "Std", "Mathlib", "Batteries"}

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

# Map all local modules
local = {}
for root, dirs, files in os.walk(REPO):
    if "/.lake" in root or "/verification" in root:
        continue
    for fn in files:
        if fn.endswith(".lean"):
            full = os.path.join(root, fn)
            rel = os.path.relpath(full, REPO)
            mod = rel[:-5].replace("/", ".")
            local[mod] = full

imp_re = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z][A-Za-z0-9_.]*)")
def get_imports(mod):
    if mod not in local:
        return []
    res = []
    for line in open(local[mod], encoding="utf-8"):
        m = imp_re.match(line)
        if m:
            res.append(m.group(1))
    return res

DRAFTS = [
    "Chan.Audit.Math.Fm84B31",
    "Chan.Audit.Math.Fm84B37",
    "Chan.Audit.Math.Fm84EmptyTower",
    "Chan.Audit.Math.Fm84M14",
    "Chan.Audit.Separation.Fm84BasesAndRules",
    "Chan.Audit.Separation.Fm84Pending",
    "Chan.Audit.Separation.Fm84TiedCuts",
]

for src in DRAFTS:
    direct = get_imports(src)
    # Check direct
    bad_direct = []
    for d in direct:
        if not allowed_edge(src, d, local, transitive=False):
            bad_direct.append((d, "allowed_edge"))
        if d not in local and d.partition(".")[0] not in LIBRARY_ROOTS:
            bad_direct.append((d, "libraryRoots"))
    # Transitive closure
    seen = set()
    q = deque(direct)
    bad_trans = []
    while q:
        cur = q.popleft()
        if cur in seen:
            continue
        seen.add(cur)
        if not allowed_edge(src, cur, local, transitive=True):
            bad_trans.append(cur)
        if cur in local:
            for nxt in get_imports(cur):
                if nxt not in seen:
                    q.append(nxt)
    local_reach = sorted(m for m in seen if m in local)
    ext_roots = sorted({m.partition(".")[0] for m in seen if m not in local})
    print(f"{src}:")
    print(f"  direct={direct}")
    print(f"  local_closure_count={len(local_reach)} ext_roots={ext_roots}")
    print(f"  bad_direct={bad_direct} bad_trans={bad_trans}")
