import os, re, glob

REPO = "/var/tmp/fm-pre-w4-audit-verify-fm84/repo/formal_math"
DRAFTS = [
    "Chan/Audit/Math/Fm84B31.lean",
    "Chan/Audit/Math/Fm84B37.lean",
    "Chan/Audit/Math/Fm84EmptyTower.lean",
    "Chan/Audit/Math/Fm84M14.lean",
    "Chan/Audit/Separation/Fm84BasesAndRules.lean",
    "Chan/Audit/Separation/Fm84Pending.lean",
    "Chan/Audit/Separation/Fm84TiedCuts.lean",
]

FORBIDDEN = [
    r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b", r"\baxiom\b",
    r"\bunsafe\b", r"\bimplemented_by\b", r"\bextern\b", r"\bpartial\b",
    r"#eval\b", r"\bset_option\b", r"\bprelude\b", r"\bmeta\s+import\b",
    r"\bimport\s+all\b", r"\binclude_str\b", r"\beval%", r"\bby_elab\b",
    r"\brun_tac\b", r"\brun_cmd\b", r"\brun_meta\b", r"\brun_elab\b",
    r"#exit\b",
]

print("=== 1. FORBIDDEN TOKENS CHECK ===")
for rel in DRAFTS:
    p = os.path.join(REPO, rel)
    text = open(p, encoding="utf-8").read()
    hits = []
    for pat in FORBIDDEN:
        for m in re.finditer(pat, text):
            line_no = text[:m.start()].count("\n") + 1
            hits.append((line_no, pat, m.group(0)))
    print(f"{rel}: {'CLEAN' if not hits else hits}")

print("\n=== 2. CITATION CHECK IN DRAFTS ===")
cite_pat = re.compile(r"\b\d{3}:\d+\b|第\s*\d+\s*课|课\s*\d+|\[[0-9]{3}:")
for rel in DRAFTS:
    p = os.path.join(REPO, rel)
    text = open(p, encoding="utf-8").read()
    hits = [(text[:m.start()].count("\n") + 1, m.group(0)) for m in cite_pat.finditer(text)]
    print(f"{rel}: {'NO CITATIONS' if not hits else hits}")

print("\n=== 3. IMPORTS & MODULE HEADER CHECK ===")
for rel in DRAFTS:
    p = os.path.join(REPO, rel)
    lines = open(p, encoding="utf-8").read().splitlines()
    first = lines[0] if lines else ""
    imps = [(i+1, l) for i, l in enumerate(lines) if re.match(r"^(public\s+)?import\s+", l)]
    ns = [(i+1, l) for i, l in enumerate(lines) if l.startswith("namespace ")]
    exp = [(i+1, l) for i, l in enumerate(lines) if "@[expose]" in l or "public section" in l]
    print(f"{rel}:")
    print(f"  line1={first!r}")
    print(f"  expose={exp}")
    print(f"  namespace={ns}")
    print(f"  imports={imps}")

print("\n=== 4. NAME COLLISION CHECK AGAINST BASELINE ===")
# Check if any draft namespace or module name already exists in repo (excluding the 7 drafts)
draft_set = {os.path.join(REPO, r) for r in DRAFTS}
all_lean = glob.glob(os.path.join(REPO, "**/*.lean"), recursive=True)
existing_namespaces = set()
for f in all_lean:
    if f in draft_set or "/verification/" in f or "/.lake/" in f:
        continue
    for line in open(f, encoding="utf-8"):
        m = re.match(r"^\s*namespace\s+(\S+)", line)
        if m:
            existing_namespaces.add((m.group(1), os.path.relpath(f, REPO)))

for rel in DRAFTS:
    p = os.path.join(REPO, rel)
    for line in open(p, encoding="utf-8"):
        m = re.match(r"^\s*namespace\s+(\S+)", line)
        if m:
            ns = m.group(1)
            clash = [x for x in existing_namespaces if x[0] == ns]
            print(f"{rel} namespace {ns}: {'NO COLLISION' if not clash else clash}")
