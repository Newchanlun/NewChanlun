#!/usr/bin/env python3
import pathlib, re

REPO = pathlib.Path("/var/tmp/fm-pre-w4-audit-verify-fm83/repo/formal_math")
DRAFTS = pathlib.Path("/var/tmp/fm-pre-w4-audit-verify-fm83/drafts")

DRAFT_FILES = [
    "Chan/Audit/Math/Fm83NestLiteral.lean",
    "Chan/Audit/Math/Fm83Return.lean",
    "Chan/Audit/Separation/Fm83Consol.lean",
    "Chan/Audit/Separation/Fm83Nest.lean",
    "Chan/Audit/Separation/Fm83TrendKind.lean",
    "Chan/Audit/Separation/Fm83Turn.lean",
    "Chan/Audit/Separation/Fm83Windows.lean",
]

FORBIDDEN_PATTERNS = [
    ("sorry", r"\bsorry\b"),
    ("sorryAx", r"\bsorryAx\b"),
    ("admit", r"\badmit\b"),
    ("native_decide", r"\bnative_decide\b"),
    ("axiom", r"\baxiom\b"),
    ("unsafe", r"\bunsafe\b"),
    ("implemented_by", r"\bimplemented_by\b"),
    ("extern", r"\bextern\b"),
    ("partial", r"\bpartial\b"),
    ("#eval", r"#eval!?"),
    ("set_option", r"\bset_option\b"),
    ("meta", r"\bmeta\b"),
    ("import all", r"\bimport\s+all\b"),
    ("prelude", r"\bprelude\b"),
]

print("=== 1. FORBIDDEN & SET_OPTION SCAN ===")
for rel in DRAFT_FILES:
    text = (DRAFTS / rel).read_text(encoding="utf-8")
    lines = text.splitlines()
    hits = []
    for lineno, line in enumerate(lines, 1):
        for label, pat in FORBIDDEN_PATTERNS:
            if re.search(pat, line):
                hits.append((lineno, label, line.strip()))
    print(f"\n[{rel}] ({len(lines)} lines):")
    if not hits:
        print("  (none)")
    for lineno, label, txt in hits:
        print(f"  L{lineno} [{label}]: {txt}")

print("\n=== 2. CITATION SCAN (课行号 / 课号 / 博文引用) ===")
CITE_PATS = [
    r"\b\d{3}:\d+\b",
    r"第\s*\d+\s*课",
    r"\[\d+:\d+\]",
    r"docs/chanlun",
    r"ChanTest\.",
]
for rel in DRAFT_FILES:
    text = (DRAFTS / rel).read_text(encoding="utf-8")
    lines = text.splitlines()
    hits = []
    for lineno, line in enumerate(lines, 1):
        for pat in CITE_PATS:
            if re.search(pat, line):
                hits.append((lineno, pat, line.strip()))
    print(f"\n[{rel}]:")
    if not hits:
        print("  (none)")
    for lineno, pat, txt in hits:
        print(f"  L{lineno} [{pat}]: {txt}")

print("\n=== 3. HEADER / IMPORTS / NAMESPACE / DECLARATIONS ===")
for rel in DRAFT_FILES:
    text = (DRAFTS / rel).read_text(encoding="utf-8")
    lines = text.splitlines()
    mod = rel[:-5].replace("/", ".")
    print(f"\n[{rel}] -> module {mod}")
    imports = []
    namespaces = []
    decls = []
    theorems = []
    has_module_first = (len(lines) > 0 and lines[0].strip() == "module")
    has_expose = any("@[expose] public section" in ln for ln in lines)
    for lineno, line in enumerate(lines, 1):
        m_imp = re.match(r"^(public\s+)?import\s+([A-Za-z0-9_.]+)", line.strip())
        if m_imp:
            imports.append((lineno, bool(m_imp.group(1)), m_imp.group(2)))
        m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.]+)", line.strip())
        if m_ns:
            namespaces.append((lineno, m_ns.group(1)))
        m_decl = re.match(r"^(?:private\s+|protected\s+)?(theorem|def|abbrev|structure|inductive|lemma)\s+([A-Za-z0-9_.']+)", line.strip())
        if m_decl:
            decls.append((lineno, m_decl.group(1), m_decl.group(2)))
            if m_decl.group(1) in ("theorem", "lemma"):
                theorems.append((lineno, m_decl.group(2)))
    print(f"  module_first={has_module_first}, expose_public_section={has_expose}")
    print(f"  namespaces={namespaces}")
    print(f"  imports={imports}")
    print(f"  theorems ({len(theorems)}): {theorems}")

print("\n=== 4. FULL-QUALIFIED NAME COLLISION CHECK AGAINST BASELINE ===")
# Collect all baseline namespaces+decls
baseline_fqns = {}
draft_set = {str(REPO / rel) for rel in DRAFT_FILES}
for lean_file in sorted(REPO.rglob("*.lean")):
    if str(lean_file) in draft_set or ".lake" in lean_file.parts or "verification" in lean_file.parts:
        continue
    rel = str(lean_file.relative_to(REPO))
    ns_stack = []
    for lineno, line in enumerate(lean_file.read_text(encoding="utf-8").splitlines(), 1):
        s = line.strip()
        m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.]+)", s)
        if m_ns:
            ns_stack.append(m_ns.group(1))
        m_end = re.match(r"^end\s+([A-Za-z0-9_.]+)", s)
        if m_end and ns_stack:
            ns_stack.pop()
        m_decl = re.match(r"^(?:private\s+|protected\s+)?(theorem|def|abbrev|structure|inductive|lemma)\s+([A-Za-z0-9_.']+)", s)
        if m_decl:
            fqn = ".".join(ns_stack + [m_decl.group(2)]) if ns_stack else m_decl.group(2)
            baseline_fqns.setdefault(fqn, []).append(f"{rel}:{lineno}")

collisions = []
short_name_collisions = []
baseline_short = {}
for fqn, locs in baseline_fqns.items():
    short = fqn.split(".")[-1]
    baseline_short.setdefault(short, []).extend([(fqn, l) for l in locs])

for rel in DRAFT_FILES:
    ns_stack = []
    for lineno, line in enumerate((DRAFTS / rel).read_text(encoding="utf-8").splitlines(), 1):
        s = line.strip()
        m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.]+)", s)
        if m_ns:
            ns_stack.append(m_ns.group(1))
        m_end = re.match(r"^end\s+([A-Za-z0-9_.]+)", s)
        if m_end and ns_stack:
            ns_stack.pop()
        m_decl = re.match(r"^(?:private\s+|protected\s+)?(theorem|def|abbrev|structure|inductive|lemma)\s+([A-Za-z0-9_.']+)", s)
        if m_decl:
            name = m_decl.group(2)
            fqn = ".".join(ns_stack + [name]) if ns_stack else name
            if fqn in baseline_fqns:
                collisions.append((f"{rel}:{lineno}", fqn, baseline_fqns[fqn]))
            if m_decl.group(1) in ("theorem", "lemma") and name in baseline_short:
                short_name_collisions.append((f"{rel}:{lineno}", fqn, baseline_short[name]))

print("  Exact FQN collisions:", collisions if collisions else "(none)")
print("  Theorem short-name collisions across repo:")
if not short_name_collisions:
    print("    (none)")
for loc, fqn, others in short_name_collisions:
    print(f"    {loc} {fqn} <-> {others}")
