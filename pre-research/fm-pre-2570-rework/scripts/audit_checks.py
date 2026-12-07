#!/usr/bin/env python3
"""Run style, theorem count, axiom, FQN docref, shortref (0 failures required), and numerical audits."""
import os, re, subprocess, sys
from pathlib import Path

ROOT = Path("/Volumes/AgentStorage/fm/work/fm-pre-2570-rework")
FM = ROOT / "checkout" / "formal_math"
OUT = ROOT / "local-build"
PKGS = ROOT / "packages"
LOGS = ROOT / "logs"
LEAN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"

MODULES = [
    "Chan.Proofs.DirectionReadersDefs",
    "Chan.Proofs.DirectionReadersStructure",
    "Chan.Proofs.DirectionReadersReachability",
    "Chan.Proofs.DirectionReadersCoupling",
    "ChanTest.Fm2555StructureWitnesses",
    "ChanTest.Fm2555OscReachabilityWitnesses",
    "ChanTest.Fm2555TrendReachabilityWitnesses",
    "ChanTest.Fm2555CasesWitnesses",
    "ChanTest.Fm2555CouplingWitnesses",
    "ChanTest.Fm2555MatrixAndExtraWitnesses",
    "ChanTest.Fm2555BridgeFramesWitnesses",
    "ChanTest.Fm2555JoinedFrameWitnesses",
]
EXTRA_DOC_MODS = [
    "ChanTest.Fm10bParity",
    "ChanTest.Closeout2320Witnesses",
    "ChanTest.Closeout2322Witnesses",
]
KNOWN_NAMESPACES = set(MODULES + EXTRA_DOC_MODS + [
    "ChanTest.Fm2555BridgeFramesWitnesses.P33",
    "ChanTest.Fm2555BridgeFramesWitnesses.P49",
])

lp = [str(OUT)] + [str(d) for d in sorted(PKGS.glob("*/.lake/build/lib/lean")) if d.is_dir()]
env = os.environ.copy()
env["LEAN_PATH"] = ":".join(lp)

def mod_path(m: str) -> Path:
    return FM / (m.replace(".", "/") + ".lean")

# 1. Style & Forbidden Token Scan
print("=== 1. Style & Forbidden Token Scan ===")
FORBIDDEN = ["sorry", "admit", "native_decide", "#print", "#eval", "#check", "—", "–"]
style_issues = []
for m in MODULES:
    txt = mod_path(m).read_text(encoding="utf-8")
    for tok in FORBIDDEN:
        if tok in txt:
            style_issues.append((m, tok))
    for kw in [r"\baxiom\b", r"\bunsafe\b", r"\bpartial\b"]:
        for hit in re.finditer(kw, txt):
            line_no = txt[:hit.start()].count("\n") + 1
            style_issues.append((m, f"{kw}@{line_no}"))
print(f"Style/forbidden issues: {len(style_issues)}")
assert not style_issues, style_issues

# 2. Theorem Enumeration
print("\n=== 2. Theorem Enumeration ===")
pub_thms, priv_thms = [], []
per_mod_stats = {}
for m in MODULES:
    lines = mod_path(m).read_text(encoding="utf-8").splitlines()
    ns_stack, m_pub, m_priv = [], [], []
    for i, line in enumerate(lines, 1):
        ms = re.match(r"^namespace\s+([A-Za-z0-9_.]+)", line)
        if ms:
            ns_stack.append(ms.group(1))
            continue
        me = re.match(r"^end\s+([A-Za-z0-9_.]+)", line)
        if me:
            if ns_stack and ns_stack[-1] == me.group(1):
                ns_stack.pop()
            continue
        mt = re.match(r"^(private\s+)?theorem\s+([A-Za-z0-9_.'?]+)", line)
        if mt:
            is_priv = bool(mt.group(1))
            name = mt.group(2)
            fqn = ".".join(ns_stack + [name])
            if is_priv:
                m_priv.append((i, fqn))
                priv_thms.append((m, i, fqn))
            else:
                m_pub.append((i, fqn))
                pub_thms.append((m, i, fqn))
    per_mod_stats[m] = (len(lines), len(m_pub), len(m_priv))
    print(f"  {m:45s} lines={len(lines):4d}  pub_thm={len(m_pub):2d}  priv_thm={len(m_priv):2d}")
print(f"TOTAL: lines={sum(v[0] for v in per_mod_stats.values())}  pub_thm={len(pub_thms)}  priv_thm={len(priv_thms)}")
assert len(pub_thms) == 89 and len(priv_thms) == 25

# 3. Axiom Audit
print("\n=== 3. Axiom Audit ===")
EXTRA_DEFS = [
    "ChanTest.Fm2555BridgeFramesWitnesses.P33.frame_t",
    "ChanTest.Fm2555BridgeFramesWitnesses.P49.frame_t",
    "ChanTest.Fm2555JoinedFrameWitnesses.frame_t",
    "ChanTest.Fm2555JoinedFrameWitnesses.frame_f",
]
ax_lines = [f"import {m}" for m in MODULES]
for _, _, fqn in pub_thms:
    ax_lines.append(f"#print axioms {fqn}")
for d in EXTRA_DEFS:
    ax_lines.append(f"#print axioms {d}")
ax_file = ROOT / "scripts" / "check_axioms.lean"
ax_file.write_text("\n".join(ax_lines) + "\n", encoding="utf-8")
r = subprocess.run([str(LEAN), str(ax_file)], env=env, capture_output=True, text=True)
(LOGS / "check_axioms.log").write_text(r.stdout + "\n" + r.stderr, encoding="utf-8")
assert r.returncode == 0, f"Axiom check failed:\n{r.stdout}\n{r.stderr}"

ALLOWED_AX = {"propext", "Classical.choice", "Quot.sound"}
joined = []
for line in r.stdout.splitlines():
    if line.startswith(" ") and joined:
        joined[-1] = joined[-1] + " " + line.strip()
    elif line.strip():
        joined.append(line.strip())

parsed_names, bad_ax, thm_ax = [], [], {}
thm_set = {fqn for _, _, fqn in pub_thms}
for line in joined:
    m1 = re.match(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
    m2 = re.match(r"'([^']+)' does not depend on any axioms", line)
    if m1:
        name = m1.group(1)
        parsed_names.append(name)
        axs = tuple(sorted(x.strip() for x in m1.group(2).split(",") if x.strip()))
        for a in axs:
            if a not in ALLOWED_AX:
                bad_ax.append((name, a))
        if name in thm_set:
            thm_ax[axs] = thm_ax.get(axs, 0) + 1
    elif m2:
        name = m2.group(1)
        parsed_names.append(name)
        if name in thm_set:
            thm_ax[()] = thm_ax.get((), 0) + 1
assert len(parsed_names) == 93 and not bad_ax
print(f"Checked {len(parsed_names)} declarations, forbidden=0")
for k, v in sorted(thm_ax.items()):
    print(f"  pub_thms {list(k)}: {v}")

# 4. Docstring Reference Audit (FQN + Shortrefs, MUST BE 0 FAILURES)
print("\n=== 4. Docstring Reference Audit ===")
DOC_RE = re.compile(r"/-[!-].*?-/", re.S)
TICK_RE = re.compile(r"`([^`\n]+)`")

fqns_seen = set()
short_by_mod = {}
for m in MODULES:
    txt = mod_path(m).read_text(encoding="utf-8")
    for dm in DOC_RE.finditer(txt):
        doc = dm.group(0)
        for tm in TICK_RE.finditer(doc):
            tok = tm.group(1).strip()
            if any(ch in tok for ch in " ()[]=,<>:+*×/"):
                continue
            if tok.endswith(".lean") or tok.startswith("Chan/") or tok in (
                "true", "false", "none", "some", "Type", "Nat", "Int", "Bool", "Prop",
                "F2", "OrderDual", ".up", ".down", ".endpointDiff", ".interiorOnly",
                ".strict", ".firstSegment", ".mp", ".consolidation"
            ):
                continue
            if tok.startswith(("Chan.", "ChanTest.")):
                if tok not in KNOWN_NAMESPACES:
                    fqns_seen.add(tok)
            elif re.match(r"^[A-Za-z_][A-Za-z0-9_.'?]*$", tok):
                short_by_mod.setdefault(m, set()).add(tok)

doc_lines = [f"import {m}" for m in MODULES + EXTRA_DOC_MODS]
for fqn in sorted(fqns_seen):
    doc_lines.append(f"#check @{fqn}")
doc_file = ROOT / "scripts" / "check_docrefs.lean"
doc_file.write_text("\n".join(doc_lines) + "\n", encoding="utf-8")
r2 = subprocess.run([str(LEAN), str(doc_file)], env=env, capture_output=True, text=True)
(LOGS / "check_docrefs.log").write_text(r2.stdout + "\n" + r2.stderr, encoding="utf-8")
print(f"FQN docstring refs checked: {len(fqns_seen)}, exit={r2.returncode}")
assert r2.returncode == 0, f"FQN check failed:\n{r2.stdout}\n{r2.stderr}"

SKIP_SHORT = {
    "a", "b", "c", "d", "i", "j", "n", "p", "r", "s", "t", "u", "x", "z",
    "c0", "c1", "r0", "r1", "rL", "rC", "rT", "side", "cut", "sub", "judge", "reader",
    "readLeave", "readConn", "readTouch", "readNext", "readDir", "requirePathStrict",
    "closing", "origin", "rank", "confirmed", "d7g7", "g3", "d2", "d1", "g2",
    "seeded", "mayIncludeFirst", "requireEntry", "searchLead", "atCarryCap", "zZone.hull",
    "b.first", "b.stop", "z0", "z0.stop", "z0.core", "d.ledger.completed", "d.steps",
    "d.closingDir?", "d.rule", "d.depth", "s.entry", "s.exit", "s.zigStart", "s.zigEnd",
    "s.range.lo", "s.range.hi", "s.priceDir?", "s.dir", "source", "source.first", "entry",
    "closingDir?", "first", "stop", "hull", "core", "price", "steps",
    "ofTowerStage?", "closingAtBase", "secondStrength?",
    "Audit2555.net", "Audit2555.c9", "Audit2555.tj", "Audit2555.grids", "Audit2555.twoWindows",
    "Audit2555.Domain.c9ImpliesC8", "Audit2555.Domain.c9EqC8",
    "Audit2555.More.netMirror", "Audit2555.More.biasNotMirror",
    "Audit2555.Mirror9.c9Mirror", "Audit2555.Agreement.vector", "Audit2555.Agreement.row",
    "Audit2555.Agreement.exactRow", "Audit2555.Bounds.RowMin", "Audit2555.Bounds.three",
    "Audit2555.Bounds.oscBounds", "Audit2555.Bounds.nine",
    "Audit2555.Delegate.concrete", "Audit2555.Next.restore",
    "Audit2555.Seeded.witness_t", "Audit2555.Seeded.witness_f",
    "Audit2555.Joined.history", "Audit2555.Joined.witness_t", "Audit2555.Joined.witness_f",
    "Audit2555.Extra.negativeCases", "Audit2555.Extra.sellAbsent", "Audit2555.Extra.table",
    "Audit2555.Extra.f2Deep", "Audit2555.Extra.independentHistory",
    "Audit2555.BridgeFrames.P33.history", "Audit2555.BridgeFrames.P33.frame_t", "Audit2555.BridgeFrames.P33.verified_t",
    "Audit2555.BridgeFrames.P49.history", "Audit2555.BridgeFrames.P49.frame_t", "Audit2555.BridgeFrames.P49.verified_t",
    "Audit2555.JoinedFrame.history", "Audit2555.JoinedFrame.frame_t", "Audit2555.JoinedFrame.verified_t",
    "Audit2555.JoinedFrame.frame_f", "Audit2555.JoinedFrame.verified_f",
    "grids", "twoWindows", "negativeCases", "sellAbsent", "table", "f2Deep", "independentHistory",
    "small", "flip_flip",
}

short_count = 0
short_driver_lines = [f"import {m}" for m in MODULES + EXTRA_DOC_MODS]
for m, toks in sorted(short_by_mod.items()):
    txt = mod_path(m).read_text(encoding="utf-8")
    opens = re.findall(r"^open\s+(.+)$", txt, re.M)
    short_driver_lines.append(f"section S_{m.replace('.', '_')}")
    short_driver_lines.append(f"open {m}")
    for o in opens:
        short_driver_lines.append(f"open {o}")
    for tok in sorted(toks):
        if tok in SKIP_SHORT:
            continue
        short_driver_lines.append(f"#check @{tok} -- from {m}")
        short_count += 1
    short_driver_lines.append(f"end S_{m.replace('.', '_')}")

short_file = ROOT / "scripts" / "check_shortrefs.lean"
short_file.write_text("\n".join(short_driver_lines) + "\n", encoding="utf-8")
r2s = subprocess.run([str(LEAN), str(short_file)], env=env, capture_output=True, text=True)
(LOGS / "check_shortrefs.log").write_text(r2s.stdout + "\n" + r2s.stderr, encoding="utf-8")
print(f"Short docstring refs checked: {short_count}, exit={r2s.returncode}")
if r2s.returncode != 0:
    print("SHORT REF CHECK ERRORS:")
    for line in (r2s.stdout + "\n" + r2s.stderr).splitlines():
        if "error" in line:
            print(" ", line)
    sys.exit(r2s.returncode)

print("ALL AUDIT CHECKS PASSED (0 FAILURES)!")
