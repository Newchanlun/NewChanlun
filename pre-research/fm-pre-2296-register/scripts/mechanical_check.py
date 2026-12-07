#!/usr/bin/env python3
"""Mechanical checks for decl/2296-register-open-choices on committed HEAD (or --worktree)."""
import argparse
import difflib
import pathlib
import re
import subprocess
import yaml

WORK = pathlib.Path("/Volumes/AgentStorage/fm/work/fm-pre-2296-register")
REPO = WORK / "repo"
LEAN_FILE = "formal_math/Chan/Defs/Base/Segment.lean"
YAML_FILE = "formal_math/formalization.yaml"
HIST_FILE = "formal_math/HISTORY.md"
EXPECTED_CHANGED = sorted([LEAN_FILE, YAML_FILE, HIST_FILE])
EXPECTED_IDS = ["B-1", "B-4", "B-11", "B-18"]
STATUS_FIELDS = ["disposition", "delivery_state", "audit_status", "target_audit_status"]

def git(*args) -> bytes:
    return subprocess.check_output(["git", "-C", str(REPO), *args])

def git_text(*args) -> str:
    return git(*args).decode("utf-8")

def strip_comments_raw(src: bytes) -> bytes:
    """Strictly strip Lean line comments, nested block comments, and docstrings without altering remaining whitespace."""
    pat = re.compile(rb'"(?:[^"\\]|\\.)*"|--[^\n]*|/-')
    out = bytearray()
    i = 0
    while True:
        m = pat.search(src, i)
        if not m:
            break
        out.extend(src[i:m.start()])
        i = m.end()
        tok = m.group(0)
        if tok.startswith(b'"'):
            out.extend(tok)
        elif tok == b"/-":
            depth = 1
            for z in re.finditer(rb"/-|-/", src[i:]):
                depth += 1 if z.group(0) == b"/-" else -1
                if depth == 0:
                    i += z.end()
                    break
            else:
                raise ValueError("Unclosed block comment")
    out.extend(src[i:])
    return bytes(out)

def normalize_blank_and_trailing(src: bytes) -> bytes:
    return b"\n".join(line.rstrip() for line in src.splitlines() if line.strip()) + b"\n"

def norm_md(s: str) -> str:
    return s.replace("`", "").replace("**", "").strip()

def extract_added_spans(old_s: str, new_s: str) -> list[str]:
    sm = difflib.SequenceMatcher(None, old_s, new_s)
    spans = []
    for tag, i1, i2, j1, j2 in sm.get_opcodes():
        if tag in ("insert", "replace"):
            spans.append(new_s[j1:j2])
    return spans

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", default=None)
    ap.add_argument("--head", default="HEAD")
    ap.add_argument("--worktree", action="store_true")
    ap.add_argument("--driver-out", default=str(WORK / "scripts/check_refs.lean"))
    args = ap.parse_args()

    head_sha = "WORKTREE" if args.worktree else git_text("rev-parse", args.head).strip()
    base_sha = args.base or git_text("merge-base", "origin/main", "HEAD").strip()

    print(f"BASE={base_sha}")
    print(f"HEAD={head_sha}")

    def read_at(ref: str, rel: str) -> bytes:
        if ref == "WORKTREE":
            return (REPO / rel).read_bytes()
        return git("show", f"{ref}:{rel}")

    def diff_u0(rel: str) -> str:
        if args.worktree:
            return git_text("diff", "-U0", base_sha, "--", rel)
        return git_text("diff", "-U0", base_sha, head_sha, "--", rel)

    # 0. Changed paths
    if args.worktree:
        changed = sorted(git_text("diff", "--name-only", base_sha).splitlines())
    else:
        changed = sorted(git_text("diff", "--name-only", base_sha, head_sha).splitlines())
    assert changed == EXPECTED_CHANGED, f"Unexpected changed files: {changed}"
    print(f"[PASS] 0. Changed files exact match ({len(changed)} files): {changed}")

    # 1. Comment-stripped byte checks on Segment.lean
    a = read_at(base_sha, LEAN_FILE)
    b = read_at(head_sha, LEAN_FILE)
    sa, sb = strip_comments_raw(a), strip_comments_raw(b)
    na, nb = normalize_blank_and_trailing(sa), normalize_blank_and_trailing(sb)
    print(
        f"[CHECK] 1. {LEAN_FILE}: raw_strip base={len(sa)} head={len(sb)} eq={sa == sb}; "
        f"norm_nonempty base={len(na)} head={len(nb)} eq={na == nb}"
    )
    assert na == nb, f"Normalized non-empty code mismatch in {LEAN_FILE}!"

    # Verify only 1 line changed in Segment.lean
    seg_diff = [l for l in diff_u0(LEAN_FILE).splitlines() if re.match(r"^[+-](?![+-])", l)]
    assert len(seg_diff) == 2, f"Expected 2 diff lines in Segment.lean, got {len(seg_diff)}"
    print(f"[PASS] 1a. {LEAN_FILE} diff exactly 1 line replaced (+1/-1).")

    # Verify statement-lock.json zero diff
    assert diff_u0("formal_math/statement-lock.json") == "", "statement-lock.json modified!"
    print("[PASS] 1b. formal_math/statement-lock.json zero diff.")

    # 2. 4-step citation check on modified Segment.lean quote (078:206) + all YAML citations
    blog_dir = REPO / "docs/chanlun/text/blog"
    p78 = blog_dir / "078-第78课.md"
    l78 = p78.read_text(encoding="utf-8").splitlines()
    boundary_idx = next(i for i, l in enumerate(l78, 1) if "↑正文" in l)
    line206 = l78[205]
    eq_pos = line206.find("==")
    assert eq_pos >= 0, "== not found on 078:206"
    answer_side = line206[eq_pos + 2:]
    seg_lines = b.decode("utf-8").splitlines()
    l494 = seg_lines[493]
    m = re.match(r"^\[二级旁证 078:206\] (.+) -/$", l494)
    assert m, f"Unexpected line 494: {l494!r}"
    quoted = m.group(1)
    assert quoted == answer_side, "Quoted string does not equal answer side after =="
    assert quoted in line206 and "==" not in quoted, "Quoted string crosses == or not substring"
    assert boundary_idx < 206, "Expected 078:206 after body boundary"
    assert not re.search(r"（注：|\(娇注：|\(注：|（娇注：", quoted), "Inline note found in quoted answer"
    print(f"[PASS] 2a. Segment.lean:494 078:206 4-step check passed (boundary=L{boundary_idx}, ==@idx {eq_pos}, contiguous answer substring len={len(quoted)}).")

    # Check B-6 citation matches Segment.lean:494
    old_yaml = yaml.safe_load(read_at(base_sha, YAML_FILE).decode("utf-8"))
    new_yaml = yaml.safe_load(read_at(head_sha, YAML_FILE).decode("utf-8"))
    b6 = next(x for x in new_yaml if x["id"] == "B-6")
    b6_c206 = next(c for c in b6["citations"] if str(c.get("cite")) == "078:206")
    assert b6_c206["quote"] == quoted, "Segment.lean:494 disagrees with B-6 078:206 quote"
    print("[PASS] 2b. Segment.lean:494 exact match with B-6 078:206 citation.")

    # Check all YAML citation quotes against canonical blog files
    blog_files = {}
    for fp in blog_dir.glob("*.md"):
        mm = re.match(r"^(\d{3})-", fp.name)
        if mm:
            blog_files[mm.group(1)] = fp.read_text(encoding="utf-8").splitlines()
    quote_total = 0
    for it in new_yaml:
        for c in it.get("citations") or []:
            cite = c.get("cite")
            q = c.get("quote")
            if q and cite and ":" in str(cite):
                les_s, ln_s = str(cite).split(":", 1)
                if les_s.isdigit() and ln_s.isdigit():
                    les = f"{int(les_s):03d}"
                    ln = int(ln_s)
                    if les in blog_files and 1 <= ln <= len(blog_files[les]):
                        assert q in blog_files[les][ln - 1], f"YAML quote mismatch {it['id']} {les}:{ln}"
                        quote_total += 1
    print(f"[PASS] 2c. All {quote_total} YAML citation quotes match docs/chanlun/text/blog/ canonical lines.")

    # 3. YAML structural, 4 status fields, and changed entries check
    assert len(old_yaml) == len(new_yaml) == 46
    changed_ids = []
    added_texts = [(LEAN_FILE + ":494", quoted)]
    for o, n in zip(old_yaml, new_yaml):
        assert o["id"] == n["id"]
        assert set(o.keys()) == set(n.keys())
        for sf in STATUS_FIELDS:
            assert o.get(sf) == n.get(sf), f"Status field {sf} changed in {o['id']}"
        for k in o:
            if k == "history_revision":
                if o[k] != n[k]:
                    changed_ids.append(o["id"])
                    for sp in extract_added_spans(o[k], n[k]):
                        added_texts.append((f"YAML:{o['id']}", sp))
            else:
                assert o[k] == n[k], f"Non-history_revision field {k} changed in {o['id']}"
    assert changed_ids == EXPECTED_IDS, f"Unexpected changed_ids: {changed_ids}"
    raw_yaml_edits = [s for s in diff_u0(YAML_FILE).splitlines() if re.match(r"^[+-](?![+-])", s)]
    assert len(raw_yaml_edits) == 8 and all(re.match(r"^[+-]\s+history_revision:", s) for s in raw_yaml_edits)
    print(f"[PASS] 3. formalization.yaml 46 entries; only history_revision changed on {changed_ids}; 4 status fields & remaining 42 entries untouched; raw diff 8 lines.")

    # 4. 35/35 HISTORY.md sync on base and head
    for label, ref in (("BASE", base_sha), ("HEAD", head_sha)):
        ym = {v["id"]: v["history_revision"] for v in yaml.safe_load(read_at(ref, YAML_FILE).decode("utf-8")) if v.get("history_revision")}
        hm = dict(re.findall(r"^- \*\*(B-\d+)\*\*（[^）]*）：(.+)$", read_at(ref, HIST_FILE).decode("utf-8"), re.M))
        assert len(ym) == 35 and set(ym) == set(hm), f"{label} count mismatch ym={len(ym)} hm={len(hm)}"
        bad = [k for k in ym if norm_md(ym[k]) != norm_md(hm[k])]
        assert not bad, f"{label} HISTORY mismatch on {bad}"
        print(f"[PASS] 4. {label} 35/35 history_revision vs HISTORY.md exact match after stripping backticks and bold.")
    raw_hist_edits = [s for s in diff_u0(HIST_FILE).splitlines() if (s.startswith("+") and not s.startswith("+++")) or (s.startswith("-") and not s.startswith("---"))]
    assert len(raw_hist_edits) == 8, f"Unexpected HISTORY.md diff lines: {len(raw_hist_edits)}"
    print("[PASS] 4b. HISTORY.md raw diff exactly 8 lines (B-1, B-4, B-11, B-18 only).")

    # 5. Forbidden dashes / banned word "淘汰" / emojis in added/modified spans
    emoji_re = re.compile(r"[\U0001F300-\U0001FAFF\u2600-\u27BF]")
    for loc, txt in added_texts:
        for bad in ("—", "–", "--", "淘汰"):
            assert bad not in txt, f"Disallowed token {bad!r} in {loc}: {txt}"
        assert not emoji_re.search(txt), f"Emoji found in {loc}: {txt}"
    print("[PASS] 5. Zero dashes, zero '淘汰', zero emojis in all added/modified spans.")

    # 6. Extract all fully qualified Lean names and generate #check driver
    fq_pat = re.compile(r"\b(?:ChanTest|Chan|ChanDyn|ChanExplore|ChanChallenge)(?:\.[A-Za-z0-9_?]+)+")
    fq_all = sorted(set(m for _, txt in added_texts for m in fq_pat.findall(txt)))
    mods = []
    decls = []
    for n in fq_all:
        if (REPO / "formal_math" / (n.replace(".", "/") + ".lean")).is_file():
            mods.append(n)
        else:
            decls.append(n)

    imports = [
        "Chan.Defs.Alt.Basic",
        "Chan.Defs.Base.Segment",
        "Chan.Defs.Center.Center",
        "Chan.Defs.Level.Rule",
        "Chan.Defs.Level.Tower",
        "Chan.Defs.Level.Canonical",
        "Chan.Defs.Level.CarryNine",
        "Chan.Defs.Level.CleanSplit",
        "Chan.Defs.Limits.Liveness",
        "Chan.Defs.Signal.Phase",
        "Chan.Defs.Signal.Points",
        "Chan.Defs.Dynamics.Divergence",
        "Chan.Proofs.TowerCloseout",
        "Chan.Proofs.CanonicalTowerBase",
        "Chan.Proofs.CleanSplitRelations",
        "Chan.Proofs.DirectionReadersStructure",
        "Chan.Proofs.DivergenceLimitsExtremeRef",
        "Chan.Proofs.DivergenceLimitsInternalBranch",
        "ChanTest.Closeout2320Regressions",
        "ChanTest.CleanSplitWitnesses",
        "ChanTest.Fm2556ExtremeRefWitnesses",
        "ChanTest.Fm2556InternalBranchWitnesses",
    ]
    short_checks = [
        "-- Short names, fields, and parameter names referenced in added/modified text",
        "#check fun (d : Chan.Defs.Signal.Decomposition Int) => d.closingDir?",
        "#check fun (side : Chan.Defs.Alt.Dir) (zone : Chan.Defs.Order.Bar Int) (xs : List (Chan.Defs.Alt.Seg Int)) (cut : Nat) (prices : Nat → Option (Int × Int)) (allowGapLeave useExitEndpoint : Bool) => Chan.Defs.Signal.BreakoutRetest side zone xs cut prices allowGapLeave useExitEndpoint",
        "#check @Chan.Defs.Alt.Seg.mk",
        "#check @Chan.Defs.Base.parseSegments",
    ]
    driver = [f"import {m}" for m in imports] + ["", "-- Auto-generated #check driver for all fully qualified names in added/modified text"]
    for n in decls:
        driver.append(f"#check @{n}")
    driver.append("")
    driver.extend(short_checks)

    out_path = pathlib.Path(args.driver_out)
    out_path.write_text("\n".join(driver) + "\n", encoding="utf-8")
    print(f"[PASS] 6. Extracted {len(decls)} distinct fully qualified declarations (+ {len(mods)} module-only refs, + 4 short/param checks) -> {out_path}")
    for d in decls:
        print("  DECL:", d)
    if mods:
        print("  MODS:", mods)

if __name__ == "__main__":
    main()
