#!/usr/bin/env python3
"""Mechanical checks on a specific git commit (default HEAD) against base (default merge-base with origin/main)."""
import argparse
import difflib
import pathlib
import re
import subprocess
import yaml

WORK = pathlib.Path("/Volumes/AgentStorage/fm/work/fm-pre-verify-2595-r1")
REPO = WORK / "checkout"
LEAN_FILES = (
    "formal_math/Chan/Defs/Path/History.lean",
    "formal_math/Chan/Defs/Level/Canonical.lean",
)

def git(*args) -> bytes:
    return subprocess.check_output(["git", "-C", str(REPO), *args])

def git_text(*args) -> str:
    return git(*args).decode("utf-8")

def strip_comments_raw(src: bytes) -> bytes:
    """Strictly strip Lean line comments, nested block comments, and docstrings; do NOT alter whitespace or blank lines."""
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

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", default=None)
    ap.add_argument("--head", default="HEAD")
    ap.add_argument("--worktree", action="store_true", help="Pre-commit check on working tree instead of committed HEAD")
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

    # 0. Changed paths check
    if args.worktree:
        changed = git_text("diff", "--name-only", base_sha).splitlines()
    else:
        changed = git_text("diff", "--name-only", base_sha, head_sha).splitlines()
    expected = sorted([
        *LEAN_FILES,
        "formal_math/formalization.yaml",
        "formal_math/HISTORY.md",
    ])
    assert sorted(changed) == expected, f"Unexpected changed files: {changed}"
    print(f"[PASS] 0. Changed files exact match ({len(changed)} files): {changed}")

    # 1. Two-tier comment-stripped byte checks + statement-lock.json + quote lines
    added_texts = []
    for rel in LEAN_FILES:
        a = read_at(base_sha, rel)
        b = read_at(head_sha, rel)
        sa = strip_comments_raw(a)
        sb = strip_comments_raw(b)
        na = normalize_blank_and_trailing(sa)
        nb = normalize_blank_and_trailing(sb)
        print(
            f"[CHECK] 1. {rel}: raw_strip base={len(sa)} head={len(sb)} eq={sa == sb}; "
            f"norm_nonempty base={len(na)} head={len(nb)} eq={na == nb}"
        )
        assert na == nb, f"Normalized non-empty code mismatch in {rel}!"
        if sa != sb:
            diff_lines = list(difflib.unified_diff(
                sa.decode("utf-8").splitlines(True),
                sb.decode("utf-8").splitlines(True),
                fromfile="base-raw-strip",
                tofile="head-raw-strip",
                n=1,
            ))
            print("  raw_strip diff:", "".join(diff_lines).replace("\n", "\\n"))

        qre = re.compile(rb"^\s*(\[\d{3}:\d+\][^\n]*)", re.M)
        qa = qre.findall(a)
        qb = qre.findall(b)
        assert qa == qb, f"Quote lines changed in {rel}!"
        print(f"  existing [NNN:LL] quote lines preserved: {len(qa)}")

        for l in diff_u0(rel).splitlines():
            if l.startswith("+") and not l.startswith("+++"):
                content = l[1:]
                check_str = re.sub(r"^\s*(?:/--|--)\s?", "", content)
                added_texts.append((rel, check_str))

    lock_diff = diff_u0("formal_math/statement-lock.json")
    assert lock_diff == "", "statement-lock.json modified!"
    print("[PASS] 1b. formal_math/statement-lock.json zero diff.")

    # 2. formalization.yaml structural & field check
    y_rel = "formal_math/formalization.yaml"
    h_rel = "formal_math/HISTORY.md"
    old_yaml = yaml.safe_load(read_at(base_sha, y_rel).decode("utf-8"))
    new_yaml = yaml.safe_load(read_at(head_sha, y_rel).decode("utf-8"))
    assert len(old_yaml) == len(new_yaml) == 46
    changed_ids = []
    for o, n in zip(old_yaml, new_yaml):
        assert o["id"] == n["id"]
        assert set(o.keys()) == set(n.keys())
        for k in o:
            if k == "history_revision":
                if o[k] != n[k]:
                    changed_ids.append(o["id"])
                    # Verify suffix after the first sentence is byte-identical
                    old_tail = o[k].split("。", 1)[1]
                    new_tail = n[k].split("。", 1)[1]
                    assert old_tail == new_tail, f"{o['id']} changed text after first sentence!"
                    new_first = n[k].split("。", 1)[0] + "。"
                    added_texts.append((f"YAML:{o['id']}", new_first))
            else:
                assert o[k] == n[k], f"Field {k} changed in {o['id']}"
    assert changed_ids == ["B-3", "B-19", "B-20"], f"Unexpected changed_ids: {changed_ids}"
    raw_yaml_edits = [s for s in diff_u0(y_rel).splitlines() if re.match(r"^[+-](?![+-])", s)]
    assert len(raw_yaml_edits) == 6 and all(re.match(r"^[+-]\s+history_revision:", s) for s in raw_yaml_edits)
    print(f"[PASS] 2. formalization.yaml 46 entries; only first sentence of history_revision changed on {changed_ids}; raw diff 6 lines; 4 status fields & remaining 43 entries untouched.")

    # 3. 35/35 HISTORY.md sync on base and head
    for label, ref in (("BASE", base_sha), ("HEAD", head_sha)):
        ym = {v["id"]: v["history_revision"] for v in yaml.safe_load(read_at(ref, y_rel).decode("utf-8")) if v.get("history_revision")}
        hm = dict(re.findall(r"^- \*\*(B-\d+)\*\*（[^）]*）：(.+)$", read_at(ref, h_rel).decode("utf-8"), re.M))
        assert len(ym) == 35 and set(ym) == set(hm), f"{label} count mismatch ym={len(ym)} hm={len(hm)}"
        bad = [k for k in ym if norm_md(ym[k]) != norm_md(hm[k])]
        assert not bad, f"{label} HISTORY mismatch on {bad}"
        print(f"[PASS] 3. {label} 35/35 history_revision vs HISTORY.md exact match after stripping backticks and bold.")

    raw_hist_edits = [s for s in diff_u0(h_rel).splitlines() if (s.startswith("+") and not s.startswith("+++")) or (s.startswith("-") and not s.startswith("---"))]
    assert len(raw_hist_edits) == 6, f"Unexpected HISTORY.md diff line count: {len(raw_hist_edits)}"
    print("[PASS] 3b. HISTORY.md raw diff exactly 6 lines (B-3, B-19, B-20 only).")

    # 4. Forbidden dashes check in all added/modified texts
    for loc, txt in added_texts:
        for bad in ("—", "–", "--"):
            assert bad not in txt, f"Disallowed dash {bad!r} in {loc}: {txt}"
    print("[PASS] 4. Zero dashes in all added/modified texts.")

    # 5. Canonical blog citation check (380 quotes)
    blog_dir = REPO / "docs/chanlun/text/blog"
    blog_files = {}
    for fp in blog_dir.glob("*.md"):
        m = re.match(r"^(\d{3})-", fp.name)
        if m:
            blog_files[m.group(1)] = fp.read_text(encoding="utf-8").splitlines()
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
    print(f"[PASS] 5. All {quote_total} YAML citation quotes match docs/chanlun/text/blog/ canonical lines.")

    # 6. Extract fully qualified Lean names and generate #check driver
    fq_pat = re.compile(r"\b(?:ChanTest|Chan|ChanDyn|ChanExplore)(?:\.[A-Za-z0-9_?]+)+")
    fq_all = sorted(set(m for _, txt in added_texts for m in fq_pat.findall(txt)))
    mods = []
    decls = []
    for n in fq_all:
        is_file = (REPO / "formal_math" / (n.replace(".", "/") + ".lean")).is_file()
        if is_file:
            mods.append(n)
        else:
            decls.append(n)

    imports = [
        "Chan.Defs.Path.History",
        "Chan.Defs.Level.Canonical",
        "Chan.Defs.Dynamics.Potential",
        "Chan.Defs.Dynamics.ForceSpec",
        "Chan.Defs.Dynamics.Divergence",
        "Chan.Defs.Signal.Phase",
        "Chan.Audit.Literal.DynamicsAndAudit",
    ]

    short_lines = [
        "open Chan.Defs Chan.Defs.Path Chan.Defs.Level Chan.Defs.Dynamics Chan.Defs.Signal Chan.Defs.Alt",
        "#check @Option.none",
        "#check fun (r : RevisionCount) => r.rewritten",
        "#check fun (r : RevisionCount) => r.deepest",
        "#check fun (pref : GlobalPref) => pref",
        "#check fun (mode : ForceCompareMode) => mode",
        "#check fun (s : Span) (h : List ℚ) => s.last < h.length",
        "#check fun (u v : Span) => SpanWithin v u ∧ u ≠ v",
    ]

    driver_lines = [f"import {m}" for m in imports] + ["", "-- Auto-generated #check driver for all fully qualified names in added/modified text"]
    for n in decls:
        driver_lines.append(f"#check @{n}")
    driver_lines.append("")
    driver_lines.append("-- Short names, fields, and parameter projections mentioned in added/modified text")
    driver_lines.extend(short_lines)

    out_path = pathlib.Path(args.driver_out)
    out_path.write_text("\n".join(driver_lines) + "\n", encoding="utf-8")
    print(f"[PASS] 6. Extracted {len(decls)} distinct fully qualified declarations (+ {len(mods)} module-only refs, + 7 short/projection checks) -> {out_path}")
    print("  Declarations:", decls)
    print("  Module-only refs:", mods)

if __name__ == "__main__":
    main()
