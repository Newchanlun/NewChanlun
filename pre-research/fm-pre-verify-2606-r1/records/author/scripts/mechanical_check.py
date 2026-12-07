#!/usr/bin/env python3
"""Mechanical checks for decl/2296-second-point-scope on committed HEAD."""
import argparse
import difflib
import pathlib
import re
import subprocess
import yaml

WORK = pathlib.Path("/Volumes/AgentStorage/fm/work/fm-pre-2296-second-scope")
REPO = WORK / "repo"
LEAN_FILE = "formal_math/Chan/Defs/Signal/Points.lean"
YAML_FILE = "formal_math/formalization.yaml"
HIST_FILE = "formal_math/HISTORY.md"
EXPECTED_CHANGED = sorted([LEAN_FILE, YAML_FILE, HIST_FILE])
EXPECTED_IDS = ["B-10"]
STATUS_FIELDS = ["disposition", "delivery_state", "audit_status", "target_audit_status"]

FROZEN_FROM_2597 = (
    "现行 `secondStrength?` 及其买卖布尔投影只表达版本四在已有本级一类点之后的回试："
    "给定分解和力度判定，锚点是二类切点前两段处的本级一类点；"
    "在仍属中阴、反弹与回试方向相合且所需价格与原末枢可读时，按回试与原末枢、锚点的价格关系分级。"
    "本级一类点为假时，该入口返回空。此空值不表示该级别没有二类买卖机会。"
    "第 53 课明确小转大可以没有本级一类点而仍有二类点。"
    "无本级一类点时采用何种锚、何时确认以及在何种级别和观察起点上分级，本次不作为唯一完整定义冻结。"
)
FROZEN_QUALIFIED = FROZEN_FROM_2597.replace("`secondStrength?`", "`Chan.Defs.Signal.secondStrength?`", 1)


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
    ap.add_argument("--driver-out", default=str(WORK / "scripts/check_refs.lean"))
    args = ap.parse_args()

    head_sha = git_text("rev-parse", args.head).strip()
    base_sha = args.base or git_text("merge-base", "origin/main", args.head).strip()
    patch_id = subprocess.check_output(
        ["git", "patch-id", "--stable"],
        input=git("diff", base_sha, head_sha),
    ).decode("utf-8").strip().split()[0]

    print(f"BASE={base_sha}")
    print(f"HEAD={head_sha}")
    print(f"PATCH_ID={patch_id}")

    def read_at(ref: str, rel: str) -> bytes:
        return git("show", f"{ref}:{rel}")

    def diff_u0(rel: str) -> str:
        return git_text("diff", "-U0", base_sha, head_sha, "--", rel)

    # 0. Changed paths
    changed = sorted(git_text("diff", "--name-only", base_sha, head_sha).splitlines())
    assert changed == EXPECTED_CHANGED, f"Unexpected changed files: {changed}"
    print(f"[PASS] 0. Changed files exact match ({len(changed)} files): {changed}")

    # 1. Comment-stripped byte checks on Points.lean
    a = read_at(base_sha, LEAN_FILE)
    b = read_at(head_sha, LEAN_FILE)
    sa, sb = strip_comments_raw(a), strip_comments_raw(b)
    na, nb = normalize_blank_and_trailing(sa), normalize_blank_and_trailing(sb)
    print(
        f"[CHECK] 1. {LEAN_FILE}: raw_strip base={len(sa)} head={len(sb)} eq={sa == sb}; "
        f"norm_nonempty base={len(na)} head={len(nb)} eq={na == nb}"
    )
    assert na == nb, f"Normalized non-empty code mismatch in {LEAN_FILE}!"

    # Verify only 3 added docstring lines in Points.lean, 0 deletions
    pts_diff = [l for l in diff_u0(LEAN_FILE).splitlines() if re.match(r"^[+-](?![+-])", l)]
    pts_added = [l[1:] for l in pts_diff if l.startswith("+")]
    pts_removed = [l[1:] for l in pts_diff if l.startswith("-")]
    assert len(pts_added) == 3 and len(pts_removed) == 0, (
        f"Expected +3/-0 in Points.lean, got +{len(pts_added)}/-{len(pts_removed)}"
    )
    assert pts_added[0] == FROZEN_QUALIFIED, f"Frozen wording mismatch!\nGot:  {pts_added[0]}\nWant: {FROZEN_QUALIFIED}"
    print(f"[PASS] 1a. {LEAN_FILE} diff exactly +3/-0 docstring lines; line 1 matches #2597 frozen wording verbatim (with qualified name).")

    # Verify original quote lines in Points.lean are untouched
    base_quotes = [l for l in a.decode("utf-8").splitlines() if re.match(r"^\[[0-9]{3}:[0-9]+\]", l)]
    head_quotes = [l for l in b.decode("utf-8").splitlines() if re.match(r"^\[[0-9]{3}:[0-9]+\]", l)]
    assert base_quotes == head_quotes, "Original quote lines changed in Points.lean!"
    print(f"[PASS] 1b. All {len(head_quotes)} original quote lines in {LEAN_FILE} are byte-for-byte unchanged.")

    # Verify statement-lock.json zero diff
    assert diff_u0("formal_math/statement-lock.json") == "", "statement-lock.json modified!"
    print("[PASS] 1c. formal_math/statement-lock.json zero diff.")

    # 2. Verify all YAML citation quotes match docs/chanlun/text/blog/ canonical lines
    blog_dir = REPO / "docs/chanlun/text/blog"
    blog_files = {}
    for fp in blog_dir.glob("*.md"):
        mm = re.match(r"^(\d{3})-", fp.name)
        if mm:
            blog_files[mm.group(1)] = fp.read_text(encoding="utf-8").splitlines()
    old_yaml = yaml.safe_load(read_at(base_sha, YAML_FILE).decode("utf-8"))
    new_yaml = yaml.safe_load(read_at(head_sha, YAML_FILE).decode("utf-8"))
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
    print(f"[PASS] 2. All {quote_total} YAML citation quotes match docs/chanlun/text/blog/ canonical lines.")

    # 3. YAML structural, 4 status fields, and changed entries check
    assert len(old_yaml) == len(new_yaml) == 46
    changed_ids = []
    added_texts = [(f"{LEAN_FILE}:added#{i+1}", line) for i, line in enumerate(pts_added)]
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
    assert len(raw_yaml_edits) == 2 and all(re.match(r"^[+-]\s+history_revision:", s) for s in raw_yaml_edits)
    print(f"[PASS] 3. formalization.yaml 46 entries; only history_revision changed on {changed_ids}; B-13 & remaining 44 entries untouched; 4 status fields untouched; raw diff 2 lines (+1/-1).")

    # 4. 35/35 HISTORY.md sync on base and head
    for label, ref in (("BASE", base_sha), ("HEAD", head_sha)):
        ym = {v["id"]: v["history_revision"] for v in yaml.safe_load(read_at(ref, YAML_FILE).decode("utf-8")) if v.get("history_revision")}
        hm = dict(re.findall(r"^- \*\*(B-\d+)\*\*（[^）]*）：(.+)$", read_at(ref, HIST_FILE).decode("utf-8"), re.M))
        assert len(ym) == 35 and set(ym) == set(hm), f"{label} count mismatch ym={len(ym)} hm={len(hm)}"
        bad = [k for k in ym if norm_md(ym[k]) != norm_md(hm[k])]
        assert not bad, f"{label} HISTORY mismatch on {bad}"
        print(f"[PASS] 4. {label} 35/35 history_revision vs HISTORY.md exact match after stripping backticks and bold.")
    raw_hist_edits = [
        s for s in diff_u0(HIST_FILE).splitlines()
        if (s.startswith("+") and not s.startswith("+++")) or (s.startswith("-") and not s.startswith("---"))
    ]
    assert len(raw_hist_edits) == 2, f"Unexpected HISTORY.md diff lines: {len(raw_hist_edits)}"
    print("[PASS] 4b. HISTORY.md raw diff exactly 2 lines (+1/-1 on B-10 only).")

    # 5. Forbidden dashes / banned words / emojis in added/modified spans
    emoji_re = re.compile(r"[\U0001F300-\U0001FAFF\u2600-\u27BF]")
    for loc, txt in added_texts:
        for bad in ("—", "–", "--", "淘汰"):
            assert bad not in txt, f"Disallowed token {bad!r} in {loc}: {txt}"
        assert not emoji_re.search(txt), f"Emoji found in {loc}: {txt}"
        scrubbed = txt.replace("不作为唯一完整定义冻结", "")
        for bad in ("唯一", "完整"):
            assert bad not in scrubbed, f"Disallowed positive {bad!r} in {loc}: {txt}"
    print("[PASS] 5. Zero dashes, zero '淘汰', zero emojis, zero unnegated '唯一'/'完整' in all added/modified spans.")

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
        "Chan.Defs.Signal.Points",
    ]
    short_checks = [
        "-- Short names check in open Chan.Defs.Signal / Chan.Defs.Alt",
        "section ShortChecks",
        "open Chan.Defs.Signal Chan.Defs.Alt",
        "#check @secondStrength?",
        "#check @isSecondBuy",
        "#check @isSecondSell",
        "#check @firstPoint",
        "#check @SecondStrength",
        "#check @Dir.up",
        "#check @Dir.down",
        "end ShortChecks",
    ]
    driver = [f"import {m}" for m in imports] + ["", "-- Auto-generated #check driver for all fully qualified names in added/modified text"]
    for n in decls:
        driver.append(f"#check @{n}")
    driver.append("")
    driver.extend(short_checks)

    out_path = pathlib.Path(args.driver_out)
    out_path.write_text("\n".join(driver) + "\n", encoding="utf-8")
    print(f"[PASS] 6. Extracted {len(decls)} distinct fully qualified declarations (+ {len(mods)} module-only refs, + 7 short checks) -> {out_path}")
    for d in decls:
        print("  DECL:", d)
    if mods:
        print("  MODS:", mods)


if __name__ == "__main__":
    main()
