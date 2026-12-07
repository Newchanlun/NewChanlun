import re
import sys

def extract_decls(path):
    with open(path, encoding="utf-8") as f:
        lines = f.readlines()
    decls = []
    i = 0
    while i < len(lines):
        line = lines[i]
        m = re.match(r"^(?:@\[expose\]\s+)?(theorem|def|abbrev)\s+(\S+)", line)
        if m:
            kind, name = m.group(1), m.group(2)
            start = i
            sig_lines = []
            # Collect until `:=` or blank line (for pattern-match defs)
            while i < len(lines):
                sig_lines.append(lines[i])
                if ":=" in lines[i]:
                    break
                if i + 1 < len(lines) and lines[i + 1].strip() == "":
                    break
                i += 1
            sig_text = "".join(sig_lines)
            if ":=" in sig_text:
                sig_before_assign = sig_text.split(":=", 1)[0]
                after_assign = lines[i].split(":=", 1)[1].strip()
            else:
                sig_before_assign = sig_text
                after_assign = ""
            sig_before_assign = re.sub(r"^@\[expose\]\s+", "", sig_before_assign).strip()
            j = i + 1
            while j < len(lines):
                if lines[j].strip() == "" or re.match(r"^(/--|/-!|theorem |private |def |abbrev |end\b|@\[)", lines[j]):
                    if lines[j].strip() == "":
                        break
                    if not lines[j].startswith(" "):
                        break
                j += 1
            if after_assign == "by" or after_assign == "":
                proof_lines = j - (i + 1)
            else:
                proof_lines = j - i
            decls.append((kind, name, sig_before_assign, start + 1, j, proof_lines))
            i = j
        else:
            i += 1
    return decls

def check_pair(frozen_path, actual_path):
    f_decls = extract_decls(frozen_path)
    a_decls = extract_decls(actual_path)
    print(f"=== {actual_path} ===")
    print(f"Frozen decls: {len(f_decls)}, Actual public decls: {len(a_decls)}")
    assert len(f_decls) == len(a_decls), f"Count mismatch: {len(f_decls)} vs {len(a_decls)}"
    for (fk, fn, fsig, _, _, _), (ak, an, asig, astart, aend, plines) in zip(f_decls, a_decls):
        assert fk == ak, f"Kind mismatch for {fn}: {fk} vs {ak}"
        assert fn == an, f"Name mismatch: {fn} vs {an}"
        assert fsig == asig, f"Signature mismatch for {fn}:\n  FROZEN: {fsig!r}\n  ACTUAL: {asig!r}"
        if ak == "theorem":
            print(f"  OK {an}: lines {astart}-{aend}, proof_lines={plines}")
        else:
            print(f"  OK [{ak}] {an}: lines {astart}-{aend}")

    with open(actual_path, encoding="utf-8") as f:
        text = f.read()
    banned_code = ["axiom", "sorry", "admit", "native_decide", "unsafe", "extern",
                   "implemented_by", "partial", "set_option", "#eval", "import Mathlib\n"]
    for b in banned_code:
        if re.search(r"\b" + re.escape(b.strip()) + r"\b", text) if b.strip().isalpha() else (b in text):
            print(f"  FAIL banned code token found: {b!r}")
            sys.exit(1)
    banned_doc = ["全部", "均", "仅当", "最小", "主干已有", "本 PR", "——", "—"]
    for b in banned_doc:
        if b in text:
            print(f"  FAIL banned doc word found: {b!r}")
            sys.exit(1)
    print("  All signature, banned-code, and banned-doc checks PASSED!")

check_pair(
    "/Volumes/AgentStorage/fm/tmp/fm-pre-w3-l0-fm12/Fm12Stmts.lean",
    "/Volumes/AgentStorage/fm/work/w3-fm12-proof/formal_math/Chan/Proofs/OrderIntervals.lean",
)
check_pair(
    "/Volumes/AgentStorage/fm/tmp/fm-pre-w3-l0-fm12/Fm12Witnesses.lean",
    "/Volumes/AgentStorage/fm/work/w3-fm12-proof/formal_math/ChanTest/OrderIntervalsWitnesses.lean",
)
