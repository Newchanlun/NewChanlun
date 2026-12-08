import re
import sys
from pathlib import Path

frozen_path = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm32/frozen/Fm32Frozen.lean")
proof_path = Path("/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-l1-fm32/repo/formal_math/Chan/Proofs/PenBasics.lean")
wit_path = Path("/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-l1-fm32/repo/formal_math/ChanTest/PenBasicsWitnesses.lean")

frozen_text = frozen_path.read_text()
proof_text = proof_path.read_text()
wit_text = wit_path.read_text()

# 1. Extract all frozen defs/abbrevs and theorem headers
def extract_decls(text):
    lines = text.splitlines()
    decls = {}
    order = []
    i = 0
    in_public = False
    public_decls = []
    while i < len(lines):
        line = lines[i]
        if line.strip() in ("@[expose] public section", "public section"):
            in_public = True
            i += 1
            continue
        if line.strip() == "end":
            in_public = False
            i += 1
            continue
        m = re.match(r"^(private\s+)?(theorem|def|abbrev|lemma|structure|inductive)\s+([A-Za-z0-9_']+)", line)
        if m:
            is_priv = bool(m.group(1))
            kind = m.group(2)
            name = m.group(3)
            # capture preceding doc comment if any
            doc = []
            j = i - 1
            while j >= 0 and lines[j].strip() == "":
                j -= 1
            if j >= 0 and lines[j].rstrip().endswith("-/"):
                end_doc = j
                while j >= 0 and not lines[j].lstrip().startswith("/--"):
                    j -= 1
                if j >= 0 and lines[j].lstrip().startswith("/--"):
                    doc = lines[j:end_doc + 1]
            # capture until := by (for theorem) or blank line / next decl (for def/abbrev)
            start_i = i
            header_lines = []
            if kind == "theorem":
                k = i
                while k < len(lines):
                    header_lines.append(lines[k])
                    if ":= by" in lines[k]:
                        break
                    k += 1
                # find end of proof body
                p = k + 1
                while p < len(lines):
                    if lines[p] != "" and not lines[p].startswith(" "):
                        break
                    p += 1
                # trim trailing blank lines from proof body
                body_end = p - 1
                while body_end > k and lines[body_end].strip() == "":
                    body_end -= 1
                proof_len = body_end - k
                if not is_priv and in_public:
                    public_decls.append((kind, name))
                    decls[name] = {
                        "kind": kind,
                        "header": "\n".join(header_lines),
                        "doc": "\n".join(doc),
                        "proof_lines": proof_len,
                        "start_line": start_i + 1,
                    }
                    order.append(name)
                elif not is_priv and not in_public:
                    public_decls.append((f"OUTSIDE:{kind}", name))
                i = p
                continue
            else:
                k = i + 1
                while k < len(lines):
                    if lines[k] == "" or (not lines[k].startswith(" ")):
                        break
                    k += 1
                body_text = "\n".join(lines[i:k])
                if not is_priv and in_public:
                    public_decls.append((kind, name))
                    decls[name] = {
                        "kind": kind,
                        "full": body_text,
                        "doc": "\n".join(doc),
                    }
                    order.append(name)
                elif not is_priv and not in_public:
                    public_decls.append((f"OUTSIDE:{kind}", name))
                i = k
                continue
        i += 1
    return decls, order, public_decls

f_decls, f_order, f_pub = extract_decls(frozen_text)
p_decls, p_order, p_pub = extract_decls(proof_text)

errors = []

# Check public decl sets match exactly
f_set = set(f_order)
p_set = set(p_order)
if f_set != p_set:
    errors.append(f"Public decl mismatch: missing={f_set - p_set}, extra={p_set - f_set}")

outside = [x for x in p_pub if x[0].startswith("OUTSIDE:")]
if outside:
    errors.append(f"Non-private decls outside public section: {outside}")

for name in f_order:
    if name not in p_decls:
        continue
    fd = f_decls[name]
    pd = p_decls[name]
    if fd["kind"] != pd["kind"]:
        errors.append(f"{name}: kind mismatch {fd['kind']} vs {pd['kind']}")
    if fd["doc"] != pd["doc"]:
        errors.append(f"{name}: docstring mismatch!\n  FROZEN: {fd['doc']!r}\n  PROOF:  {pd['doc']!r}")
    if fd["kind"] == "theorem":
        if fd["header"] != pd["header"]:
            errors.append(f"{name}: header mismatch!\n  FROZEN: {fd['header']!r}\n  PROOF:  {pd['header']!r}")
    else:
        if fd["full"] != pd["full"]:
            errors.append(f"{name}: def body mismatch!\n  FROZEN: {fd['full']!r}\n  PROOF:  {pd['full']!r}")

# Check forbidden tokens in proof_text (strip comments first for token check, and also raw check)
forbidden = [
    r"\baxiom\b", r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b",
    r"\bunsafe\b", r"\bextern\b", r"\bimplemented_by\b", r"\bpartial\b",
    r"set_option\s+linter", r"#eval", r"^\s*import\s+Mathlib\s*$",
]
# Remove block comments /-- ... -/ and /- ... -/ and line comments --
clean_lines = []
in_block = False
for idx, line in enumerate(proof_text.splitlines(), 1):
    s = line
    if in_block:
        if "-/" in s:
            s = s.split("-/", 1)[1]
            in_block = False
        else:
            clean_lines.append((idx, ""))
            continue
    while "/-" in s:
        before, after = s.split("/-", 1)
        if "-/" in after:
            s = before + after.split("-/", 1)[1]
        else:
            s = before
            in_block = True
            break
    if "--" in s:
        s = s.split("--", 1)[0]
    clean_lines.append((idx, s))

for pat in forbidden:
    rx = re.compile(pat)
    for idx, s in clean_lines:
        if rx.search(s):
            errors.append(f"Forbidden pattern {pat!r} at line {idx}: {s}")

# Check witnesses count
wit_theorems = re.findall(r"^(?:theorem|example)\s+([A-Za-z0-9_']+)", wit_text, flags=re.M)

print(f"Frozen decls: {len(f_order)} (defs/abbrevs={sum(1 for n in f_order if f_decls[n]['kind']!='theorem')}, theorems={sum(1 for n in f_order if f_decls[n]['kind']=='theorem')})")
print(f"Proof public decls: {len(p_order)}")
print(f"Witness theorems: {len(wit_theorems)}")
print(f"Audit errors: {len(errors)}")
for e in errors:
    print("ERROR:", e)

print("\n--- THEOREM TABLE (in frozen order) ---")
for idx, name in enumerate([n for n in f_order if f_decls[n]["kind"] == "theorem"], 1):
    pd = p_decls.get(name, {})
    print(f"{idx:2d}. {name} | proof_lines={pd.get('proof_lines', -1)} | start_line={pd.get('start_line', -1)}")

sys.exit(1 if errors else 0)
