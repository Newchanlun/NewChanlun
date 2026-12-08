import re
from pathlib import Path

def parse_decls(text: str):
    lines = text.splitlines()
    decls = []
    i = 0
    while i < len(lines):
        m = re.match(r'^(private\s+)?(theorem|def|abbrev|lemma|structure|inductive)\s+([A-Za-z0-9_.\']+)', lines[i])
        if m:
            is_priv = bool(m.group(1))
            kind = m.group(2)
            name = m.group(3)
            start = i
            # find :=
            j = i
            buf = []
            while j < len(lines):
                buf.append(lines[j])
                if ":=" in lines[j]:
                    break
                j += 1
            sig_full = "\n".join(buf)
            sig_part = sig_full.split(":=", 1)[0]
            sig_norm = re.sub(r'\s+', ' ', sig_part).strip()
            # find end of decl (next top-level decl, section comment, or end)
            k = j + 1
            while k < len(lines):
                if re.match(r'^(private\s+)?(theorem|def|abbrev|lemma|structure|inductive|end\b|/-!|/--|public section|@\[expose\])', lines[k]):
                    break
                k += 1
            # trim trailing blank lines
            end_line = k - 1
            while end_line >= start and lines[end_line].strip() == "":
                end_line -= 1
            proof_lines = end_line - j + (1 if ":=" in lines[j] and lines[j].split(":=", 1)[1].strip() not in ("", "by") else 0)
            # More standard: count lines of the proof body (from the `:=` line if inline, or lines after `:= by` / `:=`)
            after_assign = lines[j].split(":=", 1)[1].strip()
            if after_assign in ("by", ""):
                body_lines = end_line - j
            else:
                body_lines = end_line - j + 1
            decls.append({
                "private": is_priv,
                "kind": kind,
                "name": name,
                "sig": sig_norm,
                "start": start + 1,
                "end": end_line + 1,
                "body_lines": body_lines,
                "full_text": "\n".join(lines[start:end_line+1]),
            })
            i = k
        else:
            i += 1
    return decls

frozen_main = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm40a/frozen/Fm40aFrozen.lean").read_text(encoding="utf-8")
actual_main = Path("/tmp/ProxyKernel.lean").read_text(encoding="utf-8")

frozen_wit = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm40a/frozen/Fm40aWitnesses.lean").read_text(encoding="utf-8")
actual_wit = Path("/tmp/ProxyKernelWitnesses.lean").read_text(encoding="utf-8")

def check_pair(label, ftxt, atxt):
    fdecls = [d for d in parse_decls(ftxt) if not d["private"]]
    adecls = [d for d in parse_decls(atxt) if not d["private"]]
    print(f"=== {label}: frozen public={len(fdecls)}, actual public={len(adecls)} ===")
    assert len(fdecls) == len(adecls), f"Count mismatch: {len(fdecls)} vs {len(adecls)}"
    for fd, ad in zip(fdecls, adecls):
        assert fd["kind"] == ad["kind"] and fd["name"] == ad["name"], f"Name/kind mismatch: {fd['name']} vs {ad['name']}"
        assert fd["sig"] == ad["sig"], f"Sig mismatch for {fd['name']}:\n  FROZEN: {fd['sig']}\n  ACTUAL: {ad['sig']}"
        if fd["kind"] == "def":
            assert re.sub(r'\s+', ' ', fd["full_text"]).strip() == re.sub(r'\s+', ' ', ad["full_text"]).strip(), \
                f"Def body mismatch for {fd['name']}"
    print(f"ALL {len(adecls)} PUBLIC DECLARATIONS MATCH EXACTLY!")
    # Check forbidden tokens
    for tok in [r'\baxiom\b', r'\bsorry\b', r'\badmit\b', r'\bnative_decide\b', r'\bunsafe\b',
                r'\bextern\b', r'\bimplemented_by\b', r'\bpartial\b', r'\bset_option\b', r'#eval\b',
                r'^\s*(public\s+)?import\s+Mathlib\s*$']:
        m = re.search(tok, atxt, flags=re.M)
        assert not m, f"FORBIDDEN TOKEN {tok} found in {label}: {m.group(0)}"
    print(f"FORBIDDEN TOKEN SCAN CLEAN for {label}!")
    return adecls

main_decls = check_pair("ProxyKernel.lean", frozen_main, actual_main)
wit_decls = check_pair("ProxyKernelWitnesses.lean", frozen_wit, actual_wit)

print("\n--- Theorem proof line counts ---")
main_thms = [d for d in main_decls if d["kind"] == "theorem"]
for idx, d in enumerate(main_thms, 1):
    print(f"{idx:2d}. {d['name']}: {d['body_lines']} lines (L{d['start']}-L{d['end']})")

print("\n--- Witness proof line counts ---")
wit_thms = [d for d in wit_decls if d["kind"] == "theorem"]
for idx, d in enumerate(wit_thms, 1):
    print(f"{idx:2d}. {d['name']}: {d['body_lines']} lines (L{d['start']}-L{d['end']})")

# Emit axiom check lean file
ax_lines = [
    "import Chan.Proofs.ProxyKernel",
    "import ChanTest.ProxyKernelWitnesses",
    "",
]
for d in main_thms:
    ax_lines.append(f"#print axioms Chan.Proofs.ProxyKernel.{d['name']}")
for d in wit_thms:
    ax_lines.append(f"#print axioms ChanTest.ProxyKernelWitnesses.{d['name']}")
Path("/tmp/check_axioms.lean").write_text("\n".join(ax_lines) + "\n", encoding="utf-8")
print(f"\nWrote /tmp/check_axioms.lean with {len(main_thms) + len(wit_thms)} #print axioms checks.")
