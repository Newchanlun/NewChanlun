#!/usr/bin/env python3
import json, os, re

REPO = "/var/tmp/fm-pre-w4-closeout-proof-check/repo"
OUT_DIR = "/Volumes/AgentStorage/fm/tmp/fm-pre-w4-closeout-proof-check"

data = json.load(open(os.path.join(OUT_DIR, "extracted_names.json")))

print("=== 1. Self-check table line verification ===")
mismatches = []
for df, info in data["per_draft"].items():
    for fqn, relpath, lineno_s in info["table_entries"]:
        lineno = int(lineno_s)
        full = os.path.join(REPO, relpath)
        if not os.path.exists(full):
            mismatches.append((df, fqn, relpath, lineno, "FILE NOT FOUND"))
            continue
        lines = open(full).read().splitlines()
        if lineno < 1 or lineno > len(lines):
            mismatches.append((df, fqn, relpath, lineno, f"OUT OF RANGE (max {len(lines)})"))
            continue
        short = fqn.split(".")[-1]
        line_text = lines[lineno - 1]
        # Check if short name appears in line_text as declaration
        if short not in line_text:
            mismatches.append((df, fqn, relpath, lineno, f"LINE TEXT: {line_text}"))

if not mismatches:
    print("ALL 207 self-check table file:line entries match short name on exact line!")
else:
    print(f"Found {len(mismatches)} line mismatches:")
    for m in mismatches:
        print(" ", m)

print("\n=== 2. Theorem counts & line counts ===")
files_to_count = [
    "formal_math/Chan/Proofs/CenterBasics.lean",
    "formal_math/ChanTest/CenterBasicsWitnesses.lean",
    "formal_math/Chan/Proofs/CenterBasicsDual.lean",
    "formal_math/Chan/Proofs/KlineBasics.lean",
    "formal_math/ChanTest/KlineBasicsWitnesses.lean",
    "formal_math/Chan/Proofs/KlineBasicsDelay.lean",
    "formal_math/ChanTest/KlineBasicsDelayWitnesses.lean",
    "formal_math/Chan/Proofs/KlineBasicsSettled.lean",
    "formal_math/ChanTest/KlineBasicsSettledWitnesses.lean",
    "formal_math/Chan/Proofs/ProxyKernel.lean",
    "formal_math/ChanTest/ProxyKernelWitnesses.lean",
    "formal_math/Chan/Proofs/ProxyKernelMacd.lean",
    "formal_math/ChanTest/ProxyKernelMacdWitnesses.lean",
    "formal_math/Chan/Proofs/StructImpulseBasics.lean",
    "formal_math/ChanTest/StructImpulseWitnesses.lean",
]
for rel in files_to_count:
    lines = open(os.path.join(REPO, rel)).read().splitlines()
    pub_thm = sum(1 for l in lines if re.match(r"^theorem\s", l))
    priv_thm = sum(1 for l in lines if re.match(r"^private\s+theorem\s", l))
    pub_def = sum(1 for l in lines if re.match(r"^(?:noncomputable\s+)?def\s", l))
    pub_abbr = sum(1 for l in lines if re.match(r"^abbrev\s", l))
    print(f"  {rel}: lines={len(lines)}, pub_theorem={pub_thm}, priv_theorem={priv_thm}, pub_def={pub_def}, pub_abbrev={pub_abbr}")

print("\n=== 3. Chan/Proxy/ top-level declarations vs statement-lock.json ===")
proxy_files = [
    "formal_math/Chan/Proxy/Ema.lean",
    "formal_math/Chan/Proxy/Macd.lean",
    "formal_math/Chan/Proxy/MaArea.lean",
]
lock = json.load(open(os.path.join(REPO, "formal_math/statement-lock.json")))
proxy_lock_keys = [k for k in lock.keys() if k.startswith("Chan.Proxy.")]
print(f"  statement-lock.json total={len(lock)}, Chan.Proxy.* keys={len(proxy_lock_keys)}")
total_proxy_decls = 0
for pf in proxy_files:
    lines = open(os.path.join(REPO, pf)).read().splitlines()
    decls = [l for l in lines if re.match(r"^(?:noncomputable\s+)?(?:def|abbrev|structure|inductive|theorem|class|instance|opaque)\s", l)]
    print(f"  {pf}: {len(decls)} explicit top-level decls")
    total_proxy_decls += len(decls)
print(f"  Total explicit top-level decls in Chan/Proxy/: {total_proxy_decls}")
