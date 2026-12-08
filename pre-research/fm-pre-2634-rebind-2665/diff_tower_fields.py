#!/usr/bin/env python3
import json, subprocess

REPO = "/var/tmp/fm-pre-2634-rebind-2665/repo"
NB = "fab255327932ae0df0fc1a72d2d60ed19b86da2b"
NH = "6791ac5798a6eeb72720beafa5fb1c03445d801e"

def load(rev):
    out = subprocess.check_output(["git", "-C", REPO, "show", f"{rev}:formal_lab/ledger.jsonl"]).decode()
    return {json.loads(l)["name"]: json.loads(l) for l in out.splitlines()}

nb, nh = load(NB), load(NH)
changed = {}
for name, r2 in sorted(nh.items()):
    if r2["topic"] != "Tower":
        continue
    r1 = nb[name]
    diffs = {k: (r1[k], r2[k]) for k in r2 if r1[k] != r2[k]}
    if diffs:
        changed[name] = diffs

print(f"tower_rows_changed_vs_new_base={len(changed)}")
for name, diffs in list(changed.items())[:5]:
    print(" ", name, list(diffs.keys()))
keys_summary = {}
for diffs in changed.values():
    for k in diffs:
        keys_summary[k] = keys_summary.get(k, 0) + 1
print("changed_fields_counts:", keys_summary)
