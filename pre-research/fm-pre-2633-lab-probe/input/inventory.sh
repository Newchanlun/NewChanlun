#!/usr/bin/env bash
set -euo pipefail
base=37cb70ab3d02c490e6c244e5d694de530c5bad6b
sample=900487ace94e0f0eb3486660da73c1df6eb0a144
dir=pre-research/fm-pre-2493-units
git ls-tree -r "$sample" -- "$dir/src" | python3 -c '
import subprocess, sys
base, prefix = sys.argv[1:]
expected = {
  "formal_math/" + p.removeprefix(prefix + "/src/"): fields.split()[2]
  for row in sys.stdin if (fields := row.rstrip("\n").split("\t")[0])
  for p in [row.rstrip("\n").split("\t")[1]]
  if p.endswith(".lean")
}
actual = {}
for row in subprocess.check_output(["git", "ls-tree", "-r", base, "formal_math"], text=True).splitlines():
    fields, path = row.split("\t", 1)
    if path in expected:
        actual[path] = fields.split()[2]
for key, blob in expected.items():
    print(("identical" if actual.get(key)==blob else "changed" if key in actual else "absent") + "\t" + key)
print("TOTAL", len(expected))
' "$base" "$dir"
