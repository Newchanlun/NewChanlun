from pathlib import Path
import json, re, subprocess
p = Path("probes.log")
part = p.read_text()
lines = Path("Probes.lean").read_text().splitlines()
entries = json.loads(Path("probe-index.json").read_text())
stop = int(re.search(r"Probes.lean:(\d+):\d+: error: maximum number", part)[1])
start = next(a for _, _, a, b in entries if a <= stop <= b)
first = entries[0][2]
lines[first-1:start-1] = [""] * (start-first)
Path("ProbesTail.lean").write_text("\n".join(lines) + "\n")
with Path("probes-tail.log").open("w") as f:
    proc = subprocess.run(["orb","bash","lean.sh","-j1","ProbesTail.lean"], stdout=f, stderr=subprocess.STDOUT)
assert proc.returncode == 1
tail = Path("probes-tail.log").read_text().replace("ProbesTail.lean:", "Probes.lean:")
assert "maximum number of errors" not in tail and "Probes.lean:" in tail
p.write_text(part.split(f"Probes.lean:{stop}:2: error: maximum number")[0] + tail)
