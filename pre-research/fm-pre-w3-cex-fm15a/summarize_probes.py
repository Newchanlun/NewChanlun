from pathlib import Path
import re, json
task = Path(__file__).resolve().parent
log = (task / "probes.log").read_text()
lookup = json.loads((task / "probe-index.json").read_text())
fails = set()
for s in log.splitlines():
    m = re.match(r".*?Probes\.lean:(\d+):\d+: error", s)
    if m:
        hits = [(n, t) for n, t, a, b in lookup if a <= int(m[1]) <= b]
        if len(hits) != 1:
            raise ValueError(s)
        fails.add(hits[0])
    elif re.match(r".*(?:error:|error\().*", s) and not s.startswith(" "):
        raise ValueError(s)
out = {}
for n, t, a, b in lookup:
    out.setdefault(n, [])
    if (n, t) not in fails:
        out[n].append(t)
assert len(out) == 18
assert len(fails) > 0
(task / "probe-results.json").write_text(json.dumps(out, indent=2) + "\n")
print(out)
