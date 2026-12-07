from pathlib import Path
import re

task = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w3-sm-blind-n")
pack = (task / "PACK.md").read_text(encoding="utf-8")
rhythm = (task / "Newchanlun-NewChanlun-e9407b8/formal_math/Chan/Defs/Signal/Rhythm.lean").read_text(encoding="utf-8")

q14 = re.search(r"- `108:14`.*?\n\n  > ([^\n]+)", pack, re.S).group(1)
q36 = re.search(r"- `108:36`.*?\n\n  > ([^\n]+)", pack, re.S).group(1)

found14 = re.findall(r"\[108:14\] ([^\n]+)", rhythm)
found36 = re.findall(r"\[108:36\] ([^\n]+)", rhythm)

assert len(found14) == 4, f"expected 4 occurrences of 108:14, got {len(found14)}"
assert len(found36) == 2, f"expected 2 occurrences of 108:36, got {len(found36)}"
for i, s in enumerate(found14):
    s_clean = s.removesuffix(" -/")
    assert s_clean == q14, f"108:14 mismatch at #{i}:\nGOT: {s_clean}\nEXP: {q14}"
for i, s in enumerate(found36):
    s_clean = s.removesuffix(" -/")
    assert s_clean == q36, f"108:36 mismatch at #{i}:\nGOT: {s_clean}\nEXP: {q36}"

forbidden = [
    "axiom", "sorry", "admit", "native_decide", "unsafe", "extern",
    "implemented_by", "partial", "set_option", "#eval", "import Mathlib", "—"
]
for tok in forbidden:
    assert tok not in rhythm, f"forbidden token found: {tok}"

print("ALL QUOTES EXACT MATCH AND ZERO FORBIDDEN TOKENS")
