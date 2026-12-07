import pathlib, re

pack = pathlib.Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w3-sm2-blind-n/PACK.md").read_text(encoding="utf-8")
lean = pathlib.Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w3-sm2-blind-n/repo/formal_math/Chan/Defs/Signal/RhythmTimeline.lean").read_text(encoding="utf-8")

q14 = [l.strip()[2:].strip() for l in pack.splitlines() if l.strip().startswith("> 何谓底部")][0]
q36 = [l.strip()[2:].strip() for l in pack.splitlines() if l.strip().startswith("> 操作其实很简单")][0]

assert f"[108:14] {q14}" in lean, "Missing exact 108:14 quote"
assert f"[108:36] {q36}" in lean, "Missing exact 108:36 quote"
assert lean.startswith("module\n"), "Must start with module"

forbidden = ["axiom", "sorry", "admit", "native_decide", "unsafe", "extern", "implemented_by", "partial", "set_option", "#eval", "import Mathlib", "—"]
for tok in forbidden:
    assert tok not in lean, f"Forbidden token found: {tok}"

defs = re.findall(r"^(?:def|abbrev|inductive|structure|theorem|lemma|class|instance)\s+([^\s(:{]+)", lean, flags=re.M)
print("Public decls:", defs)
assert defs == ["Decomposition.reorigin?", "firstPointAt", "rhythmAnchor?", "rhythmTimeline?"], f"Unexpected decls: {defs}"
print("ALL_CHECKS_PASSED")
