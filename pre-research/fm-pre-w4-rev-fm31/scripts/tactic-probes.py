import re
import subprocess
from pathlib import Path

d = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm31")
src = (d / "Fm31Stmts.lean").read_text()
targets = set("""
fm31_merged_output_append
fm31_merged_countUpTo_causal_one
fm31_raw_settled_hasCenter_causal_one
fm31_raw_settled_kind_causal_one
fm31_raw_settled_extreme_causal_one
fm31_raw_settled_countUpToEnd_causal_one
fm31_merged_center_causal_one
fm31_merged_scan_append_prefix
fm31_raw_settled_fractal_at_rightEnd_causal_one
fm31_raw_settled_scan_append_prefix
""".split())
pattern = re.compile(r"^(?:/-- [^\n]* -/\n)?theorem (\w+)\b([\s\S]*?) := by sorry\n", re.M)
found = {m[1]: m[2] for m in pattern.finditer(src) if m[1] in targets}
assert found.keys() == targets
prefix = pattern.sub("", src).rsplit("\nend\n", 2)[0]
for theorem, signature in found.items():
    for tactic in ("rfl", "decide", "simp", "omega", "grind", "aesop"):
        Path("ProbeFM31.lean").write_text(
            f"{prefix}\nexample{signature} := by\n  {tactic}\nend\nend Chan.Proofs.FractalBasics\n")
        run = subprocess.run(["lean", "ProbeFM31.lean"], text=True, capture_output=True, timeout=30)
        print(f"{theorem} {tactic} exit={run.returncode}")
        print(run.stdout + run.stderr, end="")
