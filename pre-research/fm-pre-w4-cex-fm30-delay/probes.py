"""替换临时副本的证明体；每种战术只执行一次，不串联。"""
import re
import subprocess
from pathlib import Path

art = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm30-delay")
entries = (
    ("Fm30DelayStmts.lean", r" := by sorry$"),
    ("Fm30DelayWitnesses.lean", r" := by\n  decide \+kernel$"),
)
for tactic in ("rfl", "decide", "simp", "omega", "grind", "aesop"):
    for filename, body in entries:
        src = Path(filename).read_text()
        replaced, count = re.subn(body, f" := by\n  {tactic}", src, flags=re.M)
        assert count == 4
        labels = {}
        for i, line in enumerate(replaced.splitlines(), 1):
            if line.startswith("theorem "):
                name = re.match(r"theorem (\w+)", line)[1]
            if line == f"  {tactic}":
                labels[i] = name
        out = Path(f"Probe{tactic.title()}{filename}")
        out.write_text(replaced)
        print(f"\n战术 {tactic}，输入 {filename}，位置 {labels}", flush=True)
        report = subprocess.run(["bash", str(art / "run.sh"), str(out)], capture_output=True, text=True)
        print(report.stdout + report.stderr, end="", flush=True)
        print(f"退出码 {report.returncode}", flush=True)
