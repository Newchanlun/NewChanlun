#!/usr/bin/env python3
from pathlib import Path
import sys, json, subprocess
import pandas as pd

root = Path(__file__).resolve().parent.parent
parser_dir = root / "build" / "tmp_work" / "parser"
parser_dir.mkdir(parents=True, exist_ok=True)
repo = "/Users/silencehan/Projects/NewChanlun"
ref = "405fb24662acd41e689149b9f3dd318ab6b2e6e9"

archive_cmd = (
    f'git -C "{repo}" archive "{ref}" '
    'src/newchan/{__init__.py,a_fractal.py,a_stroke.py,a_segment_v0.py,a_segment_v1.py,a_inclusion.py,segment_policy.py} '
    'rust/src/theta_v0/policy_records/{segment-second,second-seq-scan-budget}.json '
    f'| tar -xf - -C "{parser_dir}"'
)
subprocess.run(["bash", "-c", archive_cmd], check=True)

sys.path.insert(0, str((parser_dir / "src").resolve()))
from newchan.a_inclusion import merge_inclusion
from newchan.a_fractal import fractals_from_merged
from newchan.a_stroke import strokes_from_fractals
from newchan.a_segment_v1 import segments_from_strokes_v1

d = json.loads(subprocess.check_output(
    ["git", "-C", repo, "show", f"{ref}:rust/tests/fixtures/issue1605/btc-20170817-20170831.json"]
))
df = pd.DataFrame({k: d[k + "s"] for k in ["open", "high", "low", "close"]})
m, to = merge_inclusion(df)
f = fractals_from_merged(m)
b = strokes_from_fractals(m, f, merged_to_raw=to)
s = [seg for seg in segments_from_strokes_v1(b) if seg.confirmed]
print("bars merged fractals strokes confirmed_segments", len(df), len(m), len(f), len(b), len(s))
print("nonjoined", sum(a.ep1_price != c.ep0_price for a, c in zip(s, s[1:])),
      "nonalternating", sum(a.direction == c.direction for a, c in zip(s, s[1:])))
prices = sorted({p for seg in s for p in [seg.ep0_price, seg.ep1_price, seg.low, seg.high]})
out_file = root / "logs" / "btc-segs.txt"
with out_file.open("w", encoding="utf-8") as out:
    for seg in s:
        print(*(prices.index(p) for p in (seg.ep0_price, seg.ep1_price, seg.low, seg.high)),
              1 if seg.direction == "up" else -1, file=out)
print("WROTE", out_file)
