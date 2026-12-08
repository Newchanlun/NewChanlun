#!/usr/bin/env python3
"""Cross-check sm.py mine objects.tsv bitmaps for the 8 new Break* properties against check_semantics.py."""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import check_semantics as cs

REPO = Path("/var/tmp/fm-pre-2634-verify-2663/repo")
LOCAL_JSON = REPO / "formal_lab" / "tools" / "smallmodel" / "local.json"
OBJECTS_TSV = Path("/var/tmp/fm-pre-2634-verify-2663/mine-out/objects.tsv")


def main():
    cols = json.loads(LOCAL_JSON.read_text(encoding="utf-8"))
    width = len(cols)
    assert width == 86
    new_indices = list(range(78, 86))

    with OBJECTS_TSV.open(encoding="utf-8") as f:
        backing_line = json.loads(f.readline())
        assert len(backing_line) == width
        for idx in new_indices:
            assert backing_line[idx] is True, f"New col {cols[idx]['id']} backed=False in objects.tsv!"

        checked = 0
        mismatches = 0
        for line in f:
            size_s, key_s, masks_s = line.rstrip("\n").split("\t")
            n = int(size_s)
            if n < 4:
                continue
            key = json.loads(key_s)
            masks = [int(x) for x in masks_s.split()]
            segs = cs.build_segs(key)
            for i, mask in enumerate(masks):
                for idx in new_indices:
                    col = cols[idx]
                    hi = col["span"][1]
                    bit = bool(mask & (1 << (width - 1 - idx)))
                    if i + hi <= n:
                        expected = cs.eval_model_a(col["id"], segs, i)
                        checked += 1
                        if bit != expected:
                            mismatches += 1
                            print(f"MISMATCH objects.tsv n={n} key={key} i={i} {col['id']}: tsv={bit} modelA={expected}")
                    else:
                        assert bit is False, f"Out-of-span bit set in objects.tsv: n={n} i={i} {col['id']}"
        print(f"objects.tsv cross-check (len 4..7, 8 new cols): checked={checked} mismatches={mismatches}")
        assert mismatches == 0


if __name__ == "__main__":
    main()
