#!/usr/bin/env python3
import shutil

import build as b

snapshot = b.root / "variants/yi"
assert not b.lab.exists() and not (b.fm / ".lake").exists()
(snapshot / "formal-lake").rename(b.fm / ".lake")
b.seed.rename(b.fm / ".lake/packages")
(snapshot / "formal_lab").rename(b.lab)
shutil.copyfile(b.root / "input/ChanLab.lean", b.lab / "ChanLab.lean")
assert not (b.lab / ".lake/packages").exists()
(b.lab / "lake-manifest.json").unlink()
shutil.rmtree(b.lab / ".lake")
if b.measure_build("yi-final", b.lab, "ChanLab", no_cache_hook=True) != 0:
    raise SystemExit(1)
shutil.copyfile(b.lab / "lake-manifest.json", b.measure / "yi-final-lake-manifest.json")
if b.measure_build("yi-formal-return", b.fm) != 0:
    raise SystemExit(1)
if b.measure_build("yi-build-with-manifest", b.lab, "ChanLab") != 0:
    raise SystemExit(1)
