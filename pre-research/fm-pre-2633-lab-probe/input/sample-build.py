#!/usr/bin/env python3
import re
import shutil
from pathlib import Path

import build as b

src = b.root / "sample/pre-research/fm-pre-2493-units"
work = b.lab / "sample"
assert (b.lab / ".lake/build/lib/lean/ChanLab.olean").is_file()
shutil.copytree(src / "Explore", work)
shutil.copyfile(src / "AuditAxioms.lean", work / "AuditAxioms.lean")
with (b.lab / "lakefile.toml").open("a") as out:
    out.write("""
[[lean_lib]]
name = "ChanLabSample"
srcDir = "sample"
roots = ["ChanExplore.Units2493", "AuditAxioms"]
globs = ["ChanExplore.Units2493.+", "AuditAxioms"]
""")
with (b.logs / "sample-count.log").open("w") as out:
    for path in sorted(work.rglob("*.lean")):
        rel = path.relative_to(work)
        original = src / "Explore" / rel if rel.parent != Path(".") else src / rel
        assert original.read_bytes() == path.read_bytes(), rel
        text = path.read_text()
        normal = len(re.findall(r"^\s*(?:@\[[^\n]*\]\s*)?(?:(?:private|protected|public)\s+)?(?:theorem|lemma)\s+", text, flags=re.M))
        private = len(re.findall(r"^\s*(?:@\[[^\n]*\]\s*)?private\s+(?:theorem|lemma)\s+", text, flags=re.M))
        examples = len(re.findall(r"^\s*example\s", text, flags=re.M))
        print(f"{rel}: {normal} theorems ({normal-private} public, {private} private), {examples} examples, bytes identical", file=out)
b.run("sample-lake", b.lab, b.lake, "build", "--wfail", "ChanLabSample")
for path in sorted(work.rglob("*.lean")):
    b.run("sample-" + path.stem, b.lab, b.lake, "env", b.lean, "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
          "-Dlinter.unusedVariables=true", "-DwarningAsError=true", "--root=sample", str(path), timeout=180)

# 原文两行，放在只导入主干的对照文件，分离上游研究模块失败与主干构造器变化。
shape = work / "ChanExplore/Units2493/ShapeAndRelation.lean"
lines = shape.read_text().splitlines()
where = next(i for i, line in enumerate(lines) if line.startswith("def mkSeg "))
probe = b.lab / "SegSignatureProbe.lean"
probe.write_text("import Chan.Defs.Alt.Zigzag\n\nopen Chan.Defs Chan.Defs.Alt\n\n" +
                 "\n".join(lines[where:where+2]) + "\n")
b.run("sample-seg-signature", b.lab, b.lake, "env", b.lean, str(probe), timeout=180)
