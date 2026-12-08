#!/usr/bin/env python3
import re
from pathlib import Path

import build as b

work = b.lab / "sample"
src = b.root / "sample/pre-research/fm-pre-2493-units"
cfg = b.lab / "lakefile.toml"
old = work / "ChanExplore"
new = work / "ChanLabSample"
assert old.is_dir() and not new.exists()
old.rename(new)
cfg.write_text(cfg.read_text().replace('roots = ["ChanExplore.Units2493", "AuditAxioms"]', 'roots = ["ChanLabSample", "AuditAxioms"]').replace('globs = ["ChanExplore.Units2493.+", "AuditAxioms"]','globs = ["ChanLabSample.+", "AuditAxioms"]'))
rule = re.compile(r"^(import Chan)Explore(?=\.Units2493\.)", re.M)
with (b.logs / "sample-prefix-edits.log").open("w") as record:
    for path in sorted(work.rglob("*.lean")):
        rel = path.relative_to(work)
        original = src / rel if rel.parent == Path(".") else src / "Explore" / "ChanExplore" / Path(*rel.parts[1:])
        text = original.read_text()
        assert text == path.read_text()
        edited, count = rule.subn(r"\1LabSample", text)
        path.write_text(edited)
        print(f"{original.name}: {count} import path substitutions; namespace and non-import text unchanged", file=record)
b.run("sample-prefix-lake", b.lab, b.lake, "build", "--wfail", "ChanLabSample")
for path in sorted(work.rglob("*.lean")):
    b.run("sample-prefix-" + path.stem, b.lab, b.lake, "env", b.lean, "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
          "-Dlinter.unusedVariables=true", "-DwarningAsError=true", "--root=sample", str(path), timeout=180)
