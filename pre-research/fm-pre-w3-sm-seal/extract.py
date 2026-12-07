import tarfile
from pathlib import Path
with tarfile.open("baseline.tar.gz") as ar:
    for m in ar:
        rel = Path(*Path(m.name).parts[1:])
        if (rel.parts and rel.parts[0] == "formal_math") or str(rel) in {"scripts/fm_env.sh", "docs/chanlun/text/blog/108-第108课.md"}:
            if m.isfile():
                rel.parent.mkdir(parents=True, exist_ok=True)
                rel.write_bytes(ar.extractfile(m).read())
            elif not m.isdir():
                raise ValueError(rel)
