from pathlib import Path
import shutil, tarfile

base = Path("../fm-pre-w3-sm-seal/baseline.tar.gz")
candidate = Path("formal_math/Chan/Defs/Signal/Rhythm.lean")
blog = "docs/chanlun/text/blog/108-第108课.md"
count = 0
with tarfile.open(base, "r|gz") as ar:
    for m in ar:
        root, *parts = Path(m.name).parts
        # GitHub 归档名给出提交缩写。完整提交取自首轮报告。
        assert root.endswith("-cf482ea"), root
        if not parts:
            continue
        f = Path(*parts)
        if parts[0] != "formal_math" and str(f) not in {"scripts/fm_env.sh", blog}:
            continue
        assert ".." not in parts and not f.is_absolute() and ".lake" not in parts
        if m.isdir():
            continue
        assert m.isfile(), f
        f.parent.mkdir(parents=True, exist_ok=True)
        with f.open("xb") as dst:
            shutil.copyfileobj(ar.extractfile(m), dst)
        count += 1
assert not candidate.exists()
shutil.copyfile("RhythmFused2.lean", candidate)
print(f"基线 {root}，抽取 {count} 个文件；基线无 Rhythm.lean，仅新增送审模块。")
