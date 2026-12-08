#!/usr/bin/env python3
import hashlib
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

root = Path("/var/tmp/fm-pre-2633-lab-probe")
repo = root / "repo"
seed = root / "seed"
fm = repo / "formal_math"
lab = repo / "formal_lab"
lake = os.environ["FM_SYSROOT"] + "/bin/lake"
lean = os.environ["FM_SYSROOT"] + "/bin/lean"
logs = root / "logs"
measure = root / "measure"
checksum_cache = {}


def shell(args, **kwargs):
    return subprocess.run(args, text=True, check=True, **kwargs)


def digest(path, st):
    key = (st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns)
    if key not in checksum_cache:
        with path.open("rb") as fh:
            h = hashlib.sha256()
            while block := fh.read(1024 * 1024):
                h.update(block)
        checksum_cache[key] = h.hexdigest()
    return checksum_cache[key]


def inventory(path):
    st = path.lstat()
    fp = (os.readlink(path) if path.is_symlink()
          else "/" if path.is_dir() else digest(path, st))
    yield str(path.relative_to(fm)), (fp, st.st_mtime_ns, st.st_ctime_ns, st.st_size, st.st_mode)
    if path.is_dir() and not path.is_symlink():
        for child in sorted(path.iterdir()):
            yield from inventory(child)


def du(path):
    return int(shell(["du", "-s", "-B1", str(path)], capture_output=True).stdout.split()[0])


def snapshot():
    data = dict(inventory(fm / ".lake"))
    h = hashlib.sha256()
    for name, row in data.items():
        h.update(f"{name}\0{row[0]}\n".encode())
    data.update(inventory(fm / "lake-manifest.json"))
    lake_dir = (fm / ".lake").stat()
    return (data, h.hexdigest(), lake_dir.st_mtime_ns, du(fm / ".lake"), du(lab) if lab.exists() else 0)


def record(tag, before, after):
    with (measure / f"{tag}.diff.log").open("w") as out:
        for word, snap in [("before", before), ("after", after)]:
            files, h, t, fs, ls = snap
            stamp, lm, lc, _, _ = files["lake-manifest.json"]
            print(f"{word} tree_sha256={h} lake_mtime_ns={t} formal_lake_bytes={fs} lab_bytes={ls} manifest_sha256={stamp} manifest_mtime_ns={lm} manifest_ctime_ns={lc}", file=out)
        b, a = before[0], after[0]
        changed = [key for key in sorted(b.keys() | a.keys()) if b.get(key) != a.get(key)]
        print(f"changed={len(changed)} delta_formal_lake_bytes={after[3]-before[3]} delta_lab_bytes={after[4]-before[4]}", file=out)
        for key in changed:
            print(f"{key}: {b.get(key)} ==> {a.get(key)}", file=out)


def run(tag, cwd, *args, timeout=900, no_cache_hook=False):
    env = dict(os.environ)
    env["PATH"] = f'{root}/guard-bin:{env["PATH"]}'
    if no_cache_hook:
        env["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
    env["FM_GUARD_LOG"] = str(logs / f"{tag}.guard.log")
    env["FM_LEAN_CALLS"] = str(logs / f"{tag}.lean.log")
    for key in ("FM_GUARD_LOG", "FM_LEAN_CALLS"):
        Path(env[key]).touch()
    cmd = ["bwrap", "--unshare-net", "--die-with-parent", "--ro-bind", "/", "/",
           "--dev-bind", "/dev", "/dev", "--proc", "/proc",
           "--bind", str(root), str(root), "--ro-bind", lean, env["FM_REAL_LEAN"],
           "--ro-bind", str(root / "input/guard-lean.sh"), lean, "--chdir", str(cwd), *args]
    start = time.monotonic()
    with (logs / f"{tag}.log").open("w") as out:
        print(f"cwd={cwd} no_cache_hook={no_cache_hook} command={args!r}", file=out, flush=True)
        try:
            rc = subprocess.run(cmd, env=env, stdout=out, stderr=subprocess.STDOUT, timeout=timeout).returncode
        except subprocess.TimeoutExpired:
            rc = 124
        print(f"exit={rc} elapsed={time.monotonic()-start:.3f}s", file=out)
    print(f"{tag} exit={rc} elapsed={time.monotonic()-start:.3f}s", flush=True)
    return rc


def fresh(variant):
    assert not (fm / ".lake").exists() and not lab.exists()
    (fm / ".lake").mkdir()
    dest = fm / ".lake/packages"
    seed.rename(dest)
    assert dest.resolve() == dest and (dest / "mathlib").resolve() == dest / "mathlib"
    for link in dest.rglob("*"):
        if link.is_symlink() and not link.resolve().is_relative_to(dest):
            raise RuntimeError(f"dependency symlink leaves task-private package tree: {link}")
    lab.mkdir()
    config = (root / "input/lakefile.toml").read_text()
    if variant != "yi":
        config = re.sub(r"^packagesDir.*\n", "", config, flags=re.M)
    (lab / "lakefile.toml").write_text(config)
    shutil.copyfile(fm / "lean-toolchain", lab / "lean-toolchain")
    shutil.copyfile(root / "input/ChanLab.lean", lab / "ChanLab.lean")
    if variant == "bing":
        (lab / ".lake").mkdir()
        (lab / ".lake/packages").symlink_to("../../formal_math/.lake/packages")


def measure_build(tag, cwd, *args, no_cache_hook=False):
    a = snapshot()
    rc = run(tag, cwd, lake, "build", "--wfail", *args, no_cache_hook=no_cache_hook)
    b = snapshot()
    record(tag, a, b)
    return rc


def case(variant):
    fresh(variant)
    first = run(f"{variant}-formal-first", fm, lake, "build", "--wfail") if variant != "jia" else 0
    if first:
        print(f"{variant}: formal build did not complete; measuring a cold lab build", flush=True)
    rc = measure_build(variant, lab, "ChanLab", no_cache_hook=variant != "jia")
    if (lab / "lake-manifest.json").exists():
        shutil.copyfile(lab / "lake-manifest.json", measure / f"{variant}-lake-manifest.json")
    if variant != "jia" and rc == 0:
        measure_build(f"{variant}-formal-return", fm)
        if variant == "yi":
            measure_build("yi-build-with-manifest", lab, "ChanLab")
    destination = root / "variants" / variant
    destination.mkdir()
    (fm / ".lake/packages").rename(seed)
    (fm / ".lake").rename(destination / "formal-lake")
    lab.rename(destination / "formal_lab")


if __name__ == "__main__":
    for variant in sys.argv[1:] or ["jia", "yi", "bing"]:
        case(variant)
