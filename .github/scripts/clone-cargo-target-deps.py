#!/usr/bin/env python3
"""安全克隆 Cargo 第三方依赖产物到独立 target 目录，供并发 cargo check 无锁复用（#1875）。

支持 Cargo 1.100+ Build Dir Layout v2（target/<profile>/build/<crate>/<hash>/{out,fingerprint}/）
以及旧 Layout v1（target/<profile>/{deps,build,.fingerprint}）：
- 严格跳过本仓 `newchan_rust` / `newchan_rust-*` / `libnewchan_rust*`；
- 对只读编译产物（Layout v2 的 `out/`、Layout v1 的 `deps/lib*`）做硬链接（跨设备自动退化拷贝）；
- 对可写元数据与指纹目录（Layout v2 的 `fingerprint/` 及同级状态文件、Layout v1 的 `.fingerprint/`
  与构建脚本状态文件）逐文件独立深拷贝（新 inode），杜绝并发写竞态；
- 任一 `--require-crate` 缺失时清理残留目标目录并以退出码 2 返回，由调用方安全回落串行模式。
"""

from __future__ import annotations

import argparse
import errno
import os
from pathlib import Path
import shutil
import sys


def is_own_entry(name: str) -> bool:
    return (
        name == "newchan_rust"
        or name.startswith("newchan_rust-")
        or name.startswith("libnewchan_rust")
    )


def link_or_copy(src: Path, dst: Path, counts: dict[str, int]) -> None:
    if src.is_symlink():
        dst.symlink_to(os.readlink(src))
        counts["copied"] += 1
        return
    try:
        os.link(src, dst)
        counts["hardlinked"] += 1
    except OSError as exc:
        if exc.errno in (errno.EXDEV, errno.EMLINK, errno.EPERM, errno.EACCES):
            shutil.copy2(src, dst)
            counts["copied"] += 1
        else:
            raise


def copy_tree_independent(src: Path, dst: Path, counts: dict[str, int]) -> None:
    dst.mkdir(parents=True, exist_ok=True)
    for entry in src.iterdir():
        target = dst / entry.name
        if entry.is_symlink():
            target.symlink_to(os.readlink(entry))
            counts["copied"] += 1
        elif entry.is_dir():
            copy_tree_independent(entry, target, counts)
        else:
            shutil.copy2(entry, target)
            counts["copied"] += 1


def hardlink_tree(src: Path, dst: Path, counts: dict[str, int]) -> None:
    dst.mkdir(parents=True, exist_ok=True)
    for entry in src.iterdir():
        target = dst / entry.name
        if entry.is_symlink():
            target.symlink_to(os.readlink(entry))
            counts["copied"] += 1
        elif entry.is_dir():
            hardlink_tree(entry, target, counts)
        else:
            link_or_copy(entry, target, counts)


def has_v2_crate(build_dir: Path, crate: str) -> bool:
    for candidate in {crate, crate.replace("_", "-"), crate.replace("-", "_")}:
        crate_dir = build_dir / candidate
        if not crate_dir.is_dir():
            continue
        for unit in crate_dir.iterdir():
            if unit.is_dir() and (unit / "fingerprint").is_dir():
                return True
    return False


def has_v1_crate(deps_dir: Path, crate: str) -> bool:
    if not deps_dir.is_dir():
        return False
    norm = crate.replace("-", "_")
    prefix = f"lib{norm}-"
    exact = f"lib{norm}."
    for entry in deps_dir.iterdir():
        if entry.name.startswith(prefix) or entry.name.startswith(exact):
            return True
    return False


def clone_v2(src_prof: Path, dst_prof: Path, counts: dict[str, int]) -> None:
    src_build = src_prof / "build"
    dst_build = dst_prof / "build"
    dst_build.mkdir(parents=True, exist_ok=True)
    for crate_dir in src_build.iterdir():
        if is_own_entry(crate_dir.name):
            continue
        if not crate_dir.is_dir():
            continue
        dst_crate = dst_build / crate_dir.name
        dst_crate.mkdir(parents=True, exist_ok=True)
        for unit in crate_dir.iterdir():
            dst_unit = dst_crate / unit.name
            if not unit.is_dir():
                shutil.copy2(unit, dst_unit)
                counts["copied"] += 1
                continue
            dst_unit.mkdir(parents=True, exist_ok=True)
            for item in unit.iterdir():
                dst_item = dst_unit / item.name
                if item.name == "out" and item.is_dir() and not item.is_symlink():
                    hardlink_tree(item, dst_item, counts)
                elif item.is_dir() and not item.is_symlink():
                    copy_tree_independent(item, dst_item, counts)
                elif item.is_symlink():
                    dst_item.symlink_to(os.readlink(item))
                    counts["copied"] += 1
                else:
                    shutil.copy2(item, dst_item)
                    counts["copied"] += 1

    # 混合布局保护：若同时存在 deps/ 或 .fingerprint/，一并安全镜像（排除本仓）。
    src_deps = src_prof / "deps"
    if src_deps.is_dir():
        dst_deps = dst_prof / "deps"
        dst_deps.mkdir(parents=True, exist_ok=True)
        for entry in src_deps.iterdir():
            if not entry.name.startswith("lib") or is_own_entry(entry.name):
                continue
            if entry.is_dir() and not entry.is_symlink():
                hardlink_tree(entry, dst_deps / entry.name, counts)
            else:
                link_or_copy(entry, dst_deps / entry.name, counts)

    src_fp = src_prof / ".fingerprint"
    if src_fp.is_dir():
        dst_fp = dst_prof / ".fingerprint"
        dst_fp.mkdir(parents=True, exist_ok=True)
        for entry in src_fp.iterdir():
            if is_own_entry(entry.name):
                continue
            if entry.is_dir() and not entry.is_symlink():
                copy_tree_independent(entry, dst_fp / entry.name, counts)
            else:
                shutil.copy2(entry, dst_fp / entry.name)
                counts["copied"] += 1


def clone_v1(src_prof: Path, dst_prof: Path, counts: dict[str, int]) -> None:
    src_deps = src_prof / "deps"
    dst_deps = dst_prof / "deps"
    dst_deps.mkdir(parents=True, exist_ok=True)
    for entry in src_deps.iterdir():
        if not entry.name.startswith("lib") or is_own_entry(entry.name):
            continue
        if entry.is_dir() and not entry.is_symlink():
            hardlink_tree(entry, dst_deps / entry.name, counts)
        else:
            link_or_copy(entry, dst_deps / entry.name, counts)

    src_build = src_prof / "build"
    if src_build.is_dir():
        dst_build = dst_prof / "build"
        dst_build.mkdir(parents=True, exist_ok=True)
        for entry in src_build.iterdir():
            if is_own_entry(entry.name):
                continue
            if entry.is_dir() and not entry.is_symlink():
                dst_entry = dst_build / entry.name
                dst_entry.mkdir(parents=True, exist_ok=True)
                for item in entry.iterdir():
                    dst_item = dst_entry / item.name
                    if item.name == "out" and item.is_dir() and not item.is_symlink():
                        hardlink_tree(item, dst_item, counts)
                    elif item.is_dir() and not item.is_symlink():
                        copy_tree_independent(item, dst_item, counts)
                    elif item.is_symlink():
                        dst_item.symlink_to(os.readlink(item))
                        counts["copied"] += 1
                    else:
                        shutil.copy2(item, dst_item)
                        counts["copied"] += 1

    src_fp = src_prof / ".fingerprint"
    dst_fp = dst_prof / ".fingerprint"
    dst_fp.mkdir(parents=True, exist_ok=True)
    for entry in src_fp.iterdir():
        if is_own_entry(entry.name):
            continue
        if entry.is_dir() and not entry.is_symlink():
            copy_tree_independent(entry, dst_fp / entry.name, counts)
        else:
            shutil.copy2(entry, dst_fp / entry.name)
            counts["copied"] += 1


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--src", required=True, type=Path)
    parser.add_argument("--dst", required=True, type=Path)
    parser.add_argument("--profile", default="debug")
    parser.add_argument("--require-crate", action="append", default=[])
    args = parser.parse_args(argv)

    src_prof = args.src / args.profile
    dst_prof = args.dst / args.profile
    required = args.require_crate
    if not required:
        shutil.rmtree(args.dst, ignore_errors=True)
        print("layout=none reason=no_required_crates", file=sys.stderr)
        return 2
    if not src_prof.is_dir():
        shutil.rmtree(args.dst, ignore_errors=True)
        print("layout=none reason=missing_src_profile", file=sys.stderr)
        return 2

    src_build = src_prof / "build"
    src_deps = src_prof / "deps"
    src_fp = src_prof / ".fingerprint"

    mode = None
    if src_build.is_dir() and all(has_v2_crate(src_build, c) for c in required):
        mode = "v2"
    elif src_deps.is_dir() and src_fp.is_dir() and all(has_v1_crate(src_deps, c) for c in required):
        mode = "v1"
    else:
        shutil.rmtree(args.dst, ignore_errors=True)
        print(f"layout=none reason=missing_required_crates required={','.join(required)}", file=sys.stderr)
        return 2

    if args.dst.exists():
        shutil.rmtree(args.dst)
    counts = {"hardlinked": 0, "copied": 0}
    try:
        if mode == "v2":
            clone_v2(src_prof, dst_prof, counts)
        else:
            clone_v1(src_prof, dst_prof, counts)
    except Exception:
        shutil.rmtree(args.dst, ignore_errors=True)
        raise

    print(f"layout={mode} hardlinked={counts['hardlinked']} copied={counts['copied']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
