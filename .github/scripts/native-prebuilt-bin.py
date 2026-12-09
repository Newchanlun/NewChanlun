#!/usr/bin/env python3
"""Package and verify prebuilt s_structure_session bin artifacts for CI feature-delta shards."""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

RETRY_MARKER = "::warning title=Boat transient cargo error retry::"

FEATURE_CLOSURES = {
    "base": frozenset({"default", "s_session", "s_bin_slim_lib_testonly"}),
    "base-heavy": frozenset({
        "default",
        "s_session",
        "s_bin_slim_lib_testonly",
        "s_lock_subset_testonly",
        "s_s4_lock_subset_testonly",
        "s_session_heavy_subset_testonly",
    }),
    "native": frozenset({
        "default",
        "s_session",
        "s_incremental",
        "s_capture_native_testonly",
        "s_native_delta_subset_testonly",
        "s_bin_slim_lib_testonly",
    }),
    "native-part-a": frozenset({
        "default",
        "s_session",
        "s_incremental",
        "s_capture_native_testonly",
        "s_native_delta_subset_testonly",
        "s_native_delta_part_a_testonly",
        "s_bin_slim_lib_testonly",
    }),
    "native-part-b": frozenset({
        "default",
        "s_session",
        "s_incremental",
        "s_capture_native_testonly",
        "s_native_delta_subset_testonly",
        "s_native_delta_part_b_testonly",
        "s_bin_slim_lib_testonly",
    }),
    "native-heavy": frozenset({
        "default",
        "s_session",
        "s_incremental",
        "s_capture_native_testonly",
        "s_lock_subset_testonly",
        "s_s4_lock_subset_testonly",
        "s_native_delta_subset_testonly",
        "s_native_heavy_subset_testonly",
        "s_bin_slim_lib_testonly",
    }),
    "native-full": frozenset({
        "default",
        "s_session",
        "s_incremental",
        "s_capture_native_testonly",
        "s_bin_slim_lib_testonly",
    }),
    "economic-lib": frozenset({"default", "s_session", "s_economic_slim_lib_testonly"}),
}

PROFILE_SPECS = {
    "native": {
        "schema": "s-native-prebuilt-bin/1",
        "list_file": "bin.feature",
        "env_prefix": "PREBUILT_NATIVE",
        "archive_stem": "s_structure_session",
        "target_name": "s_structure_session",
        "target_src": "src/bin/s_structure_session.rs",
        "allowed_kinds": frozenset({"bin"}),
        "required_any_kind": frozenset({"bin"}),
    },
    "native-part-a": {
        "schema": "s-native-part-a-prebuilt-bin/1",
        "list_file": "bin.feature",
        "env_prefix": "PREBUILT_NATIVE",
        "archive_stem": "s_structure_session",
        "target_name": "s_structure_session",
        "target_src": "src/bin/s_structure_session.rs",
        "allowed_kinds": frozenset({"bin"}),
        "required_any_kind": frozenset({"bin"}),
    },
    "native-part-b": {
        "schema": "s-native-part-b-prebuilt-bin/1",
        "list_file": "bin.feature",
        "env_prefix": "PREBUILT_NATIVE",
        "archive_stem": "s_structure_session",
        "target_name": "s_structure_session",
        "target_src": "src/bin/s_structure_session.rs",
        "allowed_kinds": frozenset({"bin"}),
        "required_any_kind": frozenset({"bin"}),
    },
    "native-heavy": {
        "schema": "s-native-heavy-prebuilt-bin/1",
        "list_file": "bin.heavy",
        "env_prefix": "PREBUILT_NATIVE_HEAVY",
        "archive_stem": "s_structure_session_heavy",
        "target_name": "s_structure_session",
        "target_src": "src/bin/s_structure_session.rs",
        "allowed_kinds": frozenset({"bin"}),
        "required_any_kind": frozenset({"bin"}),
    },
    "native-full": {
        "schema": "s-native-full-prebuilt-bin/1",
        "list_file": "bin.full",
        "env_prefix": "PREBUILT_NATIVE_FULL",
        "archive_stem": "s_structure_session",
        "target_name": "s_structure_session",
        "target_src": "src/bin/s_structure_session.rs",
        "allowed_kinds": frozenset({"bin"}),
        "required_any_kind": frozenset({"bin"}),
    },
    "base": {
        "schema": "s-session-prebuilt-bin/1",
        "list_file": "bin.base",
        "env_prefix": "PREBUILT_BASE",
        "archive_stem": "s_structure_session",
        "target_name": "s_structure_session",
        "target_src": "src/bin/s_structure_session.rs",
        "allowed_kinds": frozenset({"bin"}),
        "required_any_kind": frozenset({"bin"}),
    },
    "base-heavy": {
        "schema": "s-session-heavy-prebuilt-bin/1",
        "list_file": "bin.heavy",
        "env_prefix": "PREBUILT_BASE_HEAVY",
        "archive_stem": "s_structure_session_heavy",
        "target_name": "s_structure_session",
        "target_src": "src/bin/s_structure_session.rs",
        "allowed_kinds": frozenset({"bin"}),
        "required_any_kind": frozenset({"bin"}),
    },
    "economic-lib": {
        "schema": "s-session-lib-prebuilt-bin/1",
        "list_file": "lib.base",
        "env_prefix": "PREBUILT_ECONOMIC_LIB",
        "archive_stem": "newchan_rust_lib",
        "target_name": "newchan_rust",
        "target_src": "src/lib.rs",
        "allowed_kinds": frozenset({"lib", "rlib", "cdylib", "dylib", "staticlib"}),
        "required_any_kind": frozenset({"lib", "rlib"}),
    },
}


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def git_identity(repo: Path) -> tuple[str, str]:
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
    tree = subprocess.check_output(["git", "rev-parse", "HEAD^{tree}"], cwd=repo, text=True).strip()
    subprocess.check_call(["git", "diff", "--quiet", "HEAD", "--"], cwd=repo)
    expected_sha = os.environ.get("GITHUB_SHA", "").strip()
    if expected_sha and head != expected_sha:
        raise ValueError(f"HEAD ({head}) != GITHUB_SHA ({expected_sha})")
    return head, tree


def select_s_session_bin(
    build_log: str,
    rust_dir: Path,
    target_dir: Path,
    profile: str,
) -> dict:
    if profile not in FEATURE_CLOSURES:
        raise ValueError(f"unknown profile: {profile!r}")
    lines = build_log.splitlines()
    retried = [i for i, line in enumerate(lines) if line.startswith(RETRY_MARKER)]
    if retried:
        lines = lines[retried[-1] + 1 :]
    messages = []
    for line in lines:
        try:
            obj = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(obj, dict):
            messages.append(obj)
    finished = [m.get("success") for m in messages if m.get("reason") == "build-finished"]
    if finished != [True]:
        raise ValueError(f"cargo did not uniquely report build-finished success: {finished}")
    artifacts = [
        m
        for m in messages
        if m.get("reason") == "compiler-artifact"
        and m.get("profile", {}).get("test")
        and m.get("executable")
    ]
    if len(artifacts) != 1:
        raise ValueError(f"expected 1 test executable artifact, got {len(artifacts)}")
    art = artifacts[0]
    spec = PROFILE_SPECS[profile]
    meta = art.get("target", {})
    if not isinstance(meta, dict):
        raise ValueError("cargo executable target metadata malformed")
    raw_kinds = meta.get("kind")
    if not isinstance(raw_kinds, list) or not raw_kinds or not all(isinstance(k, str) for k in raw_kinds):
        raise ValueError(f"cargo executable target kind malformed: {raw_kinds!r}")
    kinds = set(raw_kinds)
    expected_src = (rust_dir / spec["target_src"]).resolve()
    expected_manifest = (rust_dir / "Cargo.toml").resolve()
    if (
        meta.get("name") != spec["target_name"]
        or not kinds.issubset(spec["allowed_kinds"])
        or not (kinds & spec["required_any_kind"])
        or Path(meta.get("src_path", "")).resolve() != expected_src
        or Path(art.get("manifest_path", "")).resolve() != expected_manifest
    ):
        raise ValueError("cargo executable target/src_path/manifest_path mismatch")
    features = sorted(set(art.get("features", [])))
    if frozenset(features) != FEATURE_CLOSURES[profile]:
        raise ValueError(
            f"feature closure mismatch for {profile}: got {features}, "
            f"expected {sorted(FEATURE_CLOSURES[profile])}"
        )
    binary = Path(art["executable"]).resolve()
    if (
        not binary.is_relative_to(target_dir.resolve())
        or not binary.is_file()
        or not os.access(binary, os.X_OK)
    ):
        raise ValueError(f"executable missing, non-executable, or outside target_dir: {binary}")
    return {"path": binary, "features": features}


def list_binary_tests(binary: Path, rust_dir: Path) -> list[str]:
    env = dict(os.environ)
    env["LC_ALL"] = "C"
    env["CARGO_MANIFEST_DIR"] = str(rust_dir.resolve())
    proc = subprocess.run(
        [str(binary), "--list"],
        cwd=rust_dir,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise ValueError(f"{binary} --list failed ({proc.returncode}): {proc.stderr.strip()}")
    names = sorted(
        line[: -len(": test")]
        for line in proc.stdout.splitlines()
        if line.endswith(": test")
    )
    if not names:
        raise ValueError(f"{binary} --list returned 0 tests")
    return names


def compress_binary(
    src: Path,
    out_dir: Path,
    force_codec: str | None = None,
    archive_stem: str = "s_structure_session",
) -> tuple[str, str]:
    codec = force_codec or ("zstd" if shutil.which("zstd") else "gzip")
    if codec == "zstd":
        name = f"{archive_stem}.zst"
        dst = out_dir / name
        subprocess.run(
            ["zstd", "-3", "-T0", "-q", "-f", str(src), "-o", str(dst)],
            check=True,
        )
        return name, "zstd"
    if codec == "gzip":
        name = f"{archive_stem}.gz"
        dst = out_dir / name
        with src.open("rb") as fin, gzip.open(dst, "wb", compresslevel=1) as fout:
            shutil.copyfileobj(fin, fout, length=1 << 20)
        return name, "gzip"
    raise ValueError(f"unsupported codec: {codec!r}")


def decompress_binary(archive: Path, codec: str, dst: Path) -> None:
    if codec == "zstd":
        if not shutil.which("zstd"):
            raise ValueError("zstd is required to unpack this artifact but is not installed")
        subprocess.run(
            ["zstd", "-d", "-q", "-f", str(archive), "-o", str(dst)],
            check=True,
        )
        return
    if codec == "gzip":
        with gzip.open(archive, "rb") as fin, dst.open("wb") as fout:
            shutil.copyfileobj(fin, fout, length=1 << 20)
        return
    raise ValueError(f"unsupported codec in metadata: {codec!r}")


def cmd_package_bin(args: argparse.Namespace) -> int:
    profile = args.profile
    spec = PROFILE_SPECS[profile]
    rust_dir = args.rust_dir.resolve()
    repo_dir = rust_dir.parent
    target_dir = (args.target_dir or (rust_dir / "target")).resolve()
    out_dir = args.out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    head, tree = git_identity(repo_dir)
    build_log = args.build_log.read_text(encoding="utf-8")
    selected = select_s_session_bin(build_log, rust_dir, target_dir, profile)
    binary: Path = selected["path"]
    binary_sha = sha256_file(binary)

    names = list_binary_tests(binary, rust_dir)
    list_name = spec["list_file"]
    list_path = out_dir / list_name
    list_path.write_text("\n".join(names) + "\n", encoding="utf-8")
    list_sha = sha256_file(list_path)

    archive_name, codec = compress_binary(
        binary,
        out_dir,
        force_codec=args.codec,
        archive_stem=spec["archive_stem"],
    )
    archive_path = out_dir / archive_name
    archive_sha = sha256_file(archive_path)

    metadata = {
        "schema": spec["schema"],
        "profile": profile,
        "github_sha": head,
        "git_tree": tree,
        "manifest_dir": str(rust_dir),
        "runner_environment": os.environ.get("RUNNER_ENVIRONMENT", ""),
        "features": selected["features"],
        "test_count": len(names),
        "list_file": list_name,
        "list_sha256": list_sha,
        "binary_sha256": binary_sha,
        "archive_name": archive_name,
        "archive_codec": codec,
        "archive_sha256": archive_sha,
    }
    (out_dir / "metadata.json").write_text(
        json.dumps(metadata, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    print(
        f"packaged {profile} bin: tests={len(names)} raw_bytes={binary.stat().st_size} "
        f"archive={archive_name} archive_bytes={archive_path.stat().st_size} "
        f"sha256={binary_sha[:16]}"
    )
    return 0


def cmd_package_list(args: argparse.Namespace) -> int:
    rust_dir = args.rust_dir.resolve()
    repo_dir = rust_dir.parent
    target_dir = (args.target_dir or (rust_dir / "target")).resolve()
    out_dir = args.out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    head, tree = git_identity(repo_dir)
    build_log = args.build_log.read_text(encoding="utf-8")
    selected = select_s_session_bin(build_log, rust_dir, target_dir, "base")
    binary: Path = selected["path"]
    binary_sha = sha256_file(binary)

    names = list_binary_tests(binary, rust_dir)
    list_path = out_dir / "bin.base"
    list_path.write_text("\n".join(names) + "\n", encoding="utf-8")
    list_sha = sha256_file(list_path)

    metadata = {
        "schema": "s-session-base-bin-list/1",
        "profile": "base",
        "github_sha": head,
        "git_tree": tree,
        "features": selected["features"],
        "test_count": len(names),
        "list_file": "bin.base",
        "list_sha256": list_sha,
        "binary_sha256": binary_sha,
    }
    (out_dir / "base-metadata.json").write_text(
        json.dumps(metadata, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    print(f"packaged base list: tests={len(names)} sha256={list_sha[:16]}")
    return 0


def _verify_and_unpack_bin(
    bin_artifact: Path,
    rust_dir: Path,
    out_bin: Path,
    head: str,
    tree: str,
    profile: str = "native",
) -> tuple[dict, str, str, list[str]]:
    if profile not in PROFILE_SPECS:
        raise ValueError(f"unknown profile: {profile!r}")
    spec = PROFILE_SPECS[profile]
    meta_bytes = (bin_artifact / "metadata.json").read_bytes()
    actual_meta_sha = hashlib.sha256(meta_bytes).hexdigest()
    bin_meta = json.loads(meta_bytes.decode("utf-8"))
    if bin_meta.get("schema") != spec["schema"] or bin_meta.get("profile") != profile:
        raise ValueError(
            f"invalid bin metadata schema/profile: {bin_meta.get('schema')}/{bin_meta.get('profile')}"
        )
    if bin_meta.get("list_file") != spec["list_file"]:
        raise ValueError(
            f"invalid bin metadata list_file: {bin_meta.get('list_file')!r} (expected {spec['list_file']!r})"
        )
    if bin_meta.get("github_sha") != head or bin_meta.get("git_tree") != tree:
        raise ValueError(
            f"{profile} artifact git identity mismatch: "
            f"artifact=({bin_meta.get('github_sha')}, {bin_meta.get('git_tree')}) vs checkout=({head}, {tree})"
        )
    if bin_meta.get("runner_environment", "") != os.environ.get("RUNNER_ENVIRONMENT", ""):
        raise ValueError(
            f"runner_environment mismatch: built on {bin_meta.get('runner_environment')!r}, "
            f"runner is {os.environ.get('RUNNER_ENVIRONMENT', '')!r} (re-run all jobs to rebuild on this runner type)"
        )
    if bin_meta.get("manifest_dir") != str(rust_dir):
        raise ValueError(
            f"manifest_dir mismatch: built at {bin_meta.get('manifest_dir')!r}, "
            f"runner at {str(rust_dir)!r}"
        )
    features = bin_meta.get("features")
    if not isinstance(features, list) or frozenset(features) != FEATURE_CLOSURES[profile]:
        raise ValueError(f"{profile} metadata features mismatch: {features!r}")

    list_name = spec["list_file"]
    list_path = bin_artifact / list_name
    list_bytes = list_path.read_bytes()
    if hashlib.sha256(list_bytes).hexdigest() != bin_meta.get("list_sha256"):
        raise ValueError(f"{list_name} sha256 mismatch")
    expected_names = [line for line in list_bytes.decode("utf-8").splitlines() if line]
    if bin_meta.get("test_count") != len(expected_names):
        raise ValueError(
            f"{list_name} test_count mismatch: metadata={bin_meta.get('test_count')} vs list={len(expected_names)}"
        )

    archive_name = bin_meta.get("archive_name")
    if not isinstance(archive_name, str) or "/" in archive_name or "\\" in archive_name or archive_name in ("", ".", ".."):
        raise ValueError(f"invalid archive_name: {archive_name!r}")
    archive_path = bin_artifact / archive_name
    if sha256_file(archive_path) != bin_meta.get("archive_sha256"):
        raise ValueError(f"{archive_name} sha256 mismatch")

    out_bin.parent.mkdir(parents=True, exist_ok=True)
    decompress_binary(archive_path, bin_meta.get("archive_codec", ""), out_bin)
    out_bin.chmod(0o755)

    actual_bin_sha = sha256_file(out_bin)
    if actual_bin_sha != bin_meta.get("binary_sha256"):
        out_bin.unlink(missing_ok=True)
        raise ValueError(
            f"unpacked binary sha256 mismatch: got {actual_bin_sha}, expected {bin_meta.get('binary_sha256')}"
        )
    return bin_meta, actual_bin_sha, actual_meta_sha, expected_names


def cmd_unpack_bin(args: argparse.Namespace) -> int:
    profile = args.profile
    spec = PROFILE_SPECS[profile]
    rust_dir = args.rust_dir.resolve()
    repo_dir = rust_dir.parent
    bin_artifact = args.bin_artifact.resolve()
    out_bin = args.out_bin.resolve()

    head, tree = git_identity(repo_dir)
    bin_meta, actual_bin_sha, actual_meta_sha, expected_names = _verify_and_unpack_bin(
        bin_artifact, rust_dir, out_bin, head, tree, profile=profile
    )
    actual_names = list_binary_tests(out_bin, rust_dir)
    if actual_names != expected_names:
        out_bin.unlink(missing_ok=True)
        raise ValueError(
            f"unpacked binary --list mismatch against {spec['list_file']} "
            f"(actual={len(actual_names)}, expected={len(expected_names)})"
        )
    if bin_meta.get("test_count") != len(actual_names):
        out_bin.unlink(missing_ok=True)
        raise ValueError(
            f"unpacked binary test_count mismatch: metadata={bin_meta.get('test_count')} vs actual={len(actual_names)}"
        )

    if args.write_env is not None:
        prefix = spec["env_prefix"]
        with args.write_env.open("a", encoding="utf-8") as env_file:
            env_file.write(f"{prefix}_BIN={out_bin}\n")
            env_file.write(f"{prefix}_SHA256={actual_bin_sha}\n")
            env_file.write(f"{prefix}_METADATA_SHA256={actual_meta_sha}\n")

    print(
        f"verified prebuilt {profile} bin: sha256={actual_bin_sha[:16]} "
        f"metadata_sha256={actual_meta_sha[:16]} "
        f"manifest_dir={rust_dir} tests={len(actual_names)}"
    )
    return 0


def _load_verified_base_artifact(
    base_artifact: Path,
    rust_dir: Path,
    head: str,
    tree: str,
    verify_parent: Path,
) -> tuple[dict, list[str]]:
    legacy_path = base_artifact / "base-metadata.json"
    unified_path = base_artifact / "metadata.json"
    has_legacy = legacy_path.is_file()
    has_unified = unified_path.is_file()
    if has_legacy and has_unified:
        raise ValueError("ambiguous base artifact: contains both base-metadata.json and metadata.json")
    if has_unified:
        # 统一 base 产物含真实二进制：复用完整解包 + 实时 --list 校验，杜绝 bin.base 与元数据同步篡改。
        verify_parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix=".s-base-verify-", dir=str(verify_parent)) as tmp_dir:
            tmp_base_bin = Path(tmp_dir) / "s_structure_session"
            base_meta, _, _, expected_base_names = _verify_and_unpack_bin(
                base_artifact, rust_dir, tmp_base_bin, head, tree, profile="base"
            )
            actual_base_names = list_binary_tests(tmp_base_bin, rust_dir)
            if actual_base_names != expected_base_names:
                raise ValueError(
                    f"unpacked base binary --list mismatch against bin.base "
                    f"(actual={len(actual_base_names)}, expected={len(expected_base_names)})"
                )
            if base_meta.get("test_count") != len(actual_base_names):
                raise ValueError(
                    f"unpacked base binary test_count mismatch: metadata={base_meta.get('test_count')} vs actual={len(actual_base_names)}"
                )
            return base_meta, actual_base_names
    if not has_legacy:
        raise ValueError("base artifact missing base-metadata.json / metadata.json")

    base_meta = json.loads(legacy_path.read_text(encoding="utf-8"))
    if base_meta.get("schema") != "s-session-base-bin-list/1" or base_meta.get("profile") != "base":
        raise ValueError(f"invalid base metadata schema/profile: {base_meta.get('schema')}/{base_meta.get('profile')}")
    if base_meta.get("list_file") != "bin.base":
        raise ValueError(f"invalid base metadata list_file: {base_meta.get('list_file')!r}")
    if base_meta.get("github_sha") != head or base_meta.get("git_tree") != tree:
        raise ValueError(
            f"base artifact git identity mismatch: "
            f"artifact=({base_meta.get('github_sha')}, {base_meta.get('git_tree')}) vs checkout=({head}, {tree})"
        )
    features = base_meta.get("features")
    if not isinstance(features, list) or frozenset(features) != FEATURE_CLOSURES["base"]:
        raise ValueError(f"base metadata features mismatch: {features!r}")

    base_list = base_artifact / "bin.base"
    base_bytes = base_list.read_bytes()
    if hashlib.sha256(base_bytes).hexdigest() != base_meta.get("list_sha256"):
        raise ValueError("bin.base sha256 mismatch")
    base_names = [line for line in base_bytes.decode("utf-8").splitlines() if line]
    if base_meta.get("test_count") != len(base_names):
        raise ValueError(
            f"bin.base test_count mismatch: metadata={base_meta.get('test_count')} vs list={len(base_names)}"
        )
    return base_meta, base_names


def cmd_unpack_and_verify(args: argparse.Namespace) -> int:
    rust_dir = args.rust_dir.resolve()
    repo_dir = rust_dir.parent
    bin_artifact = args.bin_artifact.resolve()
    base_artifact = args.base_artifact.resolve()
    out_bin = args.out_bin.resolve()

    head, tree = git_identity(repo_dir)
    base_meta, verified_base_names = _load_verified_base_artifact(
        base_artifact, rust_dir, head, tree, out_bin.parent
    )

    profile = getattr(args, "profile", "native")
    spec = PROFILE_SPECS[profile]
    bin_meta, actual_bin_sha, actual_meta_sha, expected_native_names = _verify_and_unpack_bin(
        bin_artifact, rust_dir, out_bin, head, tree, profile=profile
    )
    actual_native_names = list_binary_tests(out_bin, rust_dir)
    if actual_native_names != expected_native_names:
        out_bin.unlink(missing_ok=True)
        raise ValueError(
            f"unpacked native binary --list mismatch against {spec['list_file']} "
            f"(actual={len(actual_native_names)}, expected={len(expected_native_names)})"
        )
    if bin_meta.get("test_count") != len(actual_native_names):
        out_bin.unlink(missing_ok=True)
        raise ValueError(
            f"unpacked native binary test_count mismatch: metadata={bin_meta.get('test_count')} vs actual={len(actual_native_names)}"
        )

    if getattr(args, "write_env", None) is not None:
        prefix = spec["env_prefix"]
        with args.write_env.open("a", encoding="utf-8") as env_file:
            env_file.write(f"{prefix}_BIN={out_bin}\n")
            env_file.write(f"{prefix}_SHA256={actual_bin_sha}\n")
            env_file.write(f"{prefix}_METADATA_SHA256={actual_meta_sha}\n")

    if args.out_base_list is not None:
        out_base_list = args.out_base_list.resolve()
        out_base_list.parent.mkdir(parents=True, exist_ok=True)
        out_base_list.write_text("\n".join(verified_base_names) + "\n", encoding="utf-8")
    if args.out_feature_list is not None:
        out_feature_list = args.out_feature_list.resolve()
        out_feature_list.parent.mkdir(parents=True, exist_ok=True)
        out_feature_list.write_text("\n".join(actual_native_names) + "\n", encoding="utf-8")

    print(
        f"verified prebuilt native bin: sha256={actual_bin_sha[:16]} "
        f"manifest_dir={rust_dir} base_tests={base_meta.get('test_count')} "
        f"feature_tests={bin_meta.get('test_count')}"
    )
    return 0


def _unpack_and_list_verified_bin(
    artifact_dir: Path,
    profile: str,
    rust_dir: Path,
    head: str,
    tree: str,
    unpack_parent: Path,
) -> tuple[dict, str, list[str]]:
    unpack_parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=f".s-{profile}-verify-", dir=str(unpack_parent)) as tmp_dir:
        tmp_bin = Path(tmp_dir) / "s_structure_session"
        meta, actual_bin_sha, _, expected_names = _verify_and_unpack_bin(
            artifact_dir, rust_dir, tmp_bin, head, tree, profile=profile
        )
        actual_names = list_binary_tests(tmp_bin, rust_dir)
        spec = PROFILE_SPECS[profile]
        if actual_names != expected_names:
            raise ValueError(
                f"unpacked {profile} binary --list mismatch against {spec['list_file']} "
                f"(actual={len(actual_names)}, expected={len(expected_names)})"
            )
        if meta.get("test_count") != len(actual_names):
            raise ValueError(
                f"unpacked {profile} binary test_count mismatch: "
                f"metadata={meta.get('test_count')} vs actual={len(actual_names)}"
            )
        if sorted(set(actual_names)) != actual_names:
            raise ValueError(f"unpacked {profile} binary --list is not strictly sorted and unique")
        return meta, actual_bin_sha, actual_names


def cmd_verify_native_delta_coverage(args: argparse.Namespace) -> int:
    rust_dir = args.rust_dir.resolve()
    repo_dir = rust_dir.parent
    unpack_root = args.unpack_root.resolve()
    head, tree = git_identity(repo_dir)

    has_single = args.subset_artifact is not None
    has_heavy = getattr(args, "heavy_artifact", None) is not None
    has_part_a = args.subset_part_a_artifact is not None
    has_part_b = args.subset_part_b_artifact is not None
    modes_selected = sum([has_single, has_heavy, has_part_a or has_part_b])
    if modes_selected != 1:
        raise ValueError(
            "specify exactly one of --subset-artifact, --heavy-artifact, or --subset-part-a-artifact + --subset-part-b-artifact"
        )
    if (has_part_a or has_part_b) and not (has_part_a and has_part_b):
        raise ValueError("specify both --subset-part-a-artifact and --subset-part-b-artifact together")

    _, base_sha, base_names = _unpack_and_list_verified_bin(
        args.base_artifact.resolve(), "base", rust_dir, head, tree, unpack_root
    )
    _, full_sha, full_names = _unpack_and_list_verified_bin(
        args.full_artifact.resolve(), "native-full", rust_dir, head, tree, unpack_root
    )

    base_set = set(base_names)
    full_set = set(full_names)

    removed_in_full = sorted(base_set - full_set)
    if removed_in_full:
        raise ValueError(
            f"s_capture_native_testonly removed {len(removed_in_full)} base tests "
            f"(e.g. {removed_in_full[:5]})"
        )
    full_delta = full_set - base_set
    if not full_delta:
        raise ValueError("empty s_capture_native_testonly delta in full build")

    if has_heavy:
        _, heavy_sha, heavy_names = _unpack_and_list_verified_bin(
            args.heavy_artifact.resolve(), "native-heavy", rust_dir, head, tree, unpack_root
        )
        heavy_set = set(heavy_names)
        extra_in_heavy = sorted(heavy_set - full_set)
        if extra_in_heavy:
            raise ValueError(
                f"s_native_heavy_subset_testonly introduced {len(extra_in_heavy)} tests not in full build "
                f"(e.g. {extra_in_heavy[:5]})"
            )
        heavy_delta = heavy_set - base_set
        if not heavy_delta:
            raise ValueError("empty s_native_heavy_subset_testonly delta")
        print(
            f"verified live native dual-bin coverage: base={len(base_set)}({base_sha[:12]}) "
            f"full={len(full_set)}({full_sha[:12]}) heavy={len(heavy_set)}({heavy_sha[:12]}) "
            f"heavy_delta={len(heavy_delta)} delta={len(full_delta)} removed=0 extra=0"
        )
        return 0

    if has_single:
        _, subset_sha, subset_names = _unpack_and_list_verified_bin(
            args.subset_artifact.resolve(), "native", rust_dir, head, tree, unpack_root
        )
        subset_set = set(subset_names)
        extra_in_subset = sorted(subset_set - full_set)
        if extra_in_subset:
            raise ValueError(
                f"s_native_delta_subset_testonly introduced {len(extra_in_subset)} tests not in full build "
                f"(e.g. {extra_in_subset[:5]})"
            )
        subset_delta = subset_set - base_set
        missing_from_subset = sorted(full_delta - subset_delta)
        if missing_from_subset:
            raise ValueError(
                f"s_native_delta_subset_testonly dropped {len(missing_from_subset)} delta tests "
                f"(e.g. {missing_from_subset[:5]})"
            )
        if subset_delta != full_delta:
            raise ValueError("subset delta set differs from full delta set")

        print(
            f"verified live native delta coverage: base={len(base_set)}({base_sha[:12]}) "
            f"full={len(full_set)}({full_sha[:12]}) subset={len(subset_set)}({subset_sha[:12]}) "
            f"delta={len(full_delta)} removed=0 missing=0 extra=0"
        )
        return 0

    _, part_a_sha, part_a_names = _unpack_and_list_verified_bin(
        args.subset_part_a_artifact.resolve(), "native-part-a", rust_dir, head, tree, unpack_root
    )
    _, part_b_sha, part_b_names = _unpack_and_list_verified_bin(
        args.subset_part_b_artifact.resolve(), "native-part-b", rust_dir, head, tree, unpack_root
    )
    part_a_set = set(part_a_names)
    part_b_set = set(part_b_names)

    extra_a = sorted(part_a_set - full_set)
    if extra_a:
        raise ValueError(
            f"s_native_delta_part_a_testonly introduced {len(extra_a)} tests not in full build "
            f"(e.g. {extra_a[:5]})"
        )
    extra_b = sorted(part_b_set - full_set)
    if extra_b:
        raise ValueError(
            f"s_native_delta_part_b_testonly introduced {len(extra_b)} tests not in full build "
            f"(e.g. {extra_b[:5]})"
        )

    delta_a = part_a_set - base_set
    delta_b = part_b_set - base_set
    if not delta_a:
        raise ValueError("empty s_native_delta_part_a_testonly delta")
    if not delta_b:
        raise ValueError("empty s_native_delta_part_b_testonly delta")

    overlap = sorted(delta_a & delta_b)
    if overlap:
        raise ValueError(
            f"s_native_delta_part_a_testonly and s_native_delta_part_b_testonly overlap on {len(overlap)} delta tests "
            f"(e.g. {overlap[:5]})"
        )
    union_delta = delta_a | delta_b
    missing = sorted(full_delta - union_delta)
    if missing:
        raise ValueError(
            f"2-way native delta subsets dropped {len(missing)} delta tests "
            f"(e.g. {missing[:5]})"
        )
    if union_delta != full_delta:
        raise ValueError("2-way native delta union differs from full delta set")

    print(
        f"verified live native 2-way delta coverage: base={len(base_set)}({base_sha[:12]}) "
        f"full={len(full_set)}({full_sha[:12]}) part_a={len(part_a_set)}({part_a_sha[:12]}) "
        f"part_b={len(part_b_set)}({part_b_sha[:12]}) delta_a={len(delta_a)} delta_b={len(delta_b)} "
        f"delta={len(full_delta)} removed=0 overlap=0 missing=0 extra=0"
    )
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_bin = sub.add_parser("package-bin", help="Package verified s_structure_session test binary")
    p_bin.add_argument("--build-log", type=Path, required=True)
    p_bin.add_argument("--rust-dir", type=Path, default=Path("."))
    p_bin.add_argument("--target-dir", type=Path)
    p_bin.add_argument("--out-dir", type=Path, required=True)
    p_bin.add_argument(
        "--profile",
        choices=("native", "native-part-a", "native-part-b", "native-heavy", "native-full", "base", "base-heavy", "economic-lib"),
        default="native",
    )
    p_bin.add_argument("--codec", choices=("zstd", "gzip"), default=None)
    p_bin.set_defaults(func=cmd_package_bin)

    p_list = sub.add_parser("package-list", help="Package verified base s_session s_structure_session test list")
    p_list.add_argument("--build-log", type=Path, required=True)
    p_list.add_argument("--rust-dir", type=Path, default=Path("."))
    p_list.add_argument("--target-dir", type=Path)
    p_list.add_argument("--out-dir", type=Path, required=True)
    p_list.set_defaults(func=cmd_package_list)

    p_unpack_bin = sub.add_parser("unpack-bin", help="Verify and unpack prebuilt bin artifact (with live --list check)")
    p_unpack_bin.add_argument("--bin-artifact", type=Path, required=True)
    p_unpack_bin.add_argument("--rust-dir", type=Path, default=Path("."))
    p_unpack_bin.add_argument("--out-bin", type=Path, required=True)
    p_unpack_bin.add_argument(
        "--profile",
        choices=("native", "native-part-a", "native-part-b", "native-heavy", "native-full", "base", "base-heavy", "economic-lib"),
        default="native",
    )
    p_unpack_bin.add_argument("--write-env", type=Path, default=None, help="Append verified PREBUILT_* vars to env file")
    p_unpack_bin.set_defaults(func=cmd_unpack_bin)

    p_unpack = sub.add_parser("unpack-and-verify", help="Verify and unpack Native bin + base list artifacts")
    p_unpack.add_argument("--bin-artifact", type=Path, required=True)
    p_unpack.add_argument("--base-artifact", type=Path, required=True)
    p_unpack.add_argument("--rust-dir", type=Path, default=Path("."))
    p_unpack.add_argument("--out-bin", type=Path, required=True)
    p_unpack.add_argument("--profile", choices=("native", "native-part-a", "native-part-b", "native-heavy", "native-full"), default="native")
    p_unpack.add_argument("--write-env", type=Path, default=None, help="Append verified PREBUILT_* vars to env file")
    p_unpack.add_argument("--out-base-list", type=Path, default=None, help="Write verified base test list to this path")
    p_unpack.add_argument("--out-feature-list", type=Path, default=None, help="Write verified native test list to this path")
    p_unpack.set_defaults(func=cmd_unpack_and_verify)

    p_cov = sub.add_parser(
        "verify-native-delta-coverage",
        help="Unpack and live-list base, native subset(s)/heavy, and native-full binaries and verify set equality",
    )
    p_cov.add_argument("--base-artifact", type=Path, required=True)
    p_cov.add_argument("--subset-artifact", type=Path, default=None)
    p_cov.add_argument("--heavy-artifact", type=Path, default=None)
    p_cov.add_argument("--subset-part-a-artifact", type=Path, default=None)
    p_cov.add_argument("--subset-part-b-artifact", type=Path, default=None)
    p_cov.add_argument("--full-artifact", type=Path, required=True)
    p_cov.add_argument("--rust-dir", type=Path, default=Path("."))
    p_cov.add_argument("--unpack-root", type=Path, required=True)
    p_cov.set_defaults(func=cmd_verify_native_delta_coverage)

    args = parser.parse_args(argv)
    try:
        return args.func(args)
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        print(f"::error title=Native prebuilt bin verification failed::{exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
