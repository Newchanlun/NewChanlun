#!/usr/bin/env python3
"""Emit exact cargo test target flags for default-feature non-lib targets (bins + integration tests).

Used by CI job `rust-test-default-bins` paired with `rust-test-default` (`cargo test --lib`) so the
union equals `cargo test --all-targets` under default features while compiling bins/tests at -O0.
Fails closed if `default` features are non-empty, if any default-feature example/bench target appears,
or if bins/tests/lib are missing.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path

LIB_KINDS = frozenset({"lib", "rlib", "cdylib", "dylib", "staticlib", "proc-macro"})


def resolve_nonlib_target_args(metadata: dict, package_name: str = "newchan_rust") -> list[str]:
    if not isinstance(metadata, dict):
        raise ValueError(f"cargo metadata root must be an object, found {type(metadata).__name__}")
    all_packages = metadata.get("packages")
    if (
        not isinstance(all_packages, list)
        or len(all_packages) != 1
        or not isinstance(all_packages[0], dict)
        or all_packages[0].get("name") != package_name
    ):
        names = [p.get("name") if isinstance(p, dict) else p for p in all_packages] if isinstance(all_packages, list) else all_packages
        raise ValueError(f"expected single workspace package {package_name!r}, found {names!r}")
    pkg = all_packages[0]
    features = pkg.get("features")
    if not isinstance(features, dict):
        raise ValueError(f"package {package_name!r} metadata missing features table")
    default_features = features.get("default", [])
    if not isinstance(default_features, list) or default_features:
        raise ValueError(
            f"package {package_name!r} has non-empty default features {default_features!r}; "
            "default-nonlib-targets requires default = [] to resolve required-features safely"
        )
    # Cargo enables the `default` feature itself whenever `[features]` defines `default = []`.
    enabled_features = frozenset({"default"}) if "default" in features else frozenset()

    has_testable_lib = False
    bins: list[str] = []
    tests: list[str] = []
    unexpected: list[tuple[str, list[str]]] = []

    targets = pkg.get("targets")
    if not isinstance(targets, list):
        raise ValueError(f"package {package_name!r} metadata missing targets list")

    for target in targets:
        if not isinstance(target, dict):
            raise ValueError(f"package {package_name!r} has malformed target entry: {target!r}")
        name = target.get("name")
        if not isinstance(name, str) or not name:
            raise ValueError(f"target has malformed name: {name!r}")
        raw_kinds = target.get("kind")
        if not isinstance(raw_kinds, list) or not raw_kinds or not all(isinstance(k, str) and k for k in raw_kinds):
            raise ValueError(f"target {name!r} has malformed kind: {raw_kinds!r}")
        is_testable = target.get("test", True)
        if not isinstance(is_testable, bool):
            raise ValueError(f"target {name!r} has malformed test flag: {is_testable!r}")
        req_features = target.get("required-features", [])
        if not isinstance(req_features, list) or not all(isinstance(f, str) and f for f in req_features):
            raise ValueError(f"target {name!r} has malformed required-features: {req_features!r}")
        if not all(feat in enabled_features for feat in req_features):
            continue
        kinds = set(raw_kinds)

        if kinds == {"custom-build"}:
            continue
        if kinds and kinds.issubset(LIB_KINDS):
            if is_testable:
                has_testable_lib = True
            continue
        if kinds == {"bin"}:
            if is_testable:
                bins.append(name)
            continue
        if kinds == {"test"}:
            if is_testable:
                tests.append(name)
            continue
        unexpected.append((name, sorted(kinds)))

    if unexpected:
        raise ValueError(
            f"unexpected default-feature target kinds not covered by --lib + --bins/--test: {unexpected}"
        )
    if not has_testable_lib:
        raise ValueError(f"package {package_name!r} has no testable lib target")
    if not bins:
        raise ValueError(f"package {package_name!r} has no default-feature testable bin targets")
    if not tests:
        raise ValueError(f"package {package_name!r} has no default-feature testable integration test targets")
    if len(tests) != len(set(tests)):
        raise ValueError(f"duplicate integration test target names: {tests}")

    args = ["--bins"]
    for test_name in sorted(tests):
        args.extend(["--test", test_name])
    return args


def load_metadata(metadata_json: Path | None) -> dict:
    if metadata_json is not None:
        return json.loads(metadata_json.read_text(encoding="utf-8"))
    proc = subprocess.run(
        ["cargo", "metadata", "--no-deps", "--format-version", "1"],
        check=True,
        stdout=subprocess.PIPE,
        text=True,
    )
    return json.loads(proc.stdout)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", default="newchan_rust")
    parser.add_argument("--metadata-json", type=Path, default=None)
    args = parser.parse_args(argv)
    try:
        metadata = load_metadata(args.metadata_json)
        target_args = resolve_nonlib_target_args(metadata, package_name=args.package)
    except (ValueError, OSError, json.JSONDecodeError, subprocess.CalledProcessError) as exc:
        print(f"::error title=Default non-lib target resolution failed::{exc}", file=sys.stderr)
        return 1
    sys.stdout.write("".join(f"{arg}\n" for arg in target_args))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
