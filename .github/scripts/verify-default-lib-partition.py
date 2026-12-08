#!/usr/bin/env python3
"""核验 rust-test-default（-O0 轻量集）与 rust-test-default-theta-o1（-O1 重尾集）的严格互补覆盖（#1875）。

子命令：
- record-light：核对全集 --list、跳过重尾后的 --list 与实际执行日志逐条一致，并落盘清单供 coverage 汇总；
- record-heavy：核对重尾 --list 与实际执行日志逐条一致，并落盘执行表；
- verify：下载两侧产物后断言「两集不相交」「并集 == 默认 --lib 全集」「实际重尾执行集 == 预期重尾集」「零失败」「两条关键重尾锁均为 ok」。
"""

from __future__ import annotations

import argparse
from pathlib import Path
import re
import sys


RESULT_LINE = re.compile(r"^test (\S+)(?: - should panic)? \.\.\. (ok|FAILED|ignored)\b")
LIST_SUFFIX = ": test"
REQUIRED_HEAVY_LOCKS = (
    "theta_v0::backtest::incremental::tests::a3_oracle_minparts_reentry",
    "theta_v0::parser::inclusion::tests::completeness_matches_full_on_randomized_prefixes",
)


def fail(title: str, detail: str) -> None:
    print(f"::error title={title}::{detail}", file=sys.stderr)
    raise SystemExit(1)


def parse_terse_list(path: Path) -> list[str]:
    names: list[str] = []
    seen: set[str] = set()
    dups: list[str] = []
    for raw in path.read_text(encoding="utf-8").splitlines():
        if not raw.endswith(LIST_SUFFIX):
            continue
        name = raw[: -len(LIST_SUFFIX)]
        if name in seen:
            dups.append(name)
        seen.add(name)
        names.append(name)
    if dups:
        fail("Duplicate listed test names", f"{path}: duplicates={sorted(set(dups))[:5]}")
    if not names:
        fail("Empty test list", f"{path}: parsed 0 ': test' entries")
    return sorted(names)


def parse_executed_log(path: Path) -> dict[str, str]:
    executed: dict[str, str] = {}
    dups: list[str] = []
    for raw in path.read_text(encoding="utf-8", errors="replace").splitlines():
        m = RESULT_LINE.match(raw)
        if not m:
            continue
        name, status = m.group(1), m.group(2)
        if name in executed:
            dups.append(name)
        executed[name] = status
    if dups:
        fail("Duplicate test execution", f"{path}: duplicates={sorted(set(dups))[:5]}")
    if not executed:
        fail("Empty execution log", f"{path}: parsed 0 test result lines")
    return executed


def write_lines(path: Path, lines: list[str]) -> None:
    path.write_text("".join(f"{line}\n" for line in lines), encoding="utf-8")


def read_tsv(path: Path) -> dict[str, str]:
    if not path.is_file():
        fail("Missing coverage artifact", f"{path} does not exist")
    out: dict[str, str] = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line:
            continue
        parts = line.split("\t")
        if len(parts) != 2 or not parts[0] or parts[1] not in ("ok", "ignored", "FAILED"):
            fail("Malformed executed.tsv", f"{path}: bad line {line!r}")
        if parts[0] in out:
            fail("Duplicate key in executed.tsv", f"{path}: {parts[0]}")
        out[parts[0]] = parts[1]
    if not out:
        fail("Empty executed.tsv", f"{path}")
    return out


def cmd_record_light(args: argparse.Namespace) -> int:
    full = parse_terse_list(args.full_list)
    light = parse_terse_list(args.light_list)
    full_set = set(full)
    light_set = set(light)
    if not light_set.issubset(full_set):
        extra = sorted(light_set - full_set)
        fail("Light list not subset of full list", f"extra={extra[:5]}")
    expected_heavy = sorted(full_set - light_set)
    if not expected_heavy:
        fail("Empty expected heavy set", "light list equals full list")
    for req in REQUIRED_HEAVY_LOCKS:
        if req not in expected_heavy:
            fail("Required heavy lock missing from complement", f"missing={req}")

    executed = parse_executed_log(args.run_log)
    missing = sorted(light_set - executed.keys())
    extra = sorted(executed.keys() - light_set)
    failed = sorted(n for n, s in executed.items() if s == "FAILED")
    if missing or extra or failed:
        fail(
            "Light execution mismatch",
            f"missing={missing[:5]} extra={extra[:5]} failed={failed[:5]}",
        )

    out = args.out
    out.mkdir(parents=True, exist_ok=True)
    write_lines(out / "full.txt", full)
    write_lines(out / "expected-heavy.txt", expected_heavy)
    write_lines(out / "executed-light.tsv", [f"{n}\t{s}" for n, s in sorted(executed.items())])
    ok_cnt = sum(s == "ok" for s in executed.values())
    ign_cnt = sum(s == "ignored" for s in executed.values())
    print(
        f"default_light_recorded full={len(full)} light={len(light)} expected_heavy={len(expected_heavy)} "
        f"ok={ok_cnt} ignored={ign_cnt}"
    )
    return 0


def cmd_record_heavy(args: argparse.Namespace) -> int:
    heavy = parse_terse_list(args.heavy_list)
    heavy_set = set(heavy)
    for req in REQUIRED_HEAVY_LOCKS:
        if req not in heavy_set:
            fail("Required heavy lock missing from heavy binary", f"missing={req}")
    executed = parse_executed_log(args.run_log)
    missing = sorted(heavy_set - executed.keys())
    extra = sorted(executed.keys() - heavy_set)
    failed = sorted(n for n, s in executed.items() if s == "FAILED")
    if missing or extra or failed:
        fail(
            "Heavy execution mismatch",
            f"missing={missing[:5]} extra={extra[:5]} failed={failed[:5]}",
        )
    for req in REQUIRED_HEAVY_LOCKS:
        if executed.get(req) != "ok":
            fail("Required heavy lock not ok", f"{req}={executed.get(req)!r}")

    out = args.out
    out.mkdir(parents=True, exist_ok=True)
    write_lines(out / "executed-heavy.tsv", [f"{n}\t{s}" for n, s in sorted(executed.items())])
    ok_cnt = sum(s == "ok" for s in executed.values())
    ign_cnt = sum(s == "ignored" for s in executed.values())
    print(f"default_heavy_recorded heavy={len(heavy)} ok={ok_cnt} ignored={ign_cnt}")
    return 0


def cmd_verify(args: argparse.Namespace) -> int:
    light_dir: Path = args.light_dir
    heavy_dir: Path = args.heavy_dir
    full_path = light_dir / "full.txt"
    expected_heavy_path = light_dir / "expected-heavy.txt"
    if not full_path.is_file() or not expected_heavy_path.is_file():
        fail("Missing light coverage lists", f"light_dir={light_dir}")
    full = full_path.read_text(encoding="utf-8").splitlines()
    expected_heavy = expected_heavy_path.read_text(encoding="utf-8").splitlines()
    if not full or not expected_heavy:
        fail("Empty coverage list", f"full={len(full)} expected_heavy={len(expected_heavy)}")
    full_set = set(full)
    expected_heavy_set = set(expected_heavy)
    if len(full_set) != len(full) or len(expected_heavy_set) != len(expected_heavy):
        fail("Duplicate entries in coverage lists", "full.txt or expected-heavy.txt has duplicates")

    exec_light = read_tsv(light_dir / "executed-light.tsv")
    exec_heavy = read_tsv(heavy_dir / "executed-heavy.tsv")

    overlap = sorted(exec_light.keys() & exec_heavy.keys())
    if overlap:
        fail("Light and heavy executed sets overlap", f"overlap={overlap[:5]}")

    if exec_heavy.keys() != expected_heavy_set:
        missing = sorted(expected_heavy_set - exec_heavy.keys())
        extra = sorted(exec_heavy.keys() - expected_heavy_set)
        fail(
            "Heavy executed set != expected heavy complement",
            f"missing={missing[:5]} extra={extra[:5]}",
        )

    union = exec_light.keys() | exec_heavy.keys()
    if union != full_set:
        missing = sorted(full_set - union)
        extra = sorted(union - full_set)
        fail(
            "Default lib union != full test set",
            f"missing={missing[:5]} extra={extra[:5]}",
        )

    failed = sorted(
        n for d in (exec_light, exec_heavy) for n, s in d.items() if s == "FAILED"
    )
    if failed:
        fail("Default lib coverage saw failed tests", f"failed={failed[:5]}")

    for req in REQUIRED_HEAVY_LOCKS:
        if exec_heavy.get(req) != "ok":
            fail("Required heavy lock not ok in coverage verify", f"{req}={exec_heavy.get(req)!r}")

    ok_cnt = sum(s == "ok" for d in (exec_light, exec_heavy) for s in d.values())
    ign_cnt = sum(s == "ignored" for d in (exec_light, exec_heavy) for s in d.values())
    print(
        f"default_lib_partition_verified full={len(full_set)} light={len(exec_light)} "
        f"heavy={len(exec_heavy)} ok={ok_cnt} ignored={ign_cnt}"
    )
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="cmd", required=True)

    rl = sub.add_parser("record-light")
    rl.add_argument("--full-list", required=True, type=Path)
    rl.add_argument("--light-list", required=True, type=Path)
    rl.add_argument("--run-log", required=True, type=Path)
    rl.add_argument("--out", required=True, type=Path)
    rl.set_defaults(fn=cmd_record_light)

    rh = sub.add_parser("record-heavy")
    rh.add_argument("--heavy-list", required=True, type=Path)
    rh.add_argument("--run-log", required=True, type=Path)
    rh.add_argument("--out", required=True, type=Path)
    rh.set_defaults(fn=cmd_record_heavy)

    vf = sub.add_parser("verify")
    vf.add_argument("--light-dir", required=True, type=Path)
    vf.add_argument("--heavy-dir", required=True, type=Path)
    vf.set_defaults(fn=cmd_verify)

    args = parser.parse_args(argv)
    return args.fn(args)


if __name__ == "__main__":
    raise SystemExit(main())
