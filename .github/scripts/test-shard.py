#!/usr/bin/env python3
"""#1588 ci-time：把一个 cargo test 目标按测试名切成 N 片并行跑，且机械保证「各片并集 == 全集」。

用法（在 rust/ 下）：
  test-shard.py run --index I --count N --weights W --out DIR [--skip PAT ...] -- <cargo test 参数>
  test-shard.py verify --count N DIR...

run：
  1. `cargo test <参数> -- --list [--skip PAT ...]` 动态列出全集（不维护静态清单，新增测试自动入片）；
  2. 按权重做 LPT（最长处理时间优先）分片：权重降序逐个放进当前总权重最小的片，平局取编号小者；
     权重表外的测试取表内中位数。分片是全集的纯函数，各片独立重算结果一致；
  3. 当场断言分片两两不交、并集 == 全集，否则不跑直接失败；
  4. `cargo test <参数> -- --exact <本片测试名...>` 执行本片；
  5. 从 libtest 输出逐行收「test X ... ok|ignored|FAILED」，断言实际执行集 == 本片分配集。
  DIR 下落 all.txt（全集）、assigned.txt（本片）、executed.tsv（名\t结果），供 verify 汇总。

verify：读 N 片的产物，断言全集各片一致、分配两两不交且并集 == 全集、各片执行集 == 分配集，
  并汇总 ok/ignored/FAILED 计数（与拆分前单步的 "test result:" 对拍用）。
  --require MIN:FILTER（可重复）：FILTER 按 cargo test 过滤器的子串语义匹配全集测试名，
  要求命中数 >= MIN、其中 ok 数 >= MIN、且命中者无 ignored/FAILED。动态全集会随 cfg 收缩或
  #[ignore] 同步变化，集合等式拦不住整组消失；具名锁的下限只能这样钉住（#1527 42S B1）。

权重只影响各片耗时是否均衡，不影响覆盖：任何权重表（含空表、过期表）下并集 == 全集都成立。
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import statistics
import subprocess
import sys
import threading
from pathlib import Path

RESULT_LINE = re.compile(r"^test (\S+) \.\.\. (ok|FAILED|ignored)\b")
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
LIST_SUFFIX = ": test"
HEAD_START_MIN_WEIGHT = 10.0


def fail(title: str, message: str) -> None:
    print(f"::error title={title}::{message}", file=sys.stderr)
    sys.exit(1)


def load_weights(path: Path) -> dict[str, float]:
    weights: dict[str, float] = {}
    for raw in path.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        seconds, name = line.split("\t", 1)
        weights[name] = float(seconds)
    return weights


def partition(names: list[str], weights: dict[str, float], count: int) -> list[list[str]]:
    if count < 1:
        raise ValueError(f"shard count must be >= 1, got {count}")
    known = [weights[n] for n in names if n in weights]
    default = statistics.median(known) if known else 1.0

    def weight(name: str) -> float:
        return weights.get(name, default)

    shards: list[list[str]] = [[] for _ in range(count)]
    loads = [0.0] * count
    for name in sorted(set(names), key=lambda n: (-weight(n), n)):
        target = min(range(count), key=lambda i: (loads[i], i))
        shards[target].append(name)
        loads[target] += weight(name)
    return [sorted(s) for s in shards]


def pick_head_test(mine: list[str], weights: dict[str, float], min_weight: float) -> str | None:
    if len(mine) <= 1:
        return None
    best = min(mine, key=lambda name: (-weights.get(name, 0.0), name))
    return best if weights.get(best, 0.0) >= min_weight else None


def parse_test_threads(env: dict[str, str] | None) -> int:
    raw = (env if env is not None else os.environ).get("RUST_TEST_THREADS", "").strip()
    if raw.isdigit():
        val = int(raw)
        if val >= 1:
            return val
    return 1


def check_partition(names: list[str], shards: list[list[str]]) -> None:
    seen: dict[str, int] = {}
    for index, shard in enumerate(shards):
        for name in shard:
            if name in seen:
                fail("Shard overlap", f"{name} assigned to shards {seen[name]} and {index}")
            seen[name] = index
    full = set(names)
    missing = sorted(full - seen.keys())
    extra = sorted(seen.keys() - full)
    if missing or extra:
        fail(
            "Shard union != full set",
            f"missing={len(missing)} {missing[:5]} extra={len(extra)} {extra[:5]}",
        )


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_binary_sha256(binary: Path, expected: str, stage: str) -> None:
    if not binary.is_file() or not os.access(binary, os.X_OK):
        fail("Prebuilt binary invalid", f"{stage}: missing or non-executable binary: {binary}")
    actual = sha256_file(binary)
    if actual != expected:
        fail(
            "Prebuilt binary sha256 mismatch",
            f"{stage}: expected={expected} actual={actual} path={binary}",
        )


def list_tests(
    cargo_args: list[str],
    skips: list[str],
    prebuilt_bin: Path | None = None,
    prebuilt_env: dict[str, str] | None = None,
    filters: list[str] | None = None,
) -> list[str]:
    libtest = [*(filters or []), "--list"]
    for pattern in skips:
        libtest += ["--skip", pattern]
    if prebuilt_bin is not None:
        cmd = [str(prebuilt_bin), *libtest]
    else:
        cmd = ["cargo", "test", *cargo_args, "--", *libtest]
    out = subprocess.run(
        cmd,
        check=True,
        stdout=subprocess.PIPE,
        text=True,
        env=prebuilt_env,
    ).stdout
    names = sorted({line[: -len(LIST_SUFFIX)] for line in out.splitlines() if line.endswith(LIST_SUFFIX)})
    if not names:
        fail("Empty test list", "test --list returned no tests; nothing would be executed")
    return names


def write_lines(path: Path, lines: list[str]) -> None:
    path.write_text("".join(f"{line}\n" for line in lines), encoding="utf-8")


def cmd_run(args: argparse.Namespace) -> int:
    if not 0 <= args.index < args.count:
        fail("Invalid shard index", f"index={args.index} count={args.count}")
    for flt in args.filter:
        if not flt or flt.startswith("-"):
            fail("Invalid filter", f"--filter expects a non-empty test filter without leading '-', got {flt!r}")
    prebuilt_bin: Path | None = None
    expected_sha: str | None = None
    prebuilt_env: dict[str, str] | None = None
    if args.prebuilt_bin is not None or args.expected_binary_sha256 is not None:
        if args.prebuilt_bin is None or args.expected_binary_sha256 is None:
            fail(
                "Incomplete prebuilt configuration",
                "--prebuilt-bin and --expected-binary-sha256 must be provided together",
            )
        if args.cargo_args:
            fail(
                "Conflicting prebuilt and cargo arguments",
                f"--prebuilt-bin cannot be combined with cargo_args: {args.cargo_args!r}",
            )
        expected_sha = args.expected_binary_sha256.strip()
        if not SHA256_RE.fullmatch(expected_sha):
            fail(
                "Invalid expected binary sha256",
                f"expected 64 lowercase hex chars, got {args.expected_binary_sha256!r}",
            )
        prebuilt_bin = Path(args.prebuilt_bin).resolve()
        prebuilt_env = dict(os.environ)
        prebuilt_env["CARGO_MANIFEST_DIR"] = str(Path.cwd().resolve())
        verify_binary_sha256(prebuilt_bin, expected_sha, "before --list")

    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    names = list_tests(
        args.cargo_args,
        args.skip,
        prebuilt_bin=prebuilt_bin,
        prebuilt_env=prebuilt_env,
        filters=args.filter,
    )
    weights = load_weights(Path(args.weights))
    shards = partition(names, weights, args.count)
    check_partition(names, shards)
    mine = shards[args.index]
    write_lines(out / "all.txt", names)
    write_lines(out / "assigned.txt", mine)
    sizes = " ".join(str(len(s)) for s in shards)
    print(f"shard_plan index={args.index} count={args.count} total={len(names)} sizes={sizes}", flush=True)
    if not mine:
        fail("Empty shard", f"shard {args.index}/{args.count} has no tests; lower the shard count")

    executed: dict[str, str] = {}
    duplicates: list[str] = []
    threads = parse_test_threads(prebuilt_env)
    head = (
        pick_head_test(mine, weights, HEAD_START_MIN_WEIGHT)
        if prebuilt_bin is not None and threads >= 2
        else None
    )
    if prebuilt_bin is not None:
        assert expected_sha is not None
        verify_binary_sha256(prebuilt_bin, expected_sha, "before --exact")

    if head is not None:
        assert prebuilt_bin is not None and prebuilt_env is not None
        rest = [name for name in mine if name != head]
        if len(rest) != len(mine) - 1:
            fail("Head-start partition mismatch", f"head={head} mine={len(mine)} rest={len(rest)}")
        print(
            f"shard_head_start index={args.index} head={head} weight={weights[head]:.2f} threads=1+{threads - 1}",
            flush=True,
        )
        head_env = dict(prebuilt_env, RUST_TEST_THREADS="1")
        rest_env = dict(prebuilt_env, RUST_TEST_THREADS=str(threads - 1))
        proc_head = subprocess.Popen(
            [str(prebuilt_bin), "--exact", head],
            stdout=subprocess.PIPE,
            text=True,
            bufsize=1,
            env=head_env,
        )
        proc_rest = subprocess.Popen(
            [str(prebuilt_bin), "--exact", *rest],
            stdout=subprocess.PIPE,
            text=True,
            bufsize=1,
            env=rest_env,
        )
        io_lock = threading.Lock()

        def _drain(proc: subprocess.Popen[str]) -> None:
            assert proc.stdout is not None
            for line in proc.stdout:
                with io_lock:
                    sys.stdout.write(line)
                    sys.stdout.flush()
                    match = RESULT_LINE.match(line)
                    if match:
                        name, result = match.group(1), match.group(2)
                        if name in executed:
                            duplicates.append(name)
                        executed[name] = result

        t_head = threading.Thread(target=_drain, args=(proc_head,))
        t_rest = threading.Thread(target=_drain, args=(proc_rest,))
        t_head.start()
        t_rest.start()
        rc_head = proc_head.wait()
        rc_rest = proc_rest.wait()
        t_head.join()
        t_rest.join()
        if duplicates:
            fail("Duplicate test execution", f"duplicates={sorted(set(duplicates))[:5]}")
        status = rc_head if rc_head != 0 else rc_rest
    else:
        if prebuilt_bin is not None:
            exec_cmd = [str(prebuilt_bin), "--exact", *mine]
        else:
            exec_cmd = ["cargo", "test", *args.cargo_args, "--", "--exact", *mine]

        proc = subprocess.Popen(
            exec_cmd,
            stdout=subprocess.PIPE,
            text=True,
            bufsize=1,
            env=prebuilt_env,
        )
        assert proc.stdout is not None
        for line in proc.stdout:
            # 逐行刷出：日志时间戳是事后定位慢测试的唯一依据，缓冲会把它们挤到一起。
            sys.stdout.write(line)
            sys.stdout.flush()
            match = RESULT_LINE.match(line)
            if match:
                executed[match.group(1)] = match.group(2)
        status = proc.wait()
    if prebuilt_bin is not None:
        assert expected_sha is not None
        verify_binary_sha256(prebuilt_bin, expected_sha, "after --exact")
    write_lines(out / "executed.tsv", [f"{n}\t{r}" for n, r in sorted(executed.items())])

    assigned = set(mine)
    missing = sorted(assigned - executed.keys())
    extra = sorted(executed.keys() - assigned)
    print(
        f"shard_result index={args.index} assigned={len(assigned)} executed={len(executed)} "
        f"missing={len(missing)} extra={len(extra)} cargo_status={status}"
    )
    if status != 0:
        return status
    if missing or extra:
        fail("Shard executed != assigned", f"missing={missing[:5]} extra={extra[:5]}")
    return 0


def parse_requirement(raw: str) -> tuple[int, str]:
    minimum, sep, pattern = raw.partition(":")
    if not sep or not pattern or not minimum.isdigit() or int(minimum) < 1:
        fail("Invalid requirement", f"--require expects MIN:FILTER with MIN >= 1, got {raw!r}")
    return int(minimum), pattern


def check_requirements(requirements: list[tuple[int, str]], executed: dict[str, str]) -> None:
    for minimum, pattern in requirements:
        matched = {name: result for name, result in executed.items() if pattern in name}
        ok = sum(result == "ok" for result in matched.values())
        not_ok = sorted(name for name, result in matched.items() if result != "ok")
        print(f"require filter={pattern} min={minimum} matched={len(matched)} ok={ok} not_ok={len(not_ok)}")
        if len(matched) < minimum or ok < minimum or not_ok:
            fail(
                "Required tests missing",
                f"filter={pattern} min={minimum} matched={len(matched)} ok={ok} not_ok={not_ok[:5]}",
            )


def cmd_verify(args: argparse.Namespace) -> int:
    requirements = [parse_requirement(raw) for raw in args.require]
    dirs = [Path(d) for d in args.dirs]
    if len(dirs) != args.count:
        fail("Shard artifacts missing", f"expected {args.count} shard dirs, got {len(dirs)}")
    full_lists = [(d / "all.txt").read_text(encoding="utf-8").splitlines() for d in dirs]
    if any(lst != full_lists[0] for lst in full_lists):
        fail("Shard full lists differ", "shards listed different test sets; plans are not comparable")
    names = full_lists[0]
    shards = [(d / "assigned.txt").read_text(encoding="utf-8").splitlines() for d in dirs]
    check_partition(names, shards)
    totals: dict[str, int] = {"ok": 0, "ignored": 0, "FAILED": 0}
    union: dict[str, str] = {}
    for d, shard in zip(dirs, shards):
        executed_path = d / "executed.tsv"
        # run 在 cargo 结束后才落 executed.tsv；缺它说明该片中途被杀（超时、OOM 等），没有执行记录。
        if not executed_path.is_file():
            fail("Shard executed.tsv missing", f"{d}: no execution record; the shard did not finish")
        rows = [line.split("\t") for line in executed_path.read_text(encoding="utf-8").splitlines()]
        executed = {name: result for name, result in rows}
        if set(executed) != set(shard):
            fail("Shard executed != assigned", f"{d}: assigned={len(shard)} executed={len(executed)}")
        for result in executed.values():
            totals[result] += 1
        union.update(executed)
        print(f"shard_dir={d} assigned={len(shard)} executed={len(executed)}")
    print(
        f"shard_union total={len(names)} ok={totals['ok']} ignored={totals['ignored']} "
        f"failed={totals['FAILED']}"
    )
    check_requirements(requirements, union)
    return 0


def cmd_plan(args: argparse.Namespace) -> int:
    if args.count < 1 or not 0 <= args.index < args.count:
        fail("Invalid shard index", f"index={args.index} count={args.count}")
    raw_names = [line for line in sys.stdin.read().splitlines() if line]
    if not raw_names:
        fail("Empty test list", "plan received no test names on stdin")
    seen: set[str] = set()
    dups: list[str] = []
    for name in raw_names:
        if name in seen:
            dups.append(name)
        seen.add(name)
    if dups:
        fail("Duplicate test names", f"duplicates={sorted(set(dups))[:5]}")
    names = sorted(seen)
    shards = partition(names, load_weights(Path(args.weights)), args.count)
    check_partition(names, shards)
    mine = shards[args.index]
    if mine:
        sys.stdout.write("".join(f"{name}\n" for name in mine))
    return 0


def cmd_head(args: argparse.Namespace) -> int:
    raw_names = [line for line in sys.stdin.read().splitlines() if line]
    if not raw_names:
        return 0
    seen: set[str] = set()
    dups: list[str] = []
    for name in raw_names:
        if name in seen:
            dups.append(name)
        seen.add(name)
    if dups:
        fail("Duplicate test names", f"duplicates={sorted(set(dups))[:5]}")
    head = pick_head_test(sorted(seen), load_weights(Path(args.weights)), args.min_weight)
    if head is not None:
        sys.stdout.write(f"{head}\n")
    return 0


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)
    run = sub.add_parser("run")
    run.add_argument("--index", type=int, required=True)
    run.add_argument("--count", type=int, required=True)
    run.add_argument("--weights", required=True)
    run.add_argument("--out", required=True)
    run.add_argument("--skip", action="append", default=[])
    run.add_argument("--filter", action="append", default=[])
    run.add_argument("--prebuilt-bin", default=None)
    run.add_argument("--expected-binary-sha256", default=None)
    run.add_argument("cargo_args", nargs=argparse.REMAINDER)
    plan = sub.add_parser("plan")
    plan.add_argument("--index", type=int, required=True)
    plan.add_argument("--count", type=int, required=True)
    plan.add_argument("--weights", required=True)
    head_parser = sub.add_parser("head")
    head_parser.add_argument("--weights", required=True)
    head_parser.add_argument("--min-weight", type=float, default=HEAD_START_MIN_WEIGHT)
    verify = sub.add_parser("verify")
    verify.add_argument("--count", type=int, required=True)
    verify.add_argument("--require", action="append", default=[], metavar="MIN:FILTER")
    verify.add_argument("dirs", nargs="+")
    args = parser.parse_args(argv)
    if args.command == "run":
        if args.cargo_args[:1] == ["--"]:
            args.cargo_args = args.cargo_args[1:]
        return cmd_run(args)
    if args.command == "plan":
        return cmd_plan(args)
    if args.command == "head":
        return cmd_head(args)
    return cmd_verify(args)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
