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
import math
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
    if not math.isfinite(args.light_weight_scale) or args.light_weight_scale <= 0.0:
        fail(
            "Invalid light weight scale",
            f"--light-weight-scale must be a finite positive number, got {args.light_weight_scale!r}",
        )
    two_wave_threshold: float | None = getattr(args, "two_wave_threshold", None)
    if two_wave_threshold is not None:
        if not math.isfinite(two_wave_threshold) or two_wave_threshold <= 0.0:
            fail(
                "Invalid two-wave threshold",
                f"--two-wave-threshold must be a finite positive number, got {two_wave_threshold!r}",
            )
    prebuilt_bin: Path | None = None
    expected_sha: str | None = None
    heavy_prebuilt_bin: Path | None = None
    expected_heavy_sha: str | None = None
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
    if args.heavy_prebuilt_bin is not None or args.expected_heavy_binary_sha256 is not None:
        if args.heavy_prebuilt_bin is None or args.expected_heavy_binary_sha256 is None:
            fail(
                "Incomplete heavy prebuilt configuration",
                "--heavy-prebuilt-bin and --expected-heavy-binary-sha256 must be provided together",
            )
        if prebuilt_bin is None:
            fail(
                "Incomplete heavy prebuilt configuration",
                "--heavy-prebuilt-bin requires --prebuilt-bin",
            )
        expected_heavy_sha = args.expected_heavy_binary_sha256.strip()
        if not SHA256_RE.fullmatch(expected_heavy_sha):
            fail(
                "Invalid expected heavy binary sha256",
                f"expected 64 lowercase hex chars, got {args.expected_heavy_binary_sha256!r}",
            )
        heavy_prebuilt_bin = Path(args.heavy_prebuilt_bin).resolve()
        verify_binary_sha256(heavy_prebuilt_bin, expected_heavy_sha, "before --list (heavy)")
    elif args.light_weight_scale != 1.0:
        fail(
            "Invalid light weight scale",
            "--light-weight-scale != 1.0 requires --heavy-prebuilt-bin",
        )
    if two_wave_threshold is not None:
        if prebuilt_bin is None:
            fail("Invalid two-wave threshold", "--two-wave-threshold requires --prebuilt-bin")
        if heavy_prebuilt_bin is not None:
            fail(
                "Invalid two-wave threshold",
                "--two-wave-threshold cannot be combined with --heavy-prebuilt-bin",
            )

    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    tests_file = Path(args.tests_file).resolve() if getattr(args, "tests_file", None) is not None else None
    if tests_file is not None:
        if prebuilt_bin is None:
            fail("Invalid tests file configuration", "--tests-file requires --prebuilt-bin")
        if args.skip or args.filter:
            fail("Invalid tests file configuration", "--tests-file cannot be combined with --skip or --filter")
        if not tests_file.is_file():
            fail("Missing tests file", f"--tests-file not found: {tests_file}")
        raw_lines = [line for line in tests_file.read_text(encoding="utf-8").splitlines() if line]
        if not raw_lines:
            fail("Empty tests file", f"--tests-file contains no test names: {tests_file}")
        if sorted(set(raw_lines)) != raw_lines:
            fail("Unsorted or duplicate tests file", f"--tests-file must be strictly sorted and unique: {tests_file}")
        live_full = list_tests([], [], prebuilt_bin=prebuilt_bin, prebuilt_env=prebuilt_env)
        live_full_set = set(live_full)
        missing_in_bin = sorted(set(raw_lines) - live_full_set)
        if missing_in_bin:
            fail(
                "Tests file entries missing from prebuilt binary",
                f"missing={len(missing_in_bin)} {missing_in_bin[:5]}",
            )
        names = raw_lines
    else:
        names = list_tests(
            args.cargo_args,
            args.skip,
            prebuilt_bin=prebuilt_bin,
            prebuilt_env=prebuilt_env,
            filters=args.filter,
        )
        live_full_set = set(names)
    heavy_set: set[str] = set()
    if heavy_prebuilt_bin is not None:
        heavy_names = list_tests(
            [],
            args.skip if tests_file is None else [],
            prebuilt_bin=heavy_prebuilt_bin,
            prebuilt_env=prebuilt_env,
            filters=args.filter if tests_file is None else None,
        )
        heavy_live_set = set(heavy_names)
        extra_heavy = sorted(heavy_live_set - live_full_set)
        if extra_heavy:
            fail(
                "Heavy binary tests not subset of base",
                f"extra={len(extra_heavy)} {extra_heavy[:5]}",
            )
        heavy_set = heavy_live_set & set(names)

    weights = load_weights(Path(args.weights))
    if heavy_prebuilt_bin is not None and args.light_weight_scale != 1.0:
        known = [weights[n] for n in names if n in weights]
        default_w = statistics.median(known) if known else 1.0
        eff_weights = {
            n: (weights.get(n, default_w) if n in heavy_set else weights.get(n, default_w) * args.light_weight_scale)
            for n in names
        }
    else:
        eff_weights = weights
    shards = partition(names, eff_weights, args.count)
    check_partition(names, shards)
    mine = shards[args.index]
    write_lines(out / "all.txt", names)
    write_lines(out / "assigned.txt", mine)
    sizes = " ".join(str(len(s)) for s in shards)
    heavy_info = (
        f" heavy={len(heavy_set)} light_scale={args.light_weight_scale:g}"
        if heavy_prebuilt_bin is not None
        else ""
    )
    print(f"shard_plan index={args.index} count={args.count} total={len(names)}{heavy_info} sizes={sizes}", flush=True)
    if not mine:
        fail("Empty shard", f"shard {args.index}/{args.count} has no tests; lower the shard count")

    executed: dict[str, str] = {}
    duplicates: list[str] = []
    threads = parse_test_threads(prebuilt_env)
    head = (
        pick_head_test(mine, eff_weights, HEAD_START_MIN_WEIGHT)
        if prebuilt_bin is not None and threads >= 2 and two_wave_threshold is None
        else None
    )
    if prebuilt_bin is not None:
        assert expected_sha is not None
        verify_binary_sha256(prebuilt_bin, expected_sha, "before --exact")
    if heavy_prebuilt_bin is not None:
        assert expected_heavy_sha is not None
        verify_binary_sha256(heavy_prebuilt_bin, expected_heavy_sha, "before --exact (heavy)")

    io_lock = threading.Lock()

    def _run_prebuilt_batch(binary: Path, batch: list[str], env: dict[str, str]) -> int:
        proc = subprocess.Popen(
            [str(binary), "--exact", *batch],
            stdout=subprocess.PIPE,
            text=True,
            bufsize=1,
            env=env,
        )
        assert proc.stdout is not None
        for line in proc.stdout:
            with io_lock:
                # 逐行刷出：日志时间戳是事后定位慢测试的唯一依据，缓冲会把它们挤到一起。
                sys.stdout.write(line)
                sys.stdout.flush()
                match = RESULT_LINE.match(line)
                if match:
                    name, result = match.group(1), match.group(2)
                    if name in executed:
                        duplicates.append(name)
                    executed[name] = result
        return proc.wait()

    if head is not None:
        assert prebuilt_bin is not None and prebuilt_env is not None
        rest = [name for name in mine if name != head]
        if len(rest) != len(mine) - 1:
            fail("Head-start partition mismatch", f"head={head} mine={len(mine)} rest={len(rest)}")
        head_bin = heavy_prebuilt_bin if (heavy_prebuilt_bin is not None and head in heavy_set) else prebuilt_bin
        rest_heavy = [name for name in rest if name in heavy_set]
        rest_light = [name for name in rest if name not in heavy_set]
        print(
            f"shard_head_start index={args.index} head={head} weight={eff_weights.get(head, 0.0):.2f} "
            f"heavy={'1' if head in heavy_set else '0'} threads=1+{threads - 1}",
            flush=True,
        )
        head_env = dict(prebuilt_env, RUST_TEST_THREADS="1")
        rest_env = dict(prebuilt_env, RUST_TEST_THREADS=str(threads - 1))
        full_env = dict(prebuilt_env, RUST_TEST_THREADS=str(threads))
        head_done = threading.Event()
        rc_head = [0]
        rc_rest = [0]
        thread_errors: list[BaseException] = []
        # #1875：双二进制模式下若 rest_light 存在高权长尾单测（>=5.0 s），在 head 结束后若 rest_heavy
        # 仍在推进，则由 t_head 动态认领该条 light_head 提前并行（1 核），避免其落入字母序末尾单核拖尾；
        # 若 head 慢于 rest_heavy，则由 t_rest 认领随 rest_light 正常执行。互斥标志保证精确执行一次。
        light_head: str | None = None
        if heavy_prebuilt_bin is not None and rest_heavy and len(rest_light) >= 2:
            cand = min(rest_light, key=lambda n: (-eff_weights.get(n, 0.0), n))
            if eff_weights.get(cand, 0.0) >= 5.0:
                light_head = cand
        light_head_claimed = False

        def _run_head() -> None:
            nonlocal light_head_claimed
            try:
                rc1 = _run_prebuilt_batch(head_bin, [head], head_env)
                rc2 = 0
                claimed: str | None = None
                if light_head is not None:
                    with io_lock:
                        if not light_head_claimed:
                            light_head_claimed = True
                            claimed = light_head
                if claimed is not None:
                    with io_lock:
                        print(
                            f"shard_light_head_start index={args.index} head={claimed} "
                            f"weight={eff_weights.get(claimed, 0.0):.2f} threads=1",
                            flush=True,
                        )
                    rc2 = _run_prebuilt_batch(prebuilt_bin, [claimed], head_env)
                rc_head[0] = rc1 if rc1 != 0 else rc2
            except BaseException as exc:  # pragma: no cover - defensive propagation
                with io_lock:
                    thread_errors.append(exc)
            finally:
                head_done.set()

        min_items = max(threads - 1, 1)
        head_weight = eff_weights.get(head, 0.0)

        def _run_full_ordered(binary: Path, items: list[str]) -> int:
            # head 已结束后切回满核：若剩余项中存在 >=threads 条 >=2.0 s 慢测与快测混排，
            # 先跑慢测波再跑快测波，避免 libtest 字母序将慢测排在最后拖尾。
            if len(items) > threads:
                wave1 = [n for n in items if eff_weights.get(n, 0.0) >= 2.0]
                if threads <= len(wave1) < len(items):
                    wave2 = [n for n in items if eff_weights.get(n, 0.0) < 2.0]
                    rc1 = _run_prebuilt_batch(binary, wave1, full_env)
                    rc2 = _run_prebuilt_batch(binary, wave2, full_env)
                    return rc1 if rc1 != 0 else rc2
            return _run_prebuilt_batch(binary, items, full_env)

        def _run_adaptive_batches(
            binary: Path,
            items: list[str],
            *,
            budget_head_weight: float = head_weight,
            chunk_cap: int = 24,
        ) -> int:
            # 按有效权重降序排列，避免慢测集中在字母序末尾造成单批长尾。
            ordered = sorted(items, key=lambda n: (-eff_weights.get(n, 0.0), n))
            if head_done.is_set():
                # head 已先结束，回收全部核心运行该批次避免空核。
                return _run_full_ordered(binary, ordered)
            if len(ordered) < max(min_items * 2, 4):
                return _run_prebuilt_batch(binary, ordered, rest_env)
            # head 仍在运行时按小块（约 1/3、上限 chunk_cap，并按首测并行核与当前 head 权重控批大小）以 threads-1 推进；
            # 每次小块结束后若 head 已完成，立即将全部剩余测试合并切回满线程。
            max_chunk = min(max(len(ordered) // 3, min_items), chunk_cap)
            target_budget = (
                max(budget_head_weight * 0.35, 3.0) * min_items
                if budget_head_weight > 0.0
                else 0.0
            )
            rc_group = 0
            pos = 0
            while pos < len(ordered):
                if head_done.is_set():
                    rc_step = _run_full_ordered(binary, ordered[pos:])
                    if rc_group == 0 and rc_step != 0:
                        rc_group = rc_step
                    break
                remaining = len(ordered) - pos
                if remaining <= max_chunk:
                    end = len(ordered)
                else:
                    end = pos + max_chunk
                    if target_budget > 0.0:
                        first_w = eff_weights.get(ordered[pos], 0.0)
                        chunk_budget = max(target_budget, first_w * min_items)
                        acc = 0.0
                        cut = pos
                        while cut < end:
                            acc += eff_weights.get(ordered[cut], 0.0)
                            cut += 1
                            if cut - pos >= min_items and acc >= chunk_budget:
                                break
                        end = cut
                rc_step = _run_prebuilt_batch(binary, ordered[pos:end], rest_env)
                if rc_group == 0 and rc_step != 0:
                    rc_group = rc_step
                pos = end
            return rc_group

        def _run_rest() -> None:
            nonlocal light_head_claimed
            try:
                rc_h = 0
                rc_l = 0
                if rest_heavy:
                    assert heavy_prebuilt_bin is not None
                    rc_h = _run_adaptive_batches(heavy_prebuilt_bin, rest_heavy)
                if rest_light:
                    run_light = rest_light
                    if light_head is not None:
                        with io_lock:
                            already_claimed = light_head_claimed
                            if not already_claimed:
                                light_head_claimed = True
                        if already_claimed:
                            run_light = [name for name in rest_light if name != light_head]
                    if run_light:
                        light_budget_w = (
                            eff_weights.get(light_head, 0.0)
                            if (light_head is not None and run_light is not rest_light)
                            else head_weight
                        )
                        rc_l = _run_adaptive_batches(
                            prebuilt_bin,
                            run_light,
                            budget_head_weight=light_budget_w,
                            chunk_cap=max(min_items * 2, 6),
                        )
                rc_rest[0] = rc_h if rc_h != 0 else rc_l
            except BaseException as exc:  # pragma: no cover - defensive propagation
                with io_lock:
                    thread_errors.append(exc)

        t_head = threading.Thread(target=_run_head)
        t_rest = threading.Thread(target=_run_rest)
        t_head.start()
        t_rest.start()
        t_head.join()
        t_rest.join()
        if thread_errors:
            raise thread_errors[0]
        if duplicates:
            fail("Duplicate test execution", f"duplicates={sorted(set(duplicates))[:5]}")
        status = rc_head[0] if rc_head[0] != 0 else rc_rest[0]
    elif two_wave_threshold is not None:
        assert prebuilt_bin is not None and prebuilt_env is not None
        wave_heavy = [name for name in mine if eff_weights.get(name, 0.0) >= two_wave_threshold]
        wave_light = [name for name in mine if eff_weights.get(name, 0.0) < two_wave_threshold]
        if len(wave_heavy) + len(wave_light) != len(mine):
            fail(
                "Two-wave partition mismatch",
                f"heavy={len(wave_heavy)} light={len(wave_light)} mine={len(mine)}",
            )
        print(
            f"shard_two_wave index={args.index} threshold={two_wave_threshold:.2f} "
            f"heavy={len(wave_heavy)} light={len(wave_light)} threads={threads}",
            flush=True,
        )
        rc_h = _run_prebuilt_batch(prebuilt_bin, wave_heavy, prebuilt_env) if wave_heavy else 0
        rc_l = _run_prebuilt_batch(prebuilt_bin, wave_light, prebuilt_env) if wave_light else 0
        if duplicates:
            fail("Duplicate test execution", f"duplicates={sorted(set(duplicates))[:5]}")
        status = rc_h if rc_h != 0 else rc_l
    elif heavy_prebuilt_bin is not None:
        assert prebuilt_bin is not None and prebuilt_env is not None
        mine_heavy = [name for name in mine if name in heavy_set]
        mine_light = [name for name in mine if name not in heavy_set]
        rc_h = _run_prebuilt_batch(heavy_prebuilt_bin, mine_heavy, prebuilt_env) if mine_heavy else 0
        rc_l = _run_prebuilt_batch(prebuilt_bin, mine_light, prebuilt_env) if mine_light else 0
        if duplicates:
            fail("Duplicate test execution", f"duplicates={sorted(set(duplicates))[:5]}")
        status = rc_h if rc_h != 0 else rc_l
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
                name, result = match.group(1), match.group(2)
                if name in executed:
                    duplicates.append(name)
                executed[name] = result
        status = proc.wait()
        if duplicates:
            fail("Duplicate test execution", f"duplicates={sorted(set(duplicates))[:5]}")
    if prebuilt_bin is not None:
        assert expected_sha is not None
        verify_binary_sha256(prebuilt_bin, expected_sha, "after --exact")
    if heavy_prebuilt_bin is not None:
        assert expected_heavy_sha is not None
        verify_binary_sha256(heavy_prebuilt_bin, expected_heavy_sha, "after --exact (heavy)")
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
    weights = load_weights(Path(args.weights))
    shards = partition(names, weights, args.count)
    check_partition(names, shards)
    mine = shards[args.index]
    if mine and args.order == "weight-desc":
        known = [weights[n] for n in names if n in weights]
        default_w = statistics.median(known) if known else 1.0
        mine = sorted(mine, key=lambda n: (-weights.get(n, default_w), n))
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
    run.add_argument("--tests-file", default=None)
    run.add_argument("--prebuilt-bin", default=None)
    run.add_argument("--expected-binary-sha256", default=None)
    run.add_argument("--heavy-prebuilt-bin", default=None)
    run.add_argument("--expected-heavy-binary-sha256", default=None)
    run.add_argument("--light-weight-scale", type=float, default=1.0)
    run.add_argument("--two-wave-threshold", type=float, default=None)
    run.add_argument("cargo_args", nargs=argparse.REMAINDER)
    plan = sub.add_parser("plan")
    plan.add_argument("--index", type=int, required=True)
    plan.add_argument("--count", type=int, required=True)
    plan.add_argument("--weights", required=True)
    plan.add_argument("--order", choices=("name", "weight-desc"), default="name")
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
