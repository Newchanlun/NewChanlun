#!/usr/bin/env python3
"""#1588 ci-time：test-shard.py 的自测（桩 cargo，不编译 Rust）。

运行：python3 .github/scripts/test_test_shard.py
"""

from __future__ import annotations

import importlib.util
import os
from concurrent.futures import ThreadPoolExecutor
import shutil
import subprocess
import sys
import tempfile
import textwrap
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent / "test-shard.py"
spec = importlib.util.spec_from_file_location("test_shard", SCRIPT)
shard = importlib.util.module_from_spec(spec)
assert spec.loader is not None
spec.loader.exec_module(shard)

NAMES = [f"mod{i % 3}::tests::case_{i:02d}" for i in range(20)] + ["tests::slow_a", "tests::slow_b"]

# 桩 cargo：--list 打全集（STUB_SKIP 指定的名按子串剔除）；--exact 逐个回显结果，
# STUB_DROP 指定的名不回显（模拟漏跑），STUB_FAIL 指定的名回显 FAILED 且退出码 101。
STUB_CARGO = textwrap.dedent(
    """\
    #!/usr/bin/env python3
    import os, sys
    names = os.environ["STUB_NAMES"].split(",")
    argv = sys.argv[1:]
    rest = argv[argv.index("--") + 1:]
    if "--list" in rest:
        skips = [rest[i + 1] for i, a in enumerate(rest) if a == "--skip"]
        for n in names:
            if not any(s in n for s in skips):
                print(f"{n}: test")
        sys.exit(0)
    assert rest[0] == "--exact", rest
    status = 0
    print(f"running {len(rest) - 1} tests")
    for n in rest[1:]:
        if n == os.environ.get("STUB_DROP"):
            continue
        if n == os.environ.get("STUB_FAIL"):
            print(f"test {n} ... FAILED")
            status = 101
        elif n.endswith("_00"):
            print(f"test {n} ... ignored, needs data")
        else:
            print(f"test {n} ... ok")
    sys.exit(status)
    """
)


class PartitionTests(unittest.TestCase):
    def test_union_is_full_set_and_disjoint_for_any_count(self) -> None:
        weights = {"tests::slow_a": 4000.0, "tests::slow_b": 3000.0}
        for count in range(1, 8):
            shards = shard.partition(NAMES, weights, count)
            flat = [n for s in shards for n in s]
            self.assertEqual(sorted(flat), sorted(NAMES))
            self.assertEqual(len(flat), len(set(flat)))
            shard.check_partition(NAMES, shards)

    def test_plan_is_independent_of_listing_order(self) -> None:
        weights = {"tests::slow_a": 4000.0}
        self.assertEqual(
            shard.partition(NAMES, weights, 3),
            shard.partition(list(reversed(NAMES)), weights, 3),
        )

    def test_heavy_tests_land_in_different_shards(self) -> None:
        weights = {n: 1.0 for n in NAMES} | {"tests::slow_a": 4000.0, "tests::slow_b": 3000.0}
        shards = shard.partition(NAMES, weights, 3)
        homes = [i for i, s in enumerate(shards) for n in s if n.startswith("tests::slow_")]
        self.assertEqual(len(set(homes)), 2)

    def test_empty_weight_table_still_covers_everything(self) -> None:
        shard.check_partition(NAMES, shard.partition(NAMES, {}, 4))

    def test_check_partition_rejects_missing_and_overlap(self) -> None:
        with self.assertRaises(SystemExit):
            shard.check_partition(NAMES, [NAMES[:-1]])
        with self.assertRaises(SystemExit):
            shard.check_partition(NAMES, [NAMES, NAMES[:1]])


class RunAndVerifyTests(unittest.TestCase):
    _shared_tmp: tempfile.TemporaryDirectory[str]
    _shared_root: Path
    _shared_weights: Path
    _shared_env: dict[str, str]
    _shared_dirs: list[str]

    @classmethod
    def setUpClass(cls) -> None:
        cls._shared_tmp = tempfile.TemporaryDirectory()
        root = Path(cls._shared_tmp.name)
        bin_dir = root / "bin"
        bin_dir.mkdir()
        cargo = bin_dir / "cargo"
        cargo.write_text(STUB_CARGO, encoding="utf-8")
        cargo.chmod(0o755)
        cls._shared_weights = root / "weights.tsv"
        cls._shared_weights.write_text("# seconds\tname\n4000\ttests::slow_a\n3000\ttests::slow_b\n", encoding="utf-8")
        cls._shared_root = root
        cls._shared_env = os.environ | {
            "PATH": f"{bin_dir}{os.pathsep}{os.environ['PATH']}",
            "STUB_NAMES": ",".join(NAMES + ["v3::financial_session::tests::skipped"]),
        }

        def _run_one(i: int) -> subprocess.CompletedProcess[str]:
            return subprocess.run(
                [sys.executable, str(SCRIPT), "run", "--index", str(i), "--count", "3",
                 "--weights", str(cls._shared_weights), "--out", str(root / f"shared-shard-{i}"),
                 "--skip", "v3::financial_session", "--", "--features", "x", "--bin", "y"],
                env=cls._shared_env, capture_output=True, text=True,
            )

        with ThreadPoolExecutor(max_workers=3) as pool:
            results = list(pool.map(_run_one, range(3)))
        for res in results:
            assert res.returncode == 0, res.stderr
        cls._shared_dirs = [str(root / f"shared-shard-{i}") for i in range(3)]

    @classmethod
    def tearDownClass(cls) -> None:
        cls._shared_tmp.cleanup()

    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.weights = self._shared_weights
        self.env = self._shared_env

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def run_shard(self, index: int, count: int, **env: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [sys.executable, str(SCRIPT), "run", "--index", str(index), "--count", str(count),
             "--weights", str(self.weights), "--out", str(self.root / f"shard-{index}"),
             "--skip", "v3::financial_session", "--", "--features", "x", "--bin", "y"],
            env=self.env | env, capture_output=True, text=True,
        )

    def verify(self, count: int, dirs: list[str], *extra: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [sys.executable, str(SCRIPT), "verify", "--count", str(count), *extra, *dirs],
            capture_output=True, text=True,
        )

    def test_all_shards_together_execute_the_full_set_once(self) -> None:
        dirs = self.run_all(3)
        done = self.verify(3, dirs)
        self.assertEqual(done.returncode, 0, done.stderr)
        ignored = sum(n.endswith("_00") for n in NAMES)
        self.assertIn(
            f"shard_union total={len(NAMES)} ok={len(NAMES) - ignored} ignored={ignored} failed=0",
            done.stdout,
        )
        all_list = (self.root / "shard-0" / "all.txt").read_text().splitlines()
        self.assertNotIn("v3::financial_session::tests::skipped", all_list)

    def test_dropped_test_turns_the_shard_red(self) -> None:
        plan = shard.partition(NAMES, shard.load_weights(self.weights), 3)
        done = self.run_shard(1, 3, STUB_DROP=plan[1][0])
        self.assertNotEqual(done.returncode, 0)
        self.assertIn("Shard executed != assigned", done.stderr)

    def test_failing_test_keeps_cargo_status(self) -> None:
        plan = shard.partition(NAMES, shard.load_weights(self.weights), 2)
        done = self.run_shard(0, 2, STUB_FAIL=plan[0][-1])
        self.assertEqual(done.returncode, 101)

    def test_verify_rejects_missing_shard(self) -> None:
        done = self.verify(3, self._shared_dirs[:2])
        self.assertNotEqual(done.returncode, 0)
        self.assertIn("Shard artifacts missing", done.stderr)

    def test_verify_rejects_shard_without_execution_record(self) -> None:
        dirs = []
        for i, src in enumerate(self._shared_dirs):
            dst = self.root / f"shard-{i}"
            shutil.copytree(src, dst)
            dirs.append(str(dst))
        (self.root / "shard-1" / "executed.tsv").unlink()
        done = self.verify(3, dirs)
        self.assertEqual(done.returncode, 1)
        self.assertIn("::error title=Shard executed.tsv missing::", done.stderr)
        self.assertNotIn("Traceback", done.stderr)

    def run_all(self, count: int) -> list[str]:
        with ThreadPoolExecutor(max_workers=count) as pool:
            results = list(pool.map(lambda i: self.run_shard(i, count), range(count)))
        for res in results:
            self.assertEqual(res.returncode, 0, res.stderr)
        return [str(self.root / f"shard-{i}") for i in range(count)]

    def test_verify_accepts_named_groups_meeting_minimum(self) -> None:
        done = self.verify(3, self._shared_dirs, "--require", "6:mod1::tests::", "--require", "1:tests::slow_a")
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertIn("require filter=mod1::tests:: min=6 matched=7 ok=7 not_ok=0", done.stdout)

    def test_verify_rejects_group_below_minimum(self) -> None:
        done = self.verify(3, self._shared_dirs, "--require", "8:mod1::tests::")
        self.assertEqual(done.returncode, 1)
        self.assertIn("::error title=Required tests missing::filter=mod1::tests:: min=8", done.stderr)

    def test_verify_rejects_missing_group(self) -> None:
        done = self.verify(3, self._shared_dirs, "--require", "1:native_n1_")
        self.assertEqual(done.returncode, 1)
        self.assertIn("filter=native_n1_ min=1 matched=0 ok=0", done.stderr)

    def test_verify_rejects_ignored_member_of_required_group(self) -> None:
        done = self.verify(3, self._shared_dirs, "--require", "1:mod0::tests::")
        self.assertEqual(done.returncode, 1)
        self.assertIn("not_ok=['mod0::tests::case_00']", done.stderr)

    def test_verify_rejects_malformed_requirement(self) -> None:
        raws = ("native_n1_", "0:native_n1_", "x:native_n1_", "3:")
        with ThreadPoolExecutor(max_workers=len(raws)) as pool:
            results = list(pool.map(lambda raw: self.verify(3, self._shared_dirs, "--require", raw), raws))
        for raw, done in zip(raws, results):
            self.assertEqual(done.returncode, 1, raw)
            self.assertIn("Invalid requirement", done.stderr)

    def test_invalid_index_is_rejected(self) -> None:
        done = self.run_shard(3, 3)
        self.assertNotEqual(done.returncode, 0)
        self.assertIn("Invalid shard index", done.stderr)

    def test_prebuilt_bin_shards_execute_full_set_and_reject_tampering(self) -> None:
        stub_bin = self.root / "s_structure_session"
        stub_bin.write_text(
            textwrap.dedent(
                """\
                #!/usr/bin/env python3
                import os, sys
                from pathlib import Path
                assert os.environ.get("CARGO_MANIFEST_DIR") == str(Path.cwd().resolve())
                names = os.environ["STUB_NAMES"].split(",")
                rest = sys.argv[1:]
                if "--list" in rest:
                    skips = [rest[i + 1] for i, a in enumerate(rest) if a == "--skip"]
                    for n in names:
                        if not any(s in n for s in skips):
                            print(f"{n}: test")
                    sys.exit(0)
                assert rest[0] == "--exact", rest
                if os.environ.get("STUB_MUTATE_SELF") == "1":
                    with open(__file__, "a", encoding="utf-8") as f:
                        f.write("# mutated\\n")
                for n in rest[1:]:
                    if n.endswith("_00"):
                        print(f"test {n} ... ignored, needs data")
                    else:
                        print(f"test {n} ... ok")
                """
            ),
            encoding="utf-8",
        )
        stub_bin.chmod(0o755)
        bin_sha = shard.sha256_file(stub_bin)

        dirs = []
        for i in range(3):
            out_dir = self.root / f"prebuilt-shard-{i}"
            done = subprocess.run(
                [
                    sys.executable,
                    str(SCRIPT),
                    "run",
                    "--index",
                    str(i),
                    "--count",
                    "3",
                    "--weights",
                    str(self.weights),
                    "--out",
                    str(out_dir),
                    "--skip",
                    "v3::financial_session",
                    "--prebuilt-bin",
                    str(stub_bin),
                    "--expected-binary-sha256",
                    bin_sha,
                ],
                cwd=self.root,
                env=self.env,
                capture_output=True,
                text=True,
            )
            self.assertEqual(done.returncode, 0, done.stderr)
            dirs.append(str(out_dir))

        verified = self.verify(3, dirs)
        self.assertEqual(verified.returncode, 0, verified.stderr)

        # Incomplete prebuilt flags rejected
        incomplete = subprocess.run(
            [
                sys.executable,
                str(SCRIPT),
                "run",
                "--index",
                "0",
                "--count",
                "1",
                "--weights",
                str(self.weights),
                "--out",
                str(self.root / "bad-incomplete"),
                "--prebuilt-bin",
                str(stub_bin),
            ],
            cwd=self.root,
            env=self.env,
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(incomplete.returncode, 0)
        self.assertIn("Incomplete prebuilt configuration", incomplete.stderr)

        # Conflicting cargo_args rejected
        conflict = subprocess.run(
            [
                sys.executable,
                str(SCRIPT),
                "run",
                "--index",
                "0",
                "--count",
                "1",
                "--weights",
                str(self.weights),
                "--out",
                str(self.root / "bad-conflict"),
                "--prebuilt-bin",
                str(stub_bin),
                "--expected-binary-sha256",
                bin_sha,
                "--",
                "--features",
                "x",
            ],
            cwd=self.root,
            env=self.env,
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(conflict.returncode, 0)
        self.assertIn("Conflicting prebuilt and cargo arguments", conflict.stderr)

        # Wrong sha256 rejected before --list
        wrong_sha = subprocess.run(
            [
                sys.executable,
                str(SCRIPT),
                "run",
                "--index",
                "0",
                "--count",
                "1",
                "--weights",
                str(self.weights),
                "--out",
                str(self.root / "bad-sha"),
                "--prebuilt-bin",
                str(stub_bin),
                "--expected-binary-sha256",
                "0" * 64,
            ],
            cwd=self.root,
            env=self.env,
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(wrong_sha.returncode, 0)
        self.assertIn("Prebuilt binary sha256 mismatch", wrong_sha.stderr)

        # Mid-execution mutation rejected after --exact
        mutated = subprocess.run(
            [
                sys.executable,
                str(SCRIPT),
                "run",
                "--index",
                "0",
                "--count",
                "1",
                "--weights",
                str(self.weights),
                "--out",
                str(self.root / "bad-mutated"),
                "--prebuilt-bin",
                str(stub_bin),
                "--expected-binary-sha256",
                bin_sha,
            ],
            cwd=self.root,
            env=self.env | {"STUB_MUTATE_SELF": "1"},
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(mutated.returncode, 0)
        self.assertIn("after --exact", mutated.stderr)

    def test_plan_subcommand_partitions_disjoint_union_and_rejects_bad_inputs(self) -> None:
        collected: list[list[str]] = []
        stdin_text = "\n".join(reversed(NAMES)) + "\n"
        for i in range(3):
            done = subprocess.run(
                [
                    sys.executable,
                    str(SCRIPT),
                    "plan",
                    "--index",
                    str(i),
                    "--count",
                    "3",
                    "--weights",
                    str(self.weights),
                ],
                input=stdin_text,
                capture_output=True,
                text=True,
            )
            self.assertEqual(done.returncode, 0, done.stderr)
            collected.append([line for line in done.stdout.splitlines() if line])
        flat = [name for group in collected for name in group]
        self.assertEqual(sorted(flat), sorted(NAMES))
        self.assertEqual(len(flat), len(set(flat)))
        # slow_a and slow_b must land in different shards
        homes = [i for i, group in enumerate(collected) for name in group if name.startswith("tests::slow_")]
        self.assertEqual(len(set(homes)), 2)

        # Duplicate test names rejected
        dup = subprocess.run(
            [sys.executable, str(SCRIPT), "plan", "--index", "0", "--count", "2", "--weights", str(self.weights)],
            input="a::one\na::one\n",
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(dup.returncode, 0)
        self.assertIn("Duplicate test names", dup.stderr)

        # Empty stdin rejected
        empty = subprocess.run(
            [sys.executable, str(SCRIPT), "plan", "--index", "0", "--count", "2", "--weights", str(self.weights)],
            input="\n",
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(empty.returncode, 0)
        self.assertIn("Empty test list", empty.stderr)

        # Invalid index rejected
        bad_idx = subprocess.run(
            [sys.executable, str(SCRIPT), "plan", "--index", "2", "--count", "2", "--weights", str(self.weights)],
            input="a::one\n",
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(bad_idx.returncode, 0)
        self.assertIn("Invalid shard index", bad_idx.stderr)

        # Leading/trailing whitespace in test names must be preserved verbatim (only line endings stripped)
        ws_names = ["a::trailing ", " a::leading"]
        ws_out: list[str] = []
        for i in range(2):
            ws = subprocess.run(
                [sys.executable, str(SCRIPT), "plan", "--index", str(i), "--count", "2", "--weights", str(self.weights)],
                input="\n".join(ws_names) + "\n",
                capture_output=True,
                text=True,
            )
            self.assertEqual(ws.returncode, 0, ws.stderr)
            ws_out.extend(line for line in ws.stdout.splitlines() if line)
        self.assertEqual(sorted(ws_out), sorted(ws_names))

    def test_prebuilt_bin_filter_shards_and_rejects_invalid_filter(self) -> None:
        stub_bin = self.root / "newchan_rust_lib"
        stub_bin.write_text(
            textwrap.dedent(
                """\
                #!/usr/bin/env python3
                import os, sys
                names = os.environ["STUB_NAMES"].split(",")
                rest = sys.argv[1:]
                if "--list" in rest:
                    skips = []
                    filters = []
                    i = 0
                    while i < len(rest):
                        if rest[i] == "--skip":
                            skips.append(rest[i + 1])
                            i += 2
                        elif rest[i] == "--list":
                            i += 1
                        else:
                            filters.append(rest[i])
                            i += 1
                    for n in names:
                        if filters and not any(f in n for f in filters):
                            continue
                        if any(s in n for s in skips):
                            continue
                        print(f"{n}: test")
                    sys.exit(0)
                assert rest[0] == "--exact", rest
                for n in rest[1:]:
                    print(f"test {n} ... ok")
                """
            ),
            encoding="utf-8",
        )
        stub_bin.chmod(0o755)
        bin_sha = shard.sha256_file(stub_bin)
        env = dict(self.env)
        env["STUB_NAMES"] = ",".join(
            [
                "economic_session::a",
                "economic_session::b",
                "history_simulation::c",
                "session_protocol::d",
                "session_transport::e",
                "unrelated_theta::f",
            ]
        )
        dirs = []
        for i in range(2):
            out_dir = self.root / f"econ-shard-{i}"
            done = subprocess.run(
                [
                    sys.executable,
                    str(SCRIPT),
                    "run",
                    "--index",
                    str(i),
                    "--count",
                    "2",
                    "--weights",
                    str(self.weights),
                    "--out",
                    str(out_dir),
                    "--filter",
                    "economic_session",
                    "--filter",
                    "history_simulation",
                    "--filter",
                    "session_protocol",
                    "--filter",
                    "session_transport",
                    "--prebuilt-bin",
                    str(stub_bin),
                    "--expected-binary-sha256",
                    bin_sha,
                ],
                cwd=self.root,
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertEqual(done.returncode, 0, done.stderr)
            dirs.append(str(out_dir))

        verified = self.verify(
            2,
            dirs,
            "--require",
            "1:economic_session::",
            "--require",
            "1:history_simulation::",
            "--require",
            "1:session_protocol::",
            "--require",
            "1:session_transport::",
        )
        self.assertEqual(verified.returncode, 0, verified.stderr)
        self.assertIn("shard_union total=5 ok=5 ignored=0 failed=0", verified.stdout)

        # Reject invalid filters starting with '-' or empty
        for bad_filter in ("", "--ignored"):
            bad = subprocess.run(
                [
                    sys.executable,
                    str(SCRIPT),
                    "run",
                    "--index",
                    "0",
                    "--count",
                    "2",
                    "--weights",
                    str(self.weights),
                    "--out",
                    str(self.root / "bad-filter"),
                    f"--filter={bad_filter}",
                    "--prebuilt-bin",
                    str(stub_bin),
                    "--expected-binary-sha256",
                    bin_sha,
                ],
                cwd=self.root,
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn("Invalid filter", bad.stderr)

    def test_prebuilt_head_start_splits_threads_and_preserves_coverage_and_errors(self) -> None:
        stub_bin = self.root / "s_head_start_bin"
        stub_bin.write_text(
            textwrap.dedent(
                """\
                #!/usr/bin/env python3
                import os, sys
                from pathlib import Path
                names = os.environ["STUB_NAMES"].split(",")
                rest = sys.argv[1:]
                if "--list" in rest:
                    for n in names:
                        print(f"{n}: test")
                    sys.exit(0)
                assert rest[0] == "--exact", rest
                log_path = os.environ.get("STUB_INVOCATION_LOG")
                if log_path:
                    with open(log_path, "a", encoding="utf-8") as f:
                        f.write(f"threads={os.environ.get('RUST_TEST_THREADS', '')} tests={','.join(rest[1:])}\\n")
                status = 0
                for n in rest[1:]:
                    if n == os.environ.get("STUB_DROP"):
                        continue
                    if n == os.environ.get("STUB_FAIL"):
                        print(f"test {n} ... FAILED")
                        status = 101
                    else:
                        print(f"test {n} ... ok")
                sys.exit(status)
                """
            ),
            encoding="utf-8",
        )
        stub_bin.chmod(0o755)
        bin_sha = shard.sha256_file(stub_bin)
        weights = self.root / "head-weights.tsv"
        weights.write_text(
            "26.0\ttests::slow_a\n"
            "25.0\ttests::slow_b\n"
            "1.0\tmod0::tests::case_00\n"
            "1.0\tmod1::tests::case_01\n"
            "1.0\tmod2::tests::case_02\n",
            encoding="utf-8",
        )
        log_file = self.root / "invocations.log"
        env = dict(
            self.env,
            STUB_NAMES=",".join(["mod0::tests::case_00", "mod1::tests::case_01", "mod2::tests::case_02", "tests::slow_a", "tests::slow_b"]),
            RUST_TEST_THREADS="4",
            STUB_INVOCATION_LOG=str(log_file),
        )
        dirs: list[str] = []
        for idx in range(2):
            out_dir = self.root / f"head-shard-{idx}"
            done = subprocess.run(
                [
                    sys.executable,
                    str(SCRIPT),
                    "run",
                    "--index",
                    str(idx),
                    "--count",
                    "2",
                    "--weights",
                    str(weights),
                    "--out",
                    str(out_dir),
                    "--prebuilt-bin",
                    str(stub_bin),
                    "--expected-binary-sha256",
                    bin_sha,
                ],
                cwd=self.root,
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertEqual(done.returncode, 0, done.stderr)
            self.assertIn("shard_head_start", done.stdout)
            dirs.append(str(out_dir))
        verified = self.verify(2, dirs)
        self.assertEqual(verified.returncode, 0, verified.stderr)
        self.assertIn("shard_union total=5 ok=5 ignored=0 failed=0", verified.stdout)
        lines = log_file.read_text(encoding="utf-8").splitlines()
        self.assertEqual(sum(1 for ln in lines if ln.startswith("threads=1 ")), 2)
        self.assertEqual(sum(1 for ln in lines if ln.startswith("threads=3 ")), 2)

        # Failure in head test propagates non-zero exit code
        fail_head = subprocess.run(
            [
                sys.executable,
                str(SCRIPT),
                "run",
                "--index",
                "0",
                "--count",
                "2",
                "--weights",
                str(weights),
                "--out",
                str(self.root / "head-fail"),
                "--prebuilt-bin",
                str(stub_bin),
                "--expected-binary-sha256",
                bin_sha,
            ],
            cwd=self.root,
            env=dict(env, STUB_FAIL="tests::slow_a"),
            capture_output=True,
            text=True,
        )
        self.assertEqual(fail_head.returncode, 101)

        # Dropped test in rest process fails closed
        shard0_rest = [n for n in (self.root / "head-shard-0" / "assigned.txt").read_text().splitlines() if n != "tests::slow_a"][0]
        drop_rest = subprocess.run(
            [
                sys.executable,
                str(SCRIPT),
                "run",
                "--index",
                "0",
                "--count",
                "2",
                "--weights",
                str(weights),
                "--out",
                str(self.root / "rest-drop"),
                "--prebuilt-bin",
                str(stub_bin),
                "--expected-binary-sha256",
                bin_sha,
            ],
            cwd=self.root,
            env=dict(env, STUB_DROP=shard0_rest),
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(drop_rest.returncode, 0)
        self.assertIn("Shard executed != assigned", drop_rest.stderr)

    def test_dual_prebuilt_heavy_and_light_routing_scaling_and_guards(self) -> None:
        stub_script = textwrap.dedent(
            """\
            #!/usr/bin/env python3
            import os, sys
            role = os.environ[f"STUB_ROLE_{os.path.basename(__file__)}"]
            names = os.environ[f"STUB_NAMES_{role}"].split(",")
            rest = sys.argv[1:]
            if "--list" in rest:
                skips = [rest[i + 1] for i, a in enumerate(rest) if a == "--skip"]
                for n in names:
                    if not any(s in n for s in skips):
                        print(f"{n}: test")
                sys.exit(0)
            assert rest[0] == "--exact", rest
            if role == "HEAVY" and os.environ.get("STUB_MUTATE_HEAVY") == "1":
                with open(__file__, "a", encoding="utf-8") as f:
                    f.write("# mutated\\n")
            log_path = os.environ.get("STUB_ROUTE_LOG")
            if log_path:
                with open(log_path, "a", encoding="utf-8") as f:
                    for n in rest[1:]:
                        f.write(f"{role}\t{n}\\n")
            status = 0
            for n in rest[1:]:
                if n == os.environ.get("STUB_FAIL"):
                    print(f"test {n} ... FAILED")
                    status = 101
                else:
                    print(f"test {n} ... ok")
            sys.exit(status)
            """
        )
        base_bin = self.root / "base_bin"
        heavy_bin = self.root / "heavy_bin"
        for p in (base_bin, heavy_bin):
            p.write_text(stub_script, encoding="utf-8")
            p.chmod(0o755)
        base_sha = shard.sha256_file(base_bin)
        heavy_sha = shard.sha256_file(heavy_bin)

        base_names = [
            "tests::heavy_a",
            "tests::heavy_b",
            "tests::light_1",
            "tests::light_2",
            "tests::light_3",
            "tests::light_4",
            "v3::financial_session::tests::skip_me",
        ]
        heavy_names = ["tests::heavy_a", "tests::heavy_b"]
        weights = self.root / "dual-weights.tsv"
        weights.write_text(
            "20.0\ttests::heavy_a\n"
            "18.0\ttests::heavy_b\n"
            "3.0\ttests::light_1\n"
            "3.0\ttests::light_2\n"
            "2.0\ttests::light_3\n"
            "1.0\ttests::light_4\n",
            encoding="utf-8",
        )
        route_log = self.root / "route.log"
        env = dict(
            self.env,
            STUB_ROLE_base_bin="BASE",
            STUB_ROLE_heavy_bin="HEAVY",
            STUB_NAMES_BASE=",".join(base_names),
            STUB_NAMES_HEAVY=",".join(heavy_names),
            STUB_ROUTE_LOG=str(route_log),
            RUST_TEST_THREADS="4",
        )
        dirs: list[str] = []
        for idx in range(2):
            out_dir = self.root / f"dual-shard-{idx}"
            done = subprocess.run(
                [
                    sys.executable,
                    str(SCRIPT),
                    "run",
                    "--index",
                    str(idx),
                    "--count",
                    "2",
                    "--weights",
                    str(weights),
                    "--out",
                    str(out_dir),
                    "--skip",
                    "v3::financial_session",
                    "--prebuilt-bin",
                    str(base_bin),
                    "--expected-binary-sha256",
                    base_sha,
                    "--heavy-prebuilt-bin",
                    str(heavy_bin),
                    "--expected-heavy-binary-sha256",
                    heavy_sha,
                    "--light-weight-scale",
                    "3.5",
                ],
                cwd=self.root,
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertEqual(done.returncode, 0, done.stderr)
            self.assertIn("heavy=2 light_scale=3.5", done.stdout)
            dirs.append(str(out_dir))

        verified = self.verify(2, dirs)
        self.assertEqual(verified.returncode, 0, verified.stderr)
        self.assertIn("shard_union total=6 ok=6 ignored=0 failed=0", verified.stdout)

        routes = [tuple(line.split("\t")) for line in route_log.read_text(encoding="utf-8").splitlines()]
        self.assertEqual(len(routes), 6)
        by_test = {name: role for role, name in routes}
        self.assertEqual(by_test["tests::heavy_a"], "HEAVY")
        self.assertEqual(by_test["tests::heavy_b"], "HEAVY")
        for ln in ("tests::light_1", "tests::light_2", "tests::light_3", "tests::light_4"):
            self.assertEqual(by_test[ln], "BASE")

        # Non-head-start dual-bin branch (RUST_TEST_THREADS=1) routes both heavy and light cleanly
        seq_log = self.root / "route-seq.log"
        seq_done = subprocess.run(
            [
                sys.executable,
                str(SCRIPT),
                "run",
                "--index",
                "0",
                "--count",
                "1",
                "--weights",
                str(weights),
                "--out",
                str(self.root / "dual-seq"),
                "--skip",
                "v3::financial_session",
                "--prebuilt-bin",
                str(base_bin),
                "--expected-binary-sha256",
                base_sha,
                "--heavy-prebuilt-bin",
                str(heavy_bin),
                "--expected-heavy-binary-sha256",
                heavy_sha,
                "--light-weight-scale",
                "3.5",
            ],
            cwd=self.root,
            env=dict(env, RUST_TEST_THREADS="1", STUB_ROUTE_LOG=str(seq_log)),
            capture_output=True,
            text=True,
        )
        self.assertEqual(seq_done.returncode, 0, seq_done.stderr)
        self.assertNotIn("shard_head_start", seq_done.stdout)
        seq_routes = [tuple(line.split("\t")) for line in seq_log.read_text(encoding="utf-8").splitlines()]
        self.assertEqual(len(seq_routes), 6)
        seq_by_test = {name: role for role, name in seq_routes}
        self.assertEqual(seq_by_test["tests::heavy_a"], "HEAVY")
        self.assertEqual(seq_by_test["tests::heavy_b"], "HEAVY")
        for ln in ("tests::light_1", "tests::light_2", "tests::light_3", "tests::light_4"):
            self.assertEqual(seq_by_test[ln], "BASE")

        # Heavy test not in base set must fail closed
        non_subset = subprocess.run(
            [
                sys.executable,
                str(SCRIPT),
                "run",
                "--index",
                "0",
                "--count",
                "1",
                "--weights",
                str(weights),
                "--out",
                str(self.root / "dual-non-subset"),
                "--prebuilt-bin",
                str(base_bin),
                "--expected-binary-sha256",
                base_sha,
                "--heavy-prebuilt-bin",
                str(heavy_bin),
                "--expected-heavy-binary-sha256",
                heavy_sha,
            ],
            cwd=self.root,
            env=dict(env, STUB_NAMES_HEAVY="tests::heavy_a,tests::phantom_only_in_heavy"),
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(non_subset.returncode, 0)
        self.assertIn("Heavy binary tests not subset of base", non_subset.stderr)

        # Light weight scale without heavy binary rejected
        bad_scale = subprocess.run(
            [
                sys.executable,
                str(SCRIPT),
                "run",
                "--index",
                "0",
                "--count",
                "1",
                "--weights",
                str(weights),
                "--out",
                str(self.root / "dual-bad-scale"),
                "--prebuilt-bin",
                str(base_bin),
                "--expected-binary-sha256",
                base_sha,
                "--light-weight-scale",
                "3.5",
            ],
            cwd=self.root,
            env=env,
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(bad_scale.returncode, 0)
        self.assertIn("Invalid light weight scale", bad_scale.stderr)

        # Heavy binary mutation after --exact fails closed
        mutated_heavy = subprocess.run(
            [
                sys.executable,
                str(SCRIPT),
                "run",
                "--index",
                "0",
                "--count",
                "1",
                "--weights",
                str(weights),
                "--out",
                str(self.root / "dual-mutated-heavy"),
                "--prebuilt-bin",
                str(base_bin),
                "--expected-binary-sha256",
                base_sha,
                "--heavy-prebuilt-bin",
                str(heavy_bin),
                "--expected-heavy-binary-sha256",
                heavy_sha,
            ],
            cwd=self.root,
            env=dict(env, STUB_MUTATE_HEAVY="1"),
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(mutated_heavy.returncode, 0)
        self.assertIn("after --exact (heavy)", mutated_heavy.stderr)

    def test_dual_prebuilt_recovers_full_threads_for_rest_light_after_head_finishes(self) -> None:
        stub_script = textwrap.dedent(
            """\
            #!/usr/bin/env python3
            import os, sys, time
            role = os.environ[f"STUB_ROLE_{os.path.basename(__file__)}"]
            names = os.environ[f"STUB_NAMES_{role}"].split(",")
            rest = sys.argv[1:]
            if "--list" in rest:
                for n in names:
                    print(f"{n}: test")
                sys.exit(0)
            assert rest[0] == "--exact", rest
            # Make rest_heavy wait slightly so head finishes before rest_light starts
            if role == "HEAVY" and len(rest[1:]) == 1 and rest[1] == "tests::heavy_other":
                time.sleep(0.15)
            log_path = os.environ["STUB_THR_LOG"]
            with open(log_path, "a", encoding="utf-8") as f:
                f.write(f"{role}\t{os.environ.get('RUST_TEST_THREADS', '')}\t{','.join(rest[1:])}\\n")
            for n in rest[1:]:
                print(f"test {n} ... ok")
            """
        )
        base_bin = self.root / "base_thr_bin"
        heavy_bin = self.root / "heavy_thr_bin"
        for p in (base_bin, heavy_bin):
            p.write_text(stub_script, encoding="utf-8")
            p.chmod(0o755)
        base_sha = shard.sha256_file(base_bin)
        heavy_sha = shard.sha256_file(heavy_bin)

        light_names = [f"tests::light_{i:02d}" for i in range(15)]
        heavy_names = ["tests::heavy_head", "tests::heavy_other"]
        base_names = heavy_names + light_names
        weights = self.root / "thr-weights.tsv"
        weights.write_text(
            "20.0\ttests::heavy_head\n15.0\ttests::heavy_other\n"
            + "".join(f"1.0\t{n}\n" for n in light_names),
            encoding="utf-8",
        )
        thr_log = self.root / "thr.log"
        env = dict(
            self.env,
            STUB_ROLE_base_thr_bin="BASE",
            STUB_ROLE_heavy_thr_bin="HEAVY",
            STUB_NAMES_BASE=",".join(base_names),
            STUB_NAMES_HEAVY=",".join(heavy_names),
            STUB_THR_LOG=str(thr_log),
            RUST_TEST_THREADS="4",
        )
        done = subprocess.run(
            [
                sys.executable,
                str(SCRIPT),
                "run",
                "--index",
                "0",
                "--count",
                "1",
                "--weights",
                str(weights),
                "--out",
                str(self.root / "thr-shard-0"),
                "--prebuilt-bin",
                str(base_bin),
                "--expected-binary-sha256",
                base_sha,
                "--heavy-prebuilt-bin",
                str(heavy_bin),
                "--expected-heavy-binary-sha256",
                heavy_sha,
                "--light-weight-scale",
                "3.5",
            ],
            cwd=self.root,
            env=env,
            capture_output=True,
            text=True,
        )
        self.assertEqual(done.returncode, 0, done.stderr)
        rows = [line.split("\t") for line in thr_log.read_text(encoding="utf-8").splitlines()]
        base_rows = [r for r in rows if r[0] == "BASE"]
        self.assertEqual(len(base_rows), 1)
        self.assertEqual(base_rows[0][1], "4")
        self.assertEqual(sorted(base_rows[0][2].split(",")), sorted(light_names))

        # Two-batch split path: head finishes during first 1/3 batch (threads=3), tail 2/3 upgrades to threads=4
        split_stub = self.root / "split_thr_bin"
        split_stub.write_text(
            textwrap.dedent(
                """\
                #!/usr/bin/env python3
                import os, sys, time
                names = os.environ["STUB_NAMES"].split(",")
                rest = sys.argv[1:]
                if "--list" in rest:
                    for n in names:
                        print(f"{n}: test")
                    sys.exit(0)
                assert rest[0] == "--exact", rest
                thr = os.environ.get("RUST_TEST_THREADS", "")
                if rest[1:] == ["tests::heavy_head"]:
                    time.sleep(0.05)
                elif thr == "3":
                    time.sleep(0.15)
                with open(os.environ["STUB_SPLIT_LOG"], "a", encoding="utf-8") as f:
                    f.write(f"{thr}\t{','.join(rest[1:])}\\n")
                for n in rest[1:]:
                    print(f"test {n} ... ok")
                """
            ),
            encoding="utf-8",
        )
        split_stub.chmod(0o755)
        split_sha = shard.sha256_file(split_stub)
        split_names = ["tests::heavy_head"] + light_names
        split_log = self.root / "split-thr.log"
        done2 = subprocess.run(
            [
                sys.executable,
                str(SCRIPT),
                "run",
                "--index",
                "0",
                "--count",
                "1",
                "--weights",
                str(weights),
                "--out",
                str(self.root / "thr-split-0"),
                "--prebuilt-bin",
                str(split_stub),
                "--expected-binary-sha256",
                split_sha,
            ],
            cwd=self.root,
            env=dict(self.env, STUB_NAMES=",".join(split_names), STUB_SPLIT_LOG=str(split_log), RUST_TEST_THREADS="4"),
            capture_output=True,
            text=True,
        )
        self.assertEqual(done2.returncode, 0, done2.stderr)
        srows = [line.split("\t") for line in split_log.read_text(encoding="utf-8").splitlines()]
        light_batches = [r for r in srows if r[1] != "tests::heavy_head"]
        self.assertEqual(len(light_batches), 2)
        self.assertEqual([r[0] for r in light_batches], ["3", "4"])
        executed_light = [n for r in light_batches for n in r[1].split(",")]
        self.assertEqual(sorted(executed_light), sorted(light_names))

        # Two-batch split non-zero exit propagation (first batch fails -> second batch still runs, rc propagates)
        fail_stub = self.root / "split_fail_bin"
        fail_stub.write_text(
            textwrap.dedent(
                """\
                #!/usr/bin/env python3
                import os, sys, time
                names = os.environ["STUB_NAMES"].split(",")
                fail_target = os.environ["STUB_FAIL_TARGET"]
                rest = sys.argv[1:]
                if "--list" in rest:
                    for n in names:
                        print(f"{n}: test")
                    sys.exit(0)
                assert rest[0] == "--exact", rest
                thr = os.environ.get("RUST_TEST_THREADS", "")
                if rest[1:] == ["tests::heavy_head"]:
                    time.sleep(0.05)
                elif thr == "3":
                    time.sleep(0.15)
                with open(os.environ["STUB_FAIL_LOG"], "a", encoding="utf-8") as f:
                    f.write(f"{thr}\t{','.join(rest[1:])}\\n")
                failed = False
                for n in rest[1:]:
                    if n == fail_target:
                        print(f"test {n} ... FAILED")
                        failed = True
                    else:
                        print(f"test {n} ... ok")
                sys.exit(101 if failed else 0)
                """
            ),
            encoding="utf-8",
        )
        fail_stub.chmod(0o755)
        fail_sha = shard.sha256_file(fail_stub)
        for fail_idx, fail_target in enumerate((light_names[0], light_names[-1])):
            fail_log = self.root / f"split-fail-{fail_idx}.log"
            res_fail = subprocess.run(
                [
                    sys.executable,
                    str(SCRIPT),
                    "run",
                    "--index",
                    "0",
                    "--count",
                    "1",
                    "--weights",
                    str(weights),
                    "--out",
                    str(self.root / f"thr-split-fail-{fail_idx}"),
                    "--prebuilt-bin",
                    str(fail_stub),
                    "--expected-binary-sha256",
                    fail_sha,
                ],
                cwd=self.root,
                env=dict(
                    self.env,
                    STUB_NAMES=",".join(split_names),
                    STUB_FAIL_TARGET=fail_target,
                    STUB_FAIL_LOG=str(fail_log),
                    RUST_TEST_THREADS="4",
                ),
                capture_output=True,
                text=True,
            )
            self.assertEqual(res_fail.returncode, 101, res_fail.stderr)
            frows = [line.split("\t") for line in fail_log.read_text(encoding="utf-8").splitlines()]
            flight = [r for r in frows if r[1] != "tests::heavy_head"]
            self.assertEqual(len(flight), 2)
            self.assertEqual([r[0] for r in flight], ["3", "4"])
            self.assertEqual(sorted(n for r in flight for n in r[1].split(",")), sorted(light_names))

    def test_head_start_orders_light_heaviest_first_and_recovers_after_multi_chunk_even_for_heavy_head(self) -> None:
        # 60 light tests with heaviest ones alphabetically at the end (z_slow_*), and head_weight=95.0 >= 40.0
        light_fast = [f"tests::a_fast_{i:02d}" for i in range(54)]
        light_slow = [f"tests::z_slow_{i:02d}" for i in range(6)]
        light_names = light_fast + light_slow
        weights = self.root / "multi-weights.tsv"
        lines = ["95.00\ttests::very_heavy_head"]
        lines += [f"8.00\t{n}" for n in light_slow]
        lines += [f"0.10\t{n}" for n in light_fast]
        weights.write_text("\n".join(lines) + "\n", encoding="utf-8")

        stub = self.root / "multi_chunk_stub"
        stub.write_text(
            textwrap.dedent(
                """\
                #!/usr/bin/env python3
                import os, sys, time
                names = os.environ["STUB_NAMES"].split(",")
                rest = sys.argv[1:]
                if "--list" in rest:
                    for n in names:
                        print(f"{n}: test")
                    sys.exit(0)
                assert rest[0] == "--exact", rest
                thr = os.environ.get("RUST_TEST_THREADS", "")
                if rest[1:] == ["tests::very_heavy_head"]:
                    time.sleep(0.22)
                elif thr == "3":
                    time.sleep(0.12)
                with open(os.environ["STUB_MULTI_LOG"], "a", encoding="utf-8") as f:
                    f.write(f"{thr}\t{','.join(rest[1:])}\\n")
                for n in rest[1:]:
                    print(f"test {n} ... ok")
                """
            ),
            encoding="utf-8",
        )
        stub.chmod(0o755)
        stub_sha = shard.sha256_file(stub)
        all_names = ["tests::very_heavy_head"] + light_names
        mlog = self.root / "multi-chunk.log"
        res = subprocess.run(
            [
                sys.executable,
                str(SCRIPT),
                "run",
                "--index",
                "0",
                "--count",
                "1",
                "--weights",
                str(weights),
                "--out",
                str(self.root / "multi-out"),
                "--prebuilt-bin",
                str(stub),
                "--expected-binary-sha256",
                stub_sha,
            ],
            cwd=self.root,
            env=dict(self.env, STUB_NAMES=",".join(all_names), STUB_MULTI_LOG=str(mlog), RUST_TEST_THREADS="4"),
            capture_output=True,
            text=True,
        )
        self.assertEqual(res.returncode, 0, res.stderr)
        rows = [line.split("\t") for line in mlog.read_text(encoding="utf-8").splitlines()]
        light_batches = [r for r in rows if r[1] != "tests::very_heavy_head"]
        # 60 tests -> chunk=20; 2 chunks at threads=3 (0.24s > head 0.22s), then remaining 20 merged at threads=4
        self.assertEqual([r[0] for r in light_batches], ["3", "3", "4"])
        first_batch = light_batches[0][1].split(",")
        self.assertEqual(first_batch[:6], sorted(light_slow))
        self.assertEqual(sorted(n for r in light_batches for n in r[1].split(",")), sorted(light_names))

    def test_plan_order_weight_desc_preserves_partition_and_sorts_heaviest_first(self) -> None:
        weights = self.root / "plan-order-weights.tsv"
        weights.write_text(
            "20.0\ttests::a_head\n"
            "14.0\ttests::z_second\n"
            "6.0\ttests::m_mid_b\n"
            "6.0\ttests::m_mid_a\n"
            "0.1\ttests::b_fast\n",
            encoding="utf-8",
        )
        all_names = [
            "tests::a_head",
            "tests::b_fast",
            "tests::m_mid_a",
            "tests::m_mid_b",
            "tests::u_unknown",
            "tests::z_second",
        ]
        stdin_text = "\n".join(all_names) + "\n"
        name_union: list[str] = []
        desc_union: list[str] = []
        for idx in range(2):
            p_name = subprocess.run(
                [sys.executable, str(SCRIPT), "plan", "--index", str(idx), "--count", "2", "--weights", str(weights)],
                input=stdin_text,
                capture_output=True,
                text=True,
                check=True,
            )
            p_desc = subprocess.run(
                [
                    sys.executable,
                    str(SCRIPT),
                    "plan",
                    "--index",
                    str(idx),
                    "--count",
                    "2",
                    "--weights",
                    str(weights),
                    "--order",
                    "weight-desc",
                ],
                input=stdin_text,
                capture_output=True,
                text=True,
                check=True,
            )
            by_name = p_name.stdout.splitlines()
            by_desc = p_desc.stdout.splitlines()
            self.assertEqual(sorted(by_desc), by_name)
            name_union.extend(by_name)
            desc_union.extend(by_desc)
        self.assertEqual(sorted(name_union), sorted(all_names))
        self.assertEqual(sorted(desc_union), sorted(all_names))
        # Single-shard order check: known heavy -> tie-broken mid -> unknown (median=6.0) -> light
        p_all = subprocess.run(
            [
                sys.executable,
                str(SCRIPT),
                "plan",
                "--index",
                "0",
                "--count",
                "1",
                "--weights",
                str(weights),
                "--order",
                "weight-desc",
            ],
            input=stdin_text,
            capture_output=True,
            text=True,
            check=True,
        )
        self.assertEqual(
            p_all.stdout.splitlines(),
            [
                "tests::a_head",
                "tests::z_second",
                "tests::m_mid_a",
                "tests::m_mid_b",
                "tests::u_unknown",
                "tests::b_fast",
            ],
        )

    def test_dual_prebuilt_adaptive_chunks_rest_heavy_and_upgrades_to_full_threads(self) -> None:
        # 24 rest_heavy items with top heavy tests exceeding chunk weight budget, plus 4 rest_light items.
        # Chunk 1 takes only the top items meeting chunk_budget at threads=3; while chunk 1 runs, head finishes,
        # so the remaining rest_heavy items immediately merge into a single threads=4 batch, followed by rest_light at threads=4.
        heavy_top = [f"tests::heavy_top_{i:02d}" for i in range(4)]
        heavy_tail = [f"tests::heavy_tail_{i:02d}" for i in range(20)]
        rest_heavy = heavy_top + heavy_tail
        light_names = [f"tests::light_{i:02d}" for i in range(4)]
        heavy_names = ["tests::heavy_head"] + rest_heavy
        base_names = heavy_names + light_names

        weights = self.root / "heavy-adaptive-weights.tsv"
        lines = ["25.00\ttests::heavy_head"]
        lines += [f"12.00\t{n}" for n in heavy_top]
        lines += [f"1.00\t{n}" for n in heavy_tail]
        lines += [f"0.20\t{n}" for n in light_names]
        weights.write_text("\n".join(lines) + "\n", encoding="utf-8")

        stub_script = textwrap.dedent(
            """\
            #!/usr/bin/env python3
            import os, sys, time
            role = os.environ[f"STUB_ROLE_{os.path.basename(__file__)}"]
            names = os.environ[f"STUB_NAMES_{role}"].split(",")
            fail_target = os.environ.get("STUB_FAIL_TARGET", "")
            rest = sys.argv[1:]
            if "--list" in rest:
                for n in names:
                    print(f"{n}: test")
                sys.exit(0)
            assert rest[0] == "--exact", rest
            thr = os.environ.get("RUST_TEST_THREADS", "")
            if rest[1:] == ["tests::heavy_head"]:
                time.sleep(0.05)
            elif role == "HEAVY" and thr == "3":
                time.sleep(0.18)
            with open(os.environ["STUB_ADAPTIVE_LOG"], "a", encoding="utf-8") as f:
                f.write(f"{role}\t{thr}\t{','.join(rest[1:])}\\n")
            failed = False
            for n in rest[1:]:
                if fail_target and n == fail_target:
                    print(f"test {n} ... FAILED")
                    failed = True
                else:
                    print(f"test {n} ... ok")
            sys.exit(101 if failed else 0)
            """
        )
        base_bin = self.root / "base_adapt_bin"
        heavy_bin = self.root / "heavy_adapt_bin"
        for p in (base_bin, heavy_bin):
            p.write_text(stub_script, encoding="utf-8")
            p.chmod(0o755)
        base_sha = shard.sha256_file(base_bin)
        heavy_sha = shard.sha256_file(heavy_bin)

        alog = self.root / "adaptive-heavy.log"
        env = dict(
            self.env,
            STUB_ROLE_base_adapt_bin="BASE",
            STUB_ROLE_heavy_adapt_bin="HEAVY",
            STUB_NAMES_BASE=",".join(base_names),
            STUB_NAMES_HEAVY=",".join(heavy_names),
            STUB_ADAPTIVE_LOG=str(alog),
            RUST_TEST_THREADS="4",
        )
        res = subprocess.run(
            [
                sys.executable,
                str(SCRIPT),
                "run",
                "--index",
                "0",
                "--count",
                "1",
                "--weights",
                str(weights),
                "--out",
                str(self.root / "adaptive-heavy-out"),
                "--prebuilt-bin",
                str(base_bin),
                "--expected-binary-sha256",
                base_sha,
                "--heavy-prebuilt-bin",
                str(heavy_bin),
                "--expected-heavy-binary-sha256",
                heavy_sha,
            ],
            cwd=self.root,
            env=env,
            capture_output=True,
            text=True,
        )
        self.assertEqual(res.returncode, 0, res.stderr)
        rows = [line.split("\t") for line in alog.read_text(encoding="utf-8").splitlines()]
        heavy_rest_rows = [r for r in rows if r[0] == "HEAVY" and r[2] != "tests::heavy_head"]
        base_rows = [r for r in rows if r[0] == "BASE"]
        # first_w=12.0 * 3 = 36.0 -> first 3 items (36.0 >= 36.0) run at threads=3, then remaining 21 run at threads=4
        self.assertEqual([r[1] for r in heavy_rest_rows], ["3", "4"])
        self.assertEqual(heavy_rest_rows[0][2].split(","), heavy_top[:3])
        self.assertEqual(len(heavy_rest_rows[1][2].split(",")), 21)
        self.assertEqual(sorted(n for r in heavy_rest_rows for n in r[2].split(",")), sorted(rest_heavy))
        self.assertEqual(len(base_rows), 1)
        self.assertEqual(base_rows[0][1], "4")
        self.assertEqual(sorted(base_rows[0][2].split(",")), sorted(light_names))

        # Failure in first rest_heavy chunk still runs remaining rest_heavy + rest_light and propagates rc=101
        flog = self.root / "adaptive-heavy-fail.log"
        res_fail = subprocess.run(
            [
                sys.executable,
                str(SCRIPT),
                "run",
                "--index",
                "0",
                "--count",
                "1",
                "--weights",
                str(weights),
                "--out",
                str(self.root / "adaptive-heavy-fail-out"),
                "--prebuilt-bin",
                str(base_bin),
                "--expected-binary-sha256",
                base_sha,
                "--heavy-prebuilt-bin",
                str(heavy_bin),
                "--expected-heavy-binary-sha256",
                heavy_sha,
            ],
            cwd=self.root,
            env=dict(env, STUB_ADAPTIVE_LOG=str(flog), STUB_FAIL_TARGET=heavy_top[0]),
            capture_output=True,
            text=True,
        )
        self.assertEqual(res_fail.returncode, 101, res_fail.stderr)
        frows = [line.split("\t") for line in flog.read_text(encoding="utf-8").splitlines()]
        f_heavy = [r for r in frows if r[0] == "HEAVY" and r[2] != "tests::heavy_head"]
        f_base = [r for r in frows if r[0] == "BASE"]
        self.assertEqual([r[1] for r in f_heavy], ["3", "4"])
        self.assertEqual(sorted(n for r in f_heavy for n in r[2].split(",")), sorted(rest_heavy))
        self.assertEqual(sorted(n for r in f_base for n in r[2].split(",")), sorted(light_names))

    def test_tests_file_dual_bin_routing_and_fail_closed_guards(self) -> None:
        stub_script = textwrap.dedent(
            """\
            #!/usr/bin/env python3
            import os, sys
            role = os.environ[f"STUB_ROLE_{os.path.basename(__file__)}"]
            names = os.environ[f"STUB_NAMES_{role}"].split(",")
            rest = sys.argv[1:]
            if "--list" in rest:
                for n in names:
                    print(f"{n}: test")
                sys.exit(0)
            assert rest[0] == "--exact", rest
            log_path = os.environ.get("STUB_TF_LOG")
            if log_path:
                with open(log_path, "a", encoding="utf-8") as f:
                    for n in rest[1:]:
                        f.write(f"{role}\t{n}\\n")
            for n in rest[1:]:
                print(f"test {n} ... ok")
            sys.exit(0)
            """
        )
        full_bin = self.root / "tf_full_bin"
        heavy_bin = self.root / "tf_heavy_bin"
        for p in (full_bin, heavy_bin):
            p.write_text(stub_script, encoding="utf-8")
            p.chmod(0o755)
        full_sha = shard.sha256_file(full_bin)
        heavy_sha = shard.sha256_file(heavy_bin)

        full_names = ["a::base_1", "n::heavy_1", "n::heavy_2", "n::light_1", "n::skip_1488"]
        heavy_names = ["a::base_1", "n::heavy_1", "n::heavy_2", "n::skip_1488"]
        run_names = ["n::heavy_1", "n::heavy_2", "n::light_1"]
        tf = self.root / "delta-run.txt"
        tf.write_text("\n".join(run_names) + "\n", encoding="utf-8")
        weights = self.root / "tf-weights.tsv"
        weights.write_text("15.0\tn::heavy_1\n12.0\tn::heavy_2\n0.2\tn::light_1\n", encoding="utf-8")
        tf_log = self.root / "tf-route.log"
        env = dict(
            self.env,
            STUB_ROLE_tf_full_bin="FULL",
            STUB_ROLE_tf_heavy_bin="HEAVY",
            STUB_NAMES_FULL=",".join(full_names),
            STUB_NAMES_HEAVY=",".join(heavy_names),
            STUB_TF_LOG=str(tf_log),
            RUST_TEST_THREADS="4",
        )
        dirs: list[str] = []
        for idx in range(2):
            out_dir = self.root / f"tf-shard-{idx}"
            res = subprocess.run(
                [
                    sys.executable,
                    str(SCRIPT),
                    "run",
                    "--index",
                    str(idx),
                    "--count",
                    "2",
                    "--weights",
                    str(weights),
                    "--out",
                    str(out_dir),
                    "--tests-file",
                    str(tf),
                    "--prebuilt-bin",
                    str(full_bin),
                    "--expected-binary-sha256",
                    full_sha,
                    "--heavy-prebuilt-bin",
                    str(heavy_bin),
                    "--expected-heavy-binary-sha256",
                    heavy_sha,
                    "--light-weight-scale",
                    "2.5",
                ],
                cwd=self.root,
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertEqual(res.returncode, 0, res.stderr)
            dirs.append(str(out_dir))
        verified = self.verify(2, dirs)
        self.assertEqual(verified.returncode, 0, verified.stderr)
        self.assertIn("shard_union total=3 ok=3 ignored=0 failed=0", verified.stdout)
        routed = dict(line.split("\t")[::-1] for line in tf_log.read_text(encoding="utf-8").splitlines())
        self.assertEqual(routed, {"n::heavy_1": "HEAVY", "n::heavy_2": "HEAVY", "n::light_1": "FULL"})

        # Missing test in prebuilt binary fails closed
        bad_tf = self.root / "bad-missing.txt"
        bad_tf.write_text("n::heavy_1\nn::missing_test\n", encoding="utf-8")
        res_miss = subprocess.run(
            [
                sys.executable, str(SCRIPT), "run", "--index", "0", "--count", "1",
                "--weights", str(weights), "--out", str(self.root / "tf-miss"),
                "--tests-file", str(bad_tf),
                "--prebuilt-bin", str(full_bin), "--expected-binary-sha256", full_sha,
            ],
            cwd=self.root, env=env, capture_output=True, text=True,
        )
        self.assertNotEqual(res_miss.returncode, 0)
        self.assertIn("Tests file entries missing from prebuilt binary", res_miss.stderr)

        # Unsorted tests file fails closed
        unsorted_tf = self.root / "bad-unsorted.txt"
        unsorted_tf.write_text("n::light_1\nn::heavy_1\n", encoding="utf-8")
        res_unsort = subprocess.run(
            [
                sys.executable, str(SCRIPT), "run", "--index", "0", "--count", "1",
                "--weights", str(weights), "--out", str(self.root / "tf-unsort"),
                "--tests-file", str(unsorted_tf),
                "--prebuilt-bin", str(full_bin), "--expected-binary-sha256", full_sha,
            ],
            cwd=self.root, env=env, capture_output=True, text=True,
        )
        self.assertNotEqual(res_unsort.returncode, 0)
        self.assertIn("Unsorted or duplicate tests file", res_unsort.stderr)

        # Combining --tests-file with --skip fails closed
        res_skip = subprocess.run(
            [
                sys.executable, str(SCRIPT), "run", "--index", "0", "--count", "1",
                "--weights", str(weights), "--out", str(self.root / "tf-skip"),
                "--tests-file", str(tf), "--skip", "foo",
                "--prebuilt-bin", str(full_bin), "--expected-binary-sha256", full_sha,
            ],
            cwd=self.root, env=env, capture_output=True, text=True,
        )
        self.assertNotEqual(res_skip.returncode, 0)
        self.assertIn("Invalid tests file configuration", res_skip.stderr)

        # Phantom test in heavy binary fails closed even if absent from tests-file
        res_phantom = subprocess.run(
            [
                sys.executable, str(SCRIPT), "run", "--index", "0", "--count", "1",
                "--weights", str(weights), "--out", str(self.root / "tf-phantom"),
                "--tests-file", str(tf),
                "--prebuilt-bin", str(full_bin), "--expected-binary-sha256", full_sha,
                "--heavy-prebuilt-bin", str(heavy_bin), "--expected-heavy-binary-sha256", heavy_sha,
            ],
            cwd=self.root,
            env=dict(env, STUB_NAMES_HEAVY="n::heavy_1,n::phantom_only_heavy"),
            capture_output=True, text=True,
        )
        self.assertNotEqual(res_phantom.returncode, 0)
        self.assertIn("Heavy binary tests not subset of base", res_phantom.stderr)

    def test_two_wave_threshold_runs_heavy_then_light_at_full_threads_and_rejects_bad_args(self) -> None:
        stub_script = textwrap.dedent(
            """\
            #!/usr/bin/env python3
            import os, sys
            names = os.environ["STUB_TW_NAMES"].split(",")
            rest = sys.argv[1:]
            if "--list" in rest:
                for n in names:
                    print(f"{n}: test")
                sys.exit(0)
            assert rest[0] == "--exact", rest
            log_path = os.environ["STUB_TW_LOG"]
            with open(log_path, "a", encoding="utf-8") as f:
                f.write(f"{os.environ.get('RUST_TEST_THREADS', '')}\\t{','.join(rest[1:])}\\n")
            fail_name = os.environ.get("STUB_TW_FAIL", "")
            rc = 0
            for n in rest[1:]:
                if n == fail_name:
                    print(f"test {n} ... FAILED")
                    rc = 101
                else:
                    print(f"test {n} ... ok")
            sys.exit(rc)
            """
        )
        prebuilt = self.root / "tw_bin"
        prebuilt.write_text(stub_script, encoding="utf-8")
        prebuilt.chmod(0o755)
        sha = shard.sha256_file(prebuilt)

        all_names = [
            "e::heavy_a",
            "e::heavy_b",
            "e::heavy_c",
            "e::light_1",
            "e::light_2",
        ]
        weights = self.root / "tw-weights.tsv"
        weights.write_text(
            "15.0\te::heavy_a\n13.0\te::heavy_b\n12.5\te::heavy_c\n0.2\te::light_1\n0.1\te::light_2\n",
            encoding="utf-8",
        )
        tw_log = self.root / "tw.log"
        env = dict(
            self.env,
            STUB_TW_NAMES=",".join(all_names),
            STUB_TW_LOG=str(tw_log),
            RUST_TEST_THREADS="4",
        )
        out_dir = self.root / "tw-ok"
        res = subprocess.run(
            [
                sys.executable, str(SCRIPT), "run",
                "--index", "0", "--count", "1",
                "--weights", str(weights),
                "--out", str(out_dir),
                "--prebuilt-bin", str(prebuilt),
                "--expected-binary-sha256", sha,
                "--two-wave-threshold", "2.0",
            ],
            cwd=self.root, env=env, capture_output=True, text=True,
        )
        self.assertEqual(res.returncode, 0, res.stderr)
        self.assertIn("shard_two_wave index=0 threshold=2.00 heavy=3 light=2 threads=4", res.stdout)
        self.assertNotIn("shard_head_start", res.stdout)
        waves = [line.split("\t") for line in tw_log.read_text(encoding="utf-8").splitlines()]
        self.assertEqual(len(waves), 2)
        self.assertEqual(waves[0][0], "4")
        self.assertEqual(waves[1][0], "4")
        self.assertEqual(waves[0][1].split(","), ["e::heavy_a", "e::heavy_b", "e::heavy_c"])
        self.assertEqual(waves[1][1].split(","), ["e::light_1", "e::light_2"])
        verified = self.verify(1, [str(out_dir)])
        self.assertEqual(verified.returncode, 0, verified.stderr)
        self.assertIn("shard_union total=5 ok=5 ignored=0 failed=0", verified.stdout)

        # Wave 1 failure still propagates non-zero exit code
        res_fail = subprocess.run(
            [
                sys.executable, str(SCRIPT), "run",
                "--index", "0", "--count", "1",
                "--weights", str(weights),
                "--out", str(self.root / "tw-fail"),
                "--prebuilt-bin", str(prebuilt),
                "--expected-binary-sha256", sha,
                "--two-wave-threshold", "2.0",
            ],
            cwd=self.root, env=dict(env, STUB_TW_FAIL="e::heavy_b"), capture_output=True, text=True,
        )
        self.assertEqual(res_fail.returncode, 101)

        # Bad threshold <= 0 fails closed
        res_zero = subprocess.run(
            [
                sys.executable, str(SCRIPT), "run",
                "--index", "0", "--count", "1",
                "--weights", str(weights),
                "--out", str(self.root / "tw-zero"),
                "--prebuilt-bin", str(prebuilt),
                "--expected-binary-sha256", sha,
                "--two-wave-threshold", "0",
            ],
            cwd=self.root, env=env, capture_output=True, text=True,
        )
        self.assertNotEqual(res_zero.returncode, 0)
        self.assertIn("Invalid two-wave threshold", res_zero.stderr)

        # --two-wave-threshold without --prebuilt-bin fails closed
        res_nopre = subprocess.run(
            [
                sys.executable, str(SCRIPT), "run",
                "--index", "0", "--count", "1",
                "--weights", str(weights),
                "--out", str(self.root / "tw-nopre"),
                "--two-wave-threshold", "2.0",
            ],
            cwd=self.root, env=env, capture_output=True, text=True,
        )
        self.assertNotEqual(res_nopre.returncode, 0)
        self.assertIn("Invalid two-wave threshold", res_nopre.stderr)

        # Combining --two-wave-threshold with --heavy-prebuilt-bin fails closed
        res_combo = subprocess.run(
            [
                sys.executable, str(SCRIPT), "run",
                "--index", "0", "--count", "1",
                "--weights", str(weights),
                "--out", str(self.root / "tw-combo"),
                "--prebuilt-bin", str(prebuilt),
                "--expected-binary-sha256", sha,
                "--heavy-prebuilt-bin", str(prebuilt),
                "--expected-heavy-binary-sha256", sha,
                "--two-wave-threshold", "2.0",
            ],
            cwd=self.root, env=env, capture_output=True, text=True,
        )
        self.assertNotEqual(res_combo.returncode, 0)
        self.assertIn("Invalid two-wave threshold", res_combo.stderr)

        # Wave 2 failure also propagates non-zero exit code
        res_fail2 = subprocess.run(
            [
                sys.executable, str(SCRIPT), "run",
                "--index", "0", "--count", "1",
                "--weights", str(weights),
                "--out", str(self.root / "tw-fail-w2"),
                "--prebuilt-bin", str(prebuilt),
                "--expected-binary-sha256", sha,
                "--two-wave-threshold", "2.0",
            ],
            cwd=self.root, env=dict(env, STUB_TW_FAIL="e::light_2"), capture_output=True, text=True,
        )
        self.assertEqual(res_fail2.returncode, 101)

        # Negative / NaN / Inf thresholds fail closed
        for bad_val in ("-1.0", "nan", "inf", "-inf"):
            res_bad = subprocess.run(
                [
                    sys.executable, str(SCRIPT), "run",
                    "--index", "0", "--count", "1",
                    "--weights", str(weights),
                    "--out", str(self.root / f"tw-bad-{bad_val}"),
                    "--prebuilt-bin", str(prebuilt),
                    "--expected-binary-sha256", sha,
                    f"--two-wave-threshold={bad_val}",
                ],
                cwd=self.root, env=env, capture_output=True, text=True,
            )
            self.assertNotEqual(res_bad.returncode, 0, bad_val)
            self.assertIn("Invalid two-wave threshold", res_bad.stderr)

        # Single-empty-wave boundaries (all light or all heavy) still execute full set once
        for label, thresh, want_h, want_l in (("all-light", "99.0", 0, 5), ("all-heavy", "0.05", 5, 0)):
            single_log = self.root / f"tw-{label}.log"
            single_out = self.root / f"tw-{label}"
            res_single = subprocess.run(
                [
                    sys.executable, str(SCRIPT), "run",
                    "--index", "0", "--count", "1",
                    "--weights", str(weights),
                    "--out", str(single_out),
                    "--prebuilt-bin", str(prebuilt),
                    "--expected-binary-sha256", sha,
                    "--two-wave-threshold", thresh,
                ],
                cwd=self.root, env=dict(env, STUB_TW_LOG=str(single_log)), capture_output=True, text=True,
            )
            self.assertEqual(res_single.returncode, 0, res_single.stderr)
            self.assertIn(f"heavy={want_h} light={want_l}", res_single.stdout)
            lines = single_log.read_text(encoding="utf-8").splitlines()
            self.assertEqual(len(lines), 1)
            self.assertEqual(len(lines[0].split("\t")[1].split(",")), 5)
            ver_single = self.verify(1, [str(single_out)])
            self.assertEqual(ver_single.returncode, 0, ver_single.stderr)
            self.assertIn("shard_union total=5 ok=5 ignored=0 failed=0", ver_single.stdout)

    def test_dual_bin_light_head_stealing_and_post_head_two_wave(self):
        import hashlib

        heavy_bin = self.root / "stub-lh-heavy"
        light_bin = self.root / "stub-lh-light"
        heavy_tests = [
            "h::head_main",
            "h::heavy_1",
            "h::heavy_2",
            "h::heavy_3",
            "h::heavy_4",
        ]
        light_tests = [
            "z::slow_light_head",
            "z::slow_l1",
            "z::slow_l2",
            "z::slow_l3",
            "z::slow_l4",
            "a::fast_l1",
            "a::fast_l2",
        ]
        all_tests = heavy_tests + light_tests

        def make_stub(path: Path, listed: list[str], tag: str) -> str:
            path.write_text(
                "#!/usr/bin/env python3\n"
                "import os, sys, time\n"
                f"LISTED = {listed!r}\n"
                f"TAG = {tag!r}\n"
                "args = sys.argv[1:]\n"
                "if '--list' in args:\n"
                "    for n in LISTED:\n"
                "        print(f'{n}: test')\n"
                "    raise SystemExit(0)\n"
                "selected = [a for a in args if a != '--exact']\n"
                "sleep_map = {}\n"
                "for item in os.environ.get('STUB_SLEEP', '').split(','):\n"
                "    if '=' in item:\n"
                "        k, v = item.split('=', 1)\n"
                "        sleep_map[k] = float(v)\n"
                "for n in selected:\n"
                "    if n in sleep_map:\n"
                "        time.sleep(sleep_map[n])\n"
                "log = os.environ.get('STUB_LH_LOG')\n"
                "if log:\n"
                "    with open(log, 'a', encoding='utf-8') as f:\n"
                "        f.write(f\"{TAG}\\t{os.environ.get('RUST_TEST_THREADS', '')}\\t{','.join(selected)}\\n\")\n"
                "fail_name = os.environ.get('STUB_LH_FAIL', '')\n"
                "rc = 0\n"
                "for n in selected:\n"
                "    if n == fail_name:\n"
                "        print(f'test {n} ... FAILED', flush=True)\n"
                "        rc = 101\n"
                "    else:\n"
                "        print(f'test {n} ... ok', flush=True)\n"
                "raise SystemExit(rc)\n",
                encoding="utf-8",
            )
            path.chmod(0o755)
            return hashlib.sha256(path.read_bytes()).hexdigest()

        heavy_sha = make_stub(heavy_bin, heavy_tests, "heavy")
        light_sha = make_stub(light_bin, all_tests, "light")
        weights = self.root / "lh-weights.tsv"
        weights.write_text(
            "20.0\th::head_main\n"
            "6.0\th::heavy_1\n"
            "5.0\th::heavy_2\n"
            "4.0\th::heavy_3\n"
            "3.0\th::heavy_4\n"
            "1.5\tz::slow_light_head\n"
            "0.6\tz::slow_l1\n"
            "0.6\tz::slow_l2\n"
            "0.6\tz::slow_l3\n"
            "0.6\tz::slow_l4\n"
            "0.1\ta::fast_l1\n"
            "0.1\ta::fast_l2\n",
            encoding="utf-8",
        )
        base_env = dict(os.environ, RUST_TEST_THREADS="4")

        # Case 1: t_head finishes head_main quickly while rest_heavy sleeps -> t_head claims z::slow_light_head
        # and post-head_done rest_light splits >=2.0s wave1 (z::slow_l1..l4) before wave2 (a::fast_l1..l2).
        log1 = self.root / "lh-case1.log"
        out1 = self.root / "lh-case1"
        res1 = subprocess.run(
            [
                sys.executable, str(SCRIPT), "run",
                "--index", "0", "--count", "1",
                "--weights", str(weights),
                "--out", str(out1),
                "--prebuilt-bin", str(light_bin),
                "--expected-binary-sha256", light_sha,
                "--heavy-prebuilt-bin", str(heavy_bin),
                "--expected-heavy-binary-sha256", heavy_sha,
                "--light-weight-scale", "4.5",
            ],
            cwd=self.root,
            env=dict(base_env, STUB_LH_LOG=str(log1), STUB_SLEEP="h::heavy_1=0.35"),
            capture_output=True,
            text=True,
        )
        self.assertEqual(res1.returncode, 0, res1.stderr)
        self.assertIn("shard_light_head_start index=0 head=z::slow_light_head weight=6.75 threads=1", res1.stdout)
        entries1 = [line.split("\t") for line in log1.read_text(encoding="utf-8").splitlines()]
        light_entries1 = [(thr, items.split(",")) for tag, thr, items in entries1 if tag == "light"]
        self.assertIn(("1", ["z::slow_light_head"]), light_entries1)
        rest_light_batches = [items for thr, items in light_entries1 if items != ["z::slow_light_head"]]
        self.assertEqual(len(rest_light_batches), 2, rest_light_batches)
        self.assertEqual(set(rest_light_batches[0]), {"z::slow_l1", "z::slow_l2", "z::slow_l3", "z::slow_l4"})
        self.assertEqual(set(rest_light_batches[1]), {"a::fast_l1", "a::fast_l2"})
        ver1 = self.verify(1, [str(out1)])
        self.assertEqual(ver1.returncode, 0, ver1.stderr)
        self.assertIn(f"shard_union total={len(all_tests)} ok={len(all_tests)} ignored=0 failed=0", ver1.stdout)

        # Case 2: failure in stolen light_head propagates non-zero exit code
        out2 = self.root / "lh-case2"
        res2 = subprocess.run(
            [
                sys.executable, str(SCRIPT), "run",
                "--index", "0", "--count", "1",
                "--weights", str(weights),
                "--out", str(out2),
                "--prebuilt-bin", str(light_bin),
                "--expected-binary-sha256", light_sha,
                "--heavy-prebuilt-bin", str(heavy_bin),
                "--expected-heavy-binary-sha256", heavy_sha,
                "--light-weight-scale", "4.5",
            ],
            cwd=self.root,
            env=dict(base_env, STUB_SLEEP="h::heavy_1=0.35", STUB_LH_FAIL="z::slow_light_head"),
            capture_output=True,
            text=True,
        )
        self.assertEqual(res2.returncode, 101)

        # Case 3: head_main sleeps longer than rest_heavy -> t_rest claims z::slow_light_head, t_head skips it
        log3 = self.root / "lh-case3.log"
        out3 = self.root / "lh-case3"
        res3 = subprocess.run(
            [
                sys.executable, str(SCRIPT), "run",
                "--index", "0", "--count", "1",
                "--weights", str(weights),
                "--out", str(out3),
                "--prebuilt-bin", str(light_bin),
                "--expected-binary-sha256", light_sha,
                "--heavy-prebuilt-bin", str(heavy_bin),
                "--expected-heavy-binary-sha256", heavy_sha,
                "--light-weight-scale", "4.5",
            ],
            cwd=self.root,
            env=dict(base_env, STUB_LH_LOG=str(log3), STUB_SLEEP="h::head_main=0.4"),
            capture_output=True,
            text=True,
        )
        self.assertEqual(res3.returncode, 0, res3.stderr)
        self.assertNotIn("shard_light_head_start", res3.stdout)
        ver3 = self.verify(1, [str(out3)])
        self.assertEqual(ver3.returncode, 0, ver3.stderr)
        self.assertIn(f"shard_union total={len(all_tests)} ok={len(all_tests)} ignored=0 failed=0", ver3.stdout)

        # Case 4: light_weight_scale=1.0 -> max light weight 1.5 < 5.0 -> no light_head stealing
        out4 = self.root / "lh-case4"
        res4 = subprocess.run(
            [
                sys.executable, str(SCRIPT), "run",
                "--index", "0", "--count", "1",
                "--weights", str(weights),
                "--out", str(out4),
                "--prebuilt-bin", str(light_bin),
                "--expected-binary-sha256", light_sha,
                "--heavy-prebuilt-bin", str(heavy_bin),
                "--expected-heavy-binary-sha256", heavy_sha,
                "--light-weight-scale", "1.0",
            ],
            cwd=self.root,
            env=dict(base_env, STUB_SLEEP="h::heavy_1=0.35"),
            capture_output=True,
            text=True,
        )
        self.assertEqual(res4.returncode, 0, res4.stderr)
        self.assertNotIn("shard_light_head_start", res4.stdout)
        ver4 = self.verify(1, [str(out4)])
        self.assertEqual(ver4.returncode, 0, ver4.stderr)
        self.assertIn(f"shard_union total={len(all_tests)} ok={len(all_tests)} ignored=0 failed=0", ver4.stdout)


if __name__ == "__main__":
    unittest.main()
