import importlib.util
import pathlib
import unittest

SPEC = importlib.util.spec_from_file_location(
    "run_1488_delta_ci", pathlib.Path(__file__).with_name("run-1488-delta-ci.py")
)
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)
SELECT_BINARY = MODULE.select_binary  # 其他测试会替换 MODULE.select_binary，这里保留原函数

NATIVE = ["default", "s_capture_native_testonly", "s_incremental", "s_session"]
PREBUILT_NATIVE = [
    "default",
    "s_bin_slim_lib_testonly",
    "s_capture_native_testonly",
    "s_incremental",
    "s_native_delta_subset_testonly",
    "s_session",
]


class FeatureClosureTest(unittest.TestCase):
    def test_native_exact_closure_accepted(self):
        MODULE.check_feature_closure("Native", NATIVE)

    def test_native_extra_feature_rejected(self):
        with self.assertRaisesRegex(ValueError, "features 不符"):
            MODULE.check_feature_closure("Native", NATIVE + ["s_allocation_json_testonly"])

    def test_native_missing_incremental_rejected(self):
        with self.assertRaisesRegex(ValueError, "features 不符"):
            MODULE.check_feature_closure(
                "Native", ["default", "s_capture_native_testonly", "s_session"]
            )

    def test_native_legacy_closure_rejected(self):
        legacy = {"default", *MODULE.FEATURES["Native"].split(",")}
        with self.assertRaisesRegex(ValueError, "features 不符"):
            MODULE.check_feature_closure("Native", sorted(legacy))

    def test_plain_and_owned_accepted(self):
        MODULE.check_feature_closure("Plain", ["default", "s_session"])
        MODULE.check_feature_closure(
            "Owned", ["default", "s_allocation_json_testonly", "s_session"]
        )

    def test_prebuilt_native_closure_distinguishes_slim_feature(self):
        MODULE.check_feature_closure("Native", PREBUILT_NATIVE, prebuilt_bin=True)
        part_a = sorted(PREBUILT_NATIVE + ["s_native_delta_part_a_testonly"])
        part_b = sorted(PREBUILT_NATIVE + ["s_native_delta_part_b_testonly"])
        MODULE.check_feature_closure(
            "Native", part_a, prebuilt_bin=True, prebuilt_profile="native-part-a"
        )
        with self.assertRaisesRegex(ValueError, "features 不符"):
            MODULE.check_feature_closure("Native", part_a, prebuilt_bin=True, prebuilt_profile="native")
        with self.assertRaisesRegex(ValueError, "不支持的预构建 Native profile"):
            MODULE.check_feature_closure("Native", part_b, prebuilt_bin=True, prebuilt_profile="native-part-b")
        with self.assertRaisesRegex(ValueError, "features 不符"):
            MODULE.check_feature_closure("Native", NATIVE, prebuilt_bin=True)
        with self.assertRaisesRegex(ValueError, "features 不符"):
            MODULE.check_feature_closure("Native", PREBUILT_NATIVE, prebuilt_bin=False)

    def test_slim_lib_closure_enforces_exact_1488_slim_features(self):
        slim_extra = ["s_1488_slim_lib_testonly", "s_bin_slim_lib_testonly"]
        native_no_default = [f for f in NATIVE if f != "default"]
        MODULE.check_feature_closure("Native", sorted(native_no_default + slim_extra), slim_lib=True)
        MODULE.check_feature_closure("Plain", sorted(["s_session"] + slim_extra), slim_lib=True)
        MODULE.check_feature_closure(
            "Owned", sorted(["s_allocation_json_testonly", "s_session"] + slim_extra), slim_lib=True
        )
        with self.assertRaisesRegex(ValueError, "features 不符"):
            MODULE.check_feature_closure("Native", sorted(NATIVE + slim_extra), slim_lib=True)
        with self.assertRaisesRegex(ValueError, "features 不符"):
            MODULE.check_feature_closure("Native", NATIVE, slim_lib=True)
        with self.assertRaisesRegex(ValueError, "features 不符"):
            MODULE.check_feature_closure("Native", sorted(native_no_default + slim_extra), slim_lib=False)
        with self.assertRaisesRegex(ValueError, "不得同时启用"):
            MODULE.check_feature_closure("Native", PREBUILT_NATIVE, prebuilt_bin=True, slim_lib=True)

    def test_print_plan_rejects_prebuilt_with_slim_lib_and_reflects_slim_features(self):
        import io
        import json
        from contextlib import redirect_stderr, redirect_stdout

        with redirect_stderr(io.StringIO()):
            with self.assertRaises(SystemExit) as cm:
                MODULE.main([
                    "--mode", "Native", "--target", "lib", "--print-plan",
                    "--slim-lib", "--prebuilt-bin", "/tmp/does-not-exist",
                ])
            self.assertEqual(cm.exception.code, 2)

        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = MODULE.main(["--mode", "Native", "--target", "lib", "--print-plan", "--slim-lib"])
        self.assertEqual(rc, 0)
        plan = json.loads(buf.getvalue())
        self.assertEqual(plan["features"], "s_session,s_capture_native_testonly,s_1488_slim_lib_testonly")
        self.assertEqual(len(plan["locks"]), 23)

    def test_closures_cover_requested_features(self):
        self.assertEqual(set(MODULE.FEATURE_CLOSURES), set(MODULE.FEATURES))
        for mode, requested in MODULE.FEATURES.items():
            self.assertLessEqual(
                {"default", *requested.split(",")}, MODULE.FEATURE_CLOSURES[mode]
            )


class ParallelRunTest(unittest.TestCase):
    """#1875 / #1964 独审 Pre-existing：CI_1488_TEST_JOBS>1 的线程池路径。用假的 cargo 与二进制驱动 run_target，
    不执行 Rust。核对：报告顺序 = 计划顺序；估计最长的锁最先提交（LPT）；单条失败被准确汇报；串行路径不受影响。"""

    LOCKS = [
        {"name": "m::a_short", "lane": "A", "target": "bin", "modes": ["Native"]},
        {"name": "m::b_short", "lane": "A", "target": "bin", "modes": ["Native"]},
        {"name": "m::c_long", "lane": "B", "target": "bin", "modes": ["Native"]},
        {"name": "m::d_mid", "lane": "C", "target": "bin", "modes": ["Native"]},
    ]

    def setUp(self):
        import os
        import tempfile
        import threading
        self.tmp = pathlib.Path(tempfile.mkdtemp())
        self.order = []
        self.lock = threading.Lock()
        self.failing = set()
        self.saved = {k: getattr(MODULE, k, None) for k in
                      ("required_locks", "select_binary", "same_binary", "sha256", "_hash_and_stat", "run_logged", "ESTIMATED_SECONDS")}
        self.env = os.environ.get("CI_1488_TEST_JOBS")
        MODULE.required_locks = lambda mode, target: list(self.LOCKS)
        MODULE.select_binary = lambda *a: {"path": "/fake/bin"}
        MODULE.same_binary = lambda binary: None
        MODULE.sha256 = lambda path: "0" * 64
        MODULE._hash_and_stat = lambda path: ("0" * 64, (1, 1, 1, 1, 1))
        MODULE.ESTIMATED_SECONDS = {"m::c_long": 600, "m::d_mid": 100}

        def fake_run_logged(argv, cwd, log_path, receipts):
            receipts.append({"argv": argv})
            if "--no-run" in argv:
                log_path.write_text("")
            elif "--list" in argv:
                log_path.write_text("".join(f"{lock['name']}: test\n" for lock in self.LOCKS))
            else:
                name = argv[1]
                with self.lock:
                    self.order.append(name)
                if name in self.failing:
                    log_path.write_text(f"test {name} ... FAILED\n")
                    return 101
                log_path.write_text(f"test {name} ... ok\n"
                                    "test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 9 filtered out\n")
            return 0
        MODULE.run_logged = fake_run_logged

    def tearDown(self):
        import os
        import shutil
        for k, v in self.saved.items():
            setattr(MODULE, k, v)
        if self.env is None:
            os.environ.pop("CI_1488_TEST_JOBS", None)
        else:
            os.environ["CI_1488_TEST_JOBS"] = self.env
        shutil.rmtree(self.tmp, ignore_errors=True)

    def run_with(self, jobs):
        import os
        os.environ["CI_1488_TEST_JOBS"] = str(jobs)
        report = {"targets": {}}
        ok = MODULE.run_target(self.tmp, self.tmp, self.tmp, "bin", "Native", report)
        return ok, report["targets"]["bin"]

    def test_parallel_report_keeps_plan_order_and_all_pass(self):
        ok, result = self.run_with(4)
        self.assertTrue(ok)
        self.assertEqual([t["name"] for t in result["tests"]], [lock["name"] for lock in self.LOCKS])
        self.assertTrue(all(t["success"] for t in result["tests"]))

    def test_parallel_submits_longest_estimate_first(self):
        self.run_with(1)  # 串行：按计划顺序
        self.assertEqual(self.order, ["m::a_short", "m::b_short", "m::c_long", "m::d_mid"])
        self.order.clear()
        self.assertEqual([item[1]["name"] for item in MODULE.submission_order(
            [(i, lock, {}) for i, lock in enumerate(self.LOCKS)])],
            ["m::c_long", "m::d_mid", "m::a_short", "m::b_short"])

    def test_parallel_pool_receives_longest_first(self):
        """线程池换成「提交即同步执行」的执行器，执行顺序即提交顺序，与线程调度无关。"""
        import concurrent.futures

        class Inline:
            def __init__(self, max_workers):
                pass

            def __enter__(self):
                return self

            def __exit__(self, *exc):
                return False

            def submit(self, fn, *args):
                future = concurrent.futures.Future()
                fn(*args)
                future.set_result(None)
                return future

        saved = MODULE.concurrent.futures.ThreadPoolExecutor
        MODULE.concurrent.futures.ThreadPoolExecutor = Inline
        try:
            ok, result = self.run_with(4)
        finally:
            MODULE.concurrent.futures.ThreadPoolExecutor = saved
        self.assertTrue(ok)
        self.assertEqual(self.order, ["m::c_long", "m::d_mid", "m::a_short", "m::b_short"])
        self.assertEqual([t["name"] for t in result["tests"]], [lock["name"] for lock in self.LOCKS])

    def test_parallel_single_failure_is_reported_in_plan_order(self):
        self.failing = {"m::d_mid", "m::a_short"}
        ok, result = self.run_with(4)
        self.assertFalse(ok)
        self.assertIn("['m::a_short', 'm::d_mid']", result["error"])
        failed = [t["name"] for t in result["tests"] if not t["success"]]
        self.assertEqual(failed, ["m::a_short", "m::d_mid"])

    def test_estimates_only_name_real_locks(self):
        saved = self.saved["ESTIMATED_SECONDS"] or {}
        names = {lock["name"] for lock in MODULE.LOCKS}
        self.assertEqual([n for n in saved if n not in names], [])


class EaccesRetryLogTest(unittest.TestCase):
    """#2025：cargo-eacces-retry.sh 重试成功后，构建日志里先失败、后成功；只认重试标记之后那次。"""

    def _fixture(self):
        import json, os, stat, tempfile
        root = pathlib.Path(tempfile.mkdtemp())
        rust = root / "rust"
        target = rust / "target"
        (target / "debug" / "deps").mkdir(parents=True)
        exe = target / "debug" / "deps" / "s_structure_session-abc"
        exe.write_bytes(b"#!/bin/sh\n")
        exe.chmod(exe.stat().st_mode | stat.S_IXUSR)
        artifact = {"reason": "compiler-artifact", "profile": {"test": True}, "executable": str(exe),
                    "features": ["default", "s_session"], "fresh": False,
                    "target": {"name": "s_structure_session", "kind": ["bin"],
                               "src_path": str(rust / "src/bin/s_structure_session.rs")},
                    "manifest_path": str(rust / "Cargo.toml")}
        failed = json.dumps({"reason": "build-finished", "success": False})
        ok = "\n".join([json.dumps(artifact), json.dumps({"reason": "build-finished", "success": True})])
        return rust, target, failed, ok

    def test_retry_marker_keeps_only_last_attempt(self):
        rust, target, failed, ok = self._fixture()
        marker = MODULE.RETRY_MARKER + "cause=EACCES could not execute process `x/build-script-build` host=box"
        log = "\n".join([failed, marker, ok])
        self.assertEqual(SELECT_BINARY(log, rust, target, "bin", "Plain")["features"], ["default", "s_session"])

    def test_two_attempts_without_marker_still_rejected(self):
        rust, target, failed, ok = self._fixture()
        with self.assertRaisesRegex(ValueError, "未唯一声明成功完成"):
            SELECT_BINARY("\n".join([failed, ok]), rust, target, "bin", "Plain")


class SameBinaryFailClosedTest(unittest.TestCase):
    """#1875：散列期间路径被替换或身份不稳定（sig is None）时必须拒绝继续，而非跳过缓存放行。"""

    def test_same_binary_rejects_unstable_identity_even_when_fd_digest_matches(self):
        import tempfile
        from unittest import mock

        with tempfile.TemporaryDirectory() as tmp:
            exe = pathlib.Path(tmp) / "s_structure_session"
            exe.write_bytes(b"original-binary")
            expected = MODULE.sha256(exe)
            binary = {"path": str(exe), "sha256": expected}
            MODULE._VERIFIED_BINARY_STATS.clear()
            with mock.patch.object(MODULE, "_hash_and_stat", return_value=(expected, None)):
                with self.assertRaisesRegex(ValueError, "已改变"):
                    MODULE.same_binary(binary)
            self.assertNotIn((str(exe), expected), MODULE._VERIFIED_BINARY_STATS)

    def test_same_binary_caches_stable_identity_and_rechecks_on_change(self):
        import tempfile

        with tempfile.TemporaryDirectory() as tmp:
            exe = pathlib.Path(tmp) / "s_structure_session"
            exe.write_bytes(b"original-binary")
            expected = MODULE.sha256(exe)
            binary = {"path": str(exe), "sha256": expected}
            MODULE._VERIFIED_BINARY_STATS.clear()
            MODULE.same_binary(binary)
            self.assertIn((str(exe), expected), MODULE._VERIFIED_BINARY_STATS)
            # 替换文件内容：stat 变化触发重新散列并拒绝
            exe.write_bytes(b"replaced-binary-different-len")
            with self.assertRaisesRegex(ValueError, "已改变"):
                MODULE.same_binary(binary)
            self.assertNotIn((str(exe), expected), MODULE._VERIFIED_BINARY_STATS)

    def test_final_receipt_rejects_unstable_identity_even_when_fd_digest_matches(self):
        import tempfile
        from unittest import mock

        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            out = root / "out"
            out.mkdir()
            exe = root / "s_structure_session"
            exe.write_bytes(b"original-binary")
            expected = MODULE.sha256(exe)
            report = {"targets": {}}
            lock = {"name": "m::only", "lane": "L", "target": "bin", "modes": ["Native"]}
            with (
                mock.patch.object(MODULE, "required_locks", return_value=[lock]),
                mock.patch.object(MODULE, "run_logged", side_effect=lambda argv, cwd, log_path, receipts: (
                    log_path.write_text(
                        "m::only: test\n" if "--list" in argv
                        else "test m::only ... ok\ntest result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out\n"
                    ) if "--no-run" not in argv else log_path.write_text(""),
                    0,
                )[1]),
                mock.patch.object(MODULE, "select_binary", return_value={"path": str(exe), "sha256": expected}),
                mock.patch.object(MODULE, "same_binary", return_value=None),
                mock.patch.object(MODULE, "_hash_and_stat", return_value=(expected, None)),
            ):
                ok = MODULE.run_target(root, root, out, "bin", "Native", report)
            self.assertFalse(ok)
            self.assertIn("已改变", report["targets"]["bin"].get("error", ""))


class LibOptLevelOverrideTest(unittest.TestCase):
    def _run_with_env(self, target: str, lib_opt: str | None):
        import os
        import tempfile
        from unittest import mock

        seen = []
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            out = root / "out"
            out.mkdir()
            exe = root / ("newchan_rust" if target == "lib" else "s_structure_session")
            exe.write_bytes(b"bin")
            digest = MODULE.sha256(exe)
            lock = {"name": "m::only", "lane": "L", "target": target, "modes": ["Native"]}
            report = {"targets": {}}

            def fake_run(argv, cwd, log_path, receipts):
                seen.append(argv)
                if "--no-run" in argv:
                    log_path.write_text("")
                elif "--list" in argv:
                    log_path.write_text("m::only: test\n")
                else:
                    log_path.write_text(
                        "test m::only ... ok\n"
                        "test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 9 filtered out\n"
                    )
                return 0

            env_patch = {} if lib_opt is None else {"CI_1488_LIB_OPT_LEVEL": lib_opt}
            with (
                mock.patch.dict(os.environ, env_patch, clear=False),
                mock.patch.object(MODULE, "required_locks", return_value=[lock]),
                mock.patch.object(MODULE, "run_logged", side_effect=fake_run),
                mock.patch.object(MODULE, "select_binary", return_value={"path": str(exe), "sha256": digest}),
                mock.patch.object(MODULE, "same_binary", return_value=None),
                mock.patch.object(MODULE, "_hash_and_stat", return_value=(digest, (1, 1, 1, 1, 1))),
            ):
                if lib_opt is None:
                    os.environ.pop("CI_1488_LIB_OPT_LEVEL", None)
                ok = MODULE.run_target(root, root, out, target, "Native", report)
        return ok, seen, report["targets"][target]

    def test_lib_opt_level_applies_only_to_lib_target(self):
        ok_lib, seen_lib, _ = self._run_with_env("lib", "0")
        self.assertTrue(ok_lib)
        self.assertIn("--config", seen_lib[0])
        self.assertIn("profile.dev.package.newchan_rust.opt-level=0", seen_lib[0])

        ok_bin, seen_bin, _ = self._run_with_env("bin", "0")
        self.assertTrue(ok_bin)
        self.assertNotIn("--config", seen_bin[0])

    def test_lib_opt_level_unset_preserves_default_command(self):
        ok, seen, _ = self._run_with_env("lib", None)
        self.assertTrue(ok)
        self.assertNotIn("--config", seen[0])

    def test_lib_opt_level_rejects_invalid_value(self):
        ok, seen, result = self._run_with_env("lib", "invalid")
        self.assertFalse(ok)
        self.assertEqual(seen, [])
        self.assertIn("非法 CI_1488_LIB_OPT_LEVEL", result.get("error", ""))


class TargetSplitTest(unittest.TestCase):
    def _print_plan(self, *argv):
        import contextlib
        import io
        import json

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            code = MODULE.main(["--mode", "Native", "--print-plan", *argv])
        self.assertEqual(code, 0)
        return json.loads(buf.getvalue())

    def test_native_lib_and_bin_targets_partition_full_plan(self):
        full = self._print_plan()
        lib_only = self._print_plan("--target", "lib")
        bin_only = self._print_plan("--target", "bin")
        self.assertNotIn("target", full)
        self.assertEqual(lib_only["target"], "lib")
        self.assertEqual(bin_only["target"], "bin")
        self.assertTrue(lib_only["locks"])
        self.assertTrue(bin_only["locks"])
        self.assertTrue(all(lock["target"] == "lib" for lock in lib_only["locks"]))
        self.assertTrue(all(lock["target"] == "bin" for lock in bin_only["locks"]))
        full_keys = [(lock["target"], lock["name"]) for lock in full["locks"]]
        lib_keys = [(lock["target"], lock["name"]) for lock in lib_only["locks"]]
        bin_keys = [(lock["target"], lock["name"]) for lock in bin_only["locks"]]
        self.assertEqual(set(lib_keys) & set(bin_keys), set())
        self.assertEqual(sorted(lib_keys + bin_keys), sorted(full_keys))

    def test_main_runs_only_requested_target(self):
        import os
        import tempfile
        from unittest import mock

        called = []

        def fake_run_target(rust, target_dir, output, target, mode, report):
            called.append((target, mode))
            report["targets"][target] = {"success": True}
            return True

        with tempfile.TemporaryDirectory() as tmp:
            out = pathlib.Path(tmp) / "out"
            env = {
                "GITHUB_ACTIONS": "true",
                "FEATURES": MODULE.FEATURES["Native"],
                "CARGO_TARGET_DIR": tmp,
                "GITHUB_SHA": "a" * 40,
            }
            identity = {"head": "a" * 40, "tree": "b" * 40, "source_sha256": {}, "runner_sha256": "c", "tracked_worktree_clean": True}
            with (
                mock.patch.dict(os.environ, env, clear=False),
                mock.patch.object(MODULE, "checkout_identity", return_value=identity),
                mock.patch.object(MODULE, "run_target", side_effect=fake_run_target),
            ):
                self.assertEqual(MODULE.main(["--mode", "Native", "--target", "lib", "--output", str(out)]), 0)
                self.assertEqual(called, [("lib", "Native")])
                called.clear()
                self.assertEqual(MODULE.main(["--mode", "Native", "--target", "bin", "--output", str(out)]), 0)
                self.assertEqual(called, [("bin", "Native")])


class PrebuiltBinaryTest(unittest.TestCase):
    def _make_fake_prebuilt(self, root: pathlib.Path, *, features=None, head="a" * 40, tree="b" * 40, runner_env="self-hosted", extra_listed=()):
        import json
        import stat

        rust = root / "rust"
        rust.mkdir(parents=True, exist_ok=True)
        (rust / "Cargo.toml").write_text('[package]\nname = "newchan_rust"\n', encoding="utf-8")
        artifact_dir = root / "prebuilt-artifact"
        artifact_dir.mkdir(parents=True, exist_ok=True)
        bin_path = root / "prebuilt/s_structure_session"
        bin_path.parent.mkdir(parents=True, exist_ok=True)
        lock_name = "m::lock_one"
        listed = sorted([lock_name, *extra_listed])
        listed_lines = "\\n".join(f"{name}: test" for name in listed)
        bin_path.write_text(
            "#!/usr/bin/env bash\n"
            "set -euo pipefail\n"
            "if [[ \"${1:-}\" == \"--list\" ]]; then\n"
            f"  printf '{listed_lines}\\n'\n"
            "  exit 0\n"
            "fi\n"
            "echo \"test $1 ... ok\"\n"
            "echo 'test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out'\n",
            encoding="utf-8",
        )
        bin_path.chmod(bin_path.stat().st_mode | stat.S_IXUSR)
        bin_sha = MODULE.sha256(bin_path)
        list_path = artifact_dir / "bin.feature"
        list_path.write_text("\n".join(listed) + "\n", encoding="utf-8")
        archive_path = artifact_dir / "s_structure_session.gz"
        archive_path.write_bytes(b"fake-archive-bytes")
        meta_path = artifact_dir / "metadata.json"
        meta = {
            "schema": "s-native-prebuilt-bin/1",
            "profile": "native",
            "github_sha": head,
            "git_tree": tree,
            "runner_environment": runner_env,
            "manifest_dir": str(rust.resolve()),
            "features": list(PREBUILT_NATIVE if features is None else features),
            "test_count": len(listed),
            "list_file": "bin.feature",
            "list_sha256": MODULE.sha256(list_path),
            "archive_name": archive_path.name,
            "archive_codec": "gzip",
            "archive_sha256": MODULE.sha256(archive_path),
            "binary_sha256": bin_sha,
        }
        meta_path.write_text(json.dumps(meta), encoding="utf-8")
        meta_sha = MODULE.sha256(meta_path)
        return rust, bin_path, artifact_dir, lock_name, bin_sha, meta_sha

    def test_prebuilt_native_bin_runs_without_cargo_and_checks_integrity(self):
        import os
        import tempfile
        from unittest import mock

        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            rust, bin_path, artifact_dir, lock_name, bin_sha, meta_sha = self._make_fake_prebuilt(root)
            out = root / "out"
            out.mkdir()
            checkout = {"head": "a" * 40, "tree": "b" * 40}
            report = {"targets": {}}
            with (
                mock.patch.dict(os.environ, {"RUNNER_ENVIRONMENT": "self-hosted", "CI_1488_TEST_JOBS": "1"}, clear=False),
                mock.patch.object(MODULE, "required_locks", return_value=[{"name": lock_name, "lane": "A", "target": "bin", "modes": ["Native"]}]),
            ):
                ok = MODULE.run_target(
                    rust,
                    None,
                    out,
                    "bin",
                    "Native",
                    report,
                    prebuilt_bin=bin_path,
                    prebuilt_artifact=artifact_dir,
                    checkout=checkout,
                    expected_binary_sha256=bin_sha,
                    expected_metadata_sha256=meta_sha,
                )
            self.assertTrue(ok, report)
            self.assertTrue(report["targets"]["bin"]["binary"]["prebuilt"])
            self.assertEqual(report["targets"]["bin"]["binary"]["metadata_sha256"], meta_sha)
            self.assertFalse((out / "bin-build.log").exists())

    def test_prebuilt_rejects_hash_sha_runner_archive_list_and_mode_mismatches(self):
        import json
        import os
        import tempfile
        from unittest import mock

        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            rust, bin_path, artifact_dir, lock_name, bin_sha, meta_sha = self._make_fake_prebuilt(root)
            checkout = {"head": "a" * 40, "tree": "b" * 40}
            pinned = {"expected_binary_sha256": bin_sha, "expected_metadata_sha256": meta_sha}

            with mock.patch.dict(os.environ, {"RUNNER_ENVIRONMENT": "github-hosted"}, clear=False):
                with self.assertRaisesRegex(ValueError, "runner_environment"):
                    MODULE.select_prebuilt_binary(bin_path, artifact_dir, rust, "bin", "Native", checkout, **pinned)

            with mock.patch.dict(os.environ, {"RUNNER_ENVIRONMENT": "self-hosted"}, clear=False):
                with self.assertRaisesRegex(ValueError, "metadata.json sha256"):
                    MODULE.select_prebuilt_binary(
                        bin_path, artifact_dir, rust, "bin", "Native", checkout,
                        expected_binary_sha256=bin_sha, expected_metadata_sha256="0" * 64,
                    )
                with self.assertRaisesRegex(ValueError, "binary_sha256"):
                    MODULE.select_prebuilt_binary(
                        bin_path, artifact_dir, rust, "bin", "Native", checkout,
                        expected_binary_sha256="0" * 64, expected_metadata_sha256=meta_sha,
                    )
                with self.assertRaisesRegex(ValueError, "git 身份"):
                    MODULE.select_prebuilt_binary(bin_path, artifact_dir, rust, "bin", "Native", {"head": "c" * 40, "tree": "b" * 40}, **pinned)
                with self.assertRaisesRegex(ValueError, "仅支持 Native/bin"):
                    MODULE.select_prebuilt_binary(bin_path, artifact_dir, rust, "lib", "Native", checkout, **pinned)

                # Tampered archive rejected
                archive_path = artifact_dir / "s_structure_session.gz"
                orig_archive = archive_path.read_bytes()
                archive_path.write_bytes(b"tampered")
                with self.assertRaisesRegex(ValueError, "归档"):
                    MODULE.select_prebuilt_binary(bin_path, artifact_dir, rust, "bin", "Native", checkout, **pinned)
                archive_path.write_bytes(orig_archive)

                # Tampered bin.feature rejected
                list_path = artifact_dir / "bin.feature"
                orig_list = list_path.read_text(encoding="utf-8")
                list_path.write_text("m::other\n", encoding="utf-8")
                with self.assertRaisesRegex(ValueError, "bin.feature"):
                    MODULE.select_prebuilt_binary(bin_path, artifact_dir, rust, "bin", "Native", checkout, **pinned)
                list_path.write_text(orig_list, encoding="utf-8")

                # Live --list drift against bin.feature rejected even when required lock exists
                meta_path = artifact_dir / "metadata.json"
                meta = json.loads(meta_path.read_text(encoding="utf-8"))
                list_path.write_text("m::lock_one\nm::extra_expected\n", encoding="utf-8")
                meta["list_sha256"] = MODULE.sha256(list_path)
                meta["test_count"] = 2
                meta_path.write_text(json.dumps(meta), encoding="utf-8")
                drifted_meta_sha = MODULE.sha256(meta_path)
                out = root / "out-drift"
                out.mkdir()
                report = {"targets": {}}
                with mock.patch.object(MODULE, "required_locks", return_value=[{"name": lock_name, "lane": "A", "target": "bin", "modes": ["Native"]}]):
                    ok = MODULE.run_target(
                        rust,
                        None,
                        out,
                        "bin",
                        "Native",
                        report,
                        prebuilt_bin=bin_path,
                        prebuilt_artifact=artifact_dir,
                        checkout=checkout,
                        expected_binary_sha256=bin_sha,
                        expected_metadata_sha256=drifted_meta_sha,
                    )
                self.assertFalse(ok)
                self.assertIn("bin.feature 不符", report["targets"]["bin"].get("error", ""))

                # Tampered binary rejected
                list_path.write_text(orig_list, encoding="utf-8")
                meta["list_sha256"] = MODULE.sha256(list_path)
                meta["test_count"] = 1
                meta_path.write_text(json.dumps(meta), encoding="utf-8")
                restored_meta_sha = MODULE.sha256(meta_path)
                bin_path.write_text("#!/bin/sh\necho tampered\n", encoding="utf-8")
                with self.assertRaisesRegex(ValueError, "sha256"):
                    MODULE.select_prebuilt_binary(
                        bin_path, artifact_dir, rust, "bin", "Native", checkout,
                        expected_binary_sha256=bin_sha, expected_metadata_sha256=restored_meta_sha,
                    )

    def test_prebuilt_native_part_a_accepted_and_part_b_rejected(self):
        import json
        import os
        import tempfile
        from unittest import mock

        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            rust, bin_path, artifact_dir, _, bin_sha, _ = self._make_fake_prebuilt(root)
            meta_path = artifact_dir / "metadata.json"
            checkout = {"head": "a" * 40, "tree": "b" * 40}

            def rewrite_meta(schema: str, profile: str, features: list[str]) -> str:
                meta = json.loads(meta_path.read_text(encoding="utf-8"))
                meta["schema"] = schema
                meta["profile"] = profile
                meta["features"] = features
                meta_path.write_text(json.dumps(meta), encoding="utf-8")
                return MODULE.sha256(meta_path)

            part_a_feats = sorted(PREBUILT_NATIVE + ["s_native_delta_part_a_testonly"])
            part_b_feats = sorted(PREBUILT_NATIVE + ["s_native_delta_part_b_testonly"])

            with mock.patch.dict(os.environ, {"RUNNER_ENVIRONMENT": "self-hosted"}, clear=False):
                # Valid native-part-a passes
                sha_a = rewrite_meta("s-native-part-a-prebuilt-bin/1", "native-part-a", part_a_feats)
                info = MODULE.select_prebuilt_binary(
                    bin_path, artifact_dir, rust, "bin", "Native", checkout,
                    expected_binary_sha256=bin_sha, expected_metadata_sha256=sha_a,
                )
                self.assertEqual(info["sha256"], bin_sha)

                # native-part-b rejected even with matching schema/features
                sha_b = rewrite_meta("s-native-part-b-prebuilt-bin/1", "native-part-b", part_b_feats)
                with self.assertRaisesRegex(ValueError, "schema/profile 不符"):
                    MODULE.select_prebuilt_binary(
                        bin_path, artifact_dir, rust, "bin", "Native", checkout,
                        expected_binary_sha256=bin_sha, expected_metadata_sha256=sha_b,
                    )

                # Schema/profile mismatch (native-part-a profile with legacy schema) rejected
                sha_mix = rewrite_meta("s-native-prebuilt-bin/1", "native-part-a", part_a_feats)
                with self.assertRaisesRegex(ValueError, "schema/profile 不符"):
                    MODULE.select_prebuilt_binary(
                        bin_path, artifact_dir, rust, "bin", "Native", checkout,
                        expected_binary_sha256=bin_sha, expected_metadata_sha256=sha_mix,
                    )

                # Feature/profile mismatch (native-part-a profile with legacy features) rejected
                sha_feat_mix = rewrite_meta("s-native-part-a-prebuilt-bin/1", "native-part-a", PREBUILT_NATIVE)
                with self.assertRaisesRegex(ValueError, "features 不符"):
                    MODULE.select_prebuilt_binary(
                        bin_path, artifact_dir, rust, "bin", "Native", checkout,
                        expected_binary_sha256=bin_sha, expected_metadata_sha256=sha_feat_mix,
                    )

                # Valid native-heavy profile (with bin.heavy list_file) passes
                heavy_feats = sorted(
                    PREBUILT_NATIVE
                    + [
                        "s_lock_subset_testonly",
                        "s_s4_lock_subset_testonly",
                        "s_native_heavy_subset_testonly",
                    ]
                )
                heavy_list = artifact_dir / "bin.heavy"
                heavy_list.write_bytes((artifact_dir / "bin.feature").read_bytes())
                meta = json.loads(meta_path.read_text(encoding="utf-8"))
                meta["schema"] = "s-native-heavy-prebuilt-bin/1"
                meta["profile"] = "native-heavy"
                meta["features"] = heavy_feats
                meta["list_file"] = "bin.heavy"
                meta["list_sha256"] = MODULE.sha256(heavy_list)
                meta_path.write_text(json.dumps(meta), encoding="utf-8")
                sha_heavy = MODULE.sha256(meta_path)
                info_h = MODULE.select_prebuilt_binary(
                    bin_path, artifact_dir, rust, "bin", "Native", checkout,
                    expected_binary_sha256=bin_sha, expected_metadata_sha256=sha_heavy,
                )
                self.assertEqual(info_h["sha256"], bin_sha)

                # native-heavy with mismatched list_file rejected
                meta["list_file"] = "bin.feature"
                meta_path.write_text(json.dumps(meta), encoding="utf-8")
                sha_heavy_bad_list = MODULE.sha256(meta_path)
                with self.assertRaisesRegex(ValueError, "list_file 非法"):
                    MODULE.select_prebuilt_binary(
                        bin_path, artifact_dir, rust, "bin", "Native", checkout,
                        expected_binary_sha256=bin_sha, expected_metadata_sha256=sha_heavy_bad_list,
                    )


if __name__ == "__main__":
    unittest.main()
