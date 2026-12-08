#!/usr/bin/env python3
"""verify-default-lib-partition.py 单元测试（#1875）。"""

from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


SCRIPT = Path(__file__).resolve().parent / "verify-default-lib-partition.py"
REQ_A3 = "theta_v0::backtest::incremental::tests::a3_oracle_minparts_reentry"
REQ_INC = "theta_v0::parser::inclusion::tests::completeness_matches_full_on_randomized_prefixes"


class VerifyDefaultLibPartitionTest(unittest.TestCase):
    def run_cli(self, *args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True,
            text=True,
            check=False,
        )

    def test_exact_partition_with_should_panic_and_ignored_reason_passes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            full_list = root / "full.txt"
            light_list = root / "light.txt"
            heavy_list = root / "heavy.txt"
            light_log = root / "light.log"
            heavy_log = root / "heavy.log"
            light_out = root / "light-out"
            heavy_out = root / "heavy-out"

            full_list.write_text(
                "\n".join([
                    "fugue_v3::prove::tests::must_panic: test",
                    "trading::tests::ignored_diag: test",
                    "theta_v0::parser::fractal::tests::basic: test",
                    f"{REQ_INC}: test",
                    f"{REQ_A3}: test",
                    "5 tests, 0 benchmarks",
                ]) + "\n",
                encoding="utf-8",
            )
            light_list.write_text(
                "\n".join([
                    "fugue_v3::prove::tests::must_panic: test",
                    "trading::tests::ignored_diag: test",
                ]) + "\n",
                encoding="utf-8",
            )
            heavy_list.write_text(
                "\n".join([
                    "theta_v0::parser::fractal::tests::basic: test",
                    f"{REQ_INC}: test",
                    f"{REQ_A3}: test",
                ]) + "\n",
                encoding="utf-8",
            )
            light_log.write_text(
                "\n".join([
                    "running 2 tests",
                    "test fugue_v3::prove::tests::must_panic - should panic ... ok",
                    "test trading::tests::ignored_diag ... ignored, 需真实数据",
                    "test result: ok. 1 passed; 0 failed; 1 ignored; 0 measured; 3 filtered out",
                ]) + "\n",
                encoding="utf-8",
            )
            heavy_log.write_text(
                "\n".join([
                    "running 3 tests",
                    "test theta_v0::parser::fractal::tests::basic ... ok",
                    f"test {REQ_INC} ... ok",
                    f"test {REQ_A3} ... ok",
                    "test result: ok. 3 passed; 0 failed; 0 ignored; 0 measured; 10 filtered out",
                ]) + "\n",
                encoding="utf-8",
            )

            r1 = self.run_cli(
                "record-light",
                "--full-list", str(full_list),
                "--light-list", str(light_list),
                "--run-log", str(light_log),
                "--out", str(light_out),
            )
            self.assertEqual(r1.returncode, 0, r1.stderr)
            r2 = self.run_cli(
                "record-heavy",
                "--heavy-list", str(heavy_list),
                "--run-log", str(heavy_log),
                "--out", str(heavy_out),
            )
            self.assertEqual(r2.returncode, 0, r2.stderr)
            r3 = self.run_cli(
                "verify",
                "--light-dir", str(light_out),
                "--heavy-dir", str(heavy_out),
            )
            self.assertEqual(r3.returncode, 0, r3.stderr)
            self.assertIn("default_lib_partition_verified full=5 light=2 heavy=3", r3.stdout)

    def test_missing_or_overlapping_test_fails_verify(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            light_out = root / "light-out"
            heavy_out = root / "heavy-out"
            light_out.mkdir()
            heavy_out.mkdir()
            (light_out / "full.txt").write_text(f"a::t1\n{REQ_A3}\n{REQ_INC}\n", encoding="utf-8")
            (light_out / "expected-heavy.txt").write_text(f"{REQ_A3}\n{REQ_INC}\n", encoding="utf-8")
            (light_out / "executed-light.tsv").write_text("a::t1\tok\n", encoding="utf-8")
            # Missing REQ_INC -> must fail
            (heavy_out / "executed-heavy.tsv").write_text(f"{REQ_A3}\tok\n", encoding="utf-8")
            r = self.run_cli("verify", "--light-dir", str(light_out), "--heavy-dir", str(heavy_out))
            self.assertNotEqual(r.returncode, 0)

            # Overlap a::t1 -> must fail
            (heavy_out / "executed-heavy.tsv").write_text(
                f"a::t1\tok\n{REQ_A3}\tok\n{REQ_INC}\tok\n", encoding="utf-8"
            )
            r2 = self.run_cli("verify", "--light-dir", str(light_out), "--heavy-dir", str(heavy_out))
            self.assertNotEqual(r2.returncode, 0)

    def test_failed_duplicate_and_ignored_required_heavy_lock_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            full_list = root / "full.txt"
            light_list = root / "light.txt"
            heavy_list = root / "heavy.txt"
            full_list.write_text(f"a::t1: test\n{REQ_A3}: test\n{REQ_INC}: test\n", encoding="utf-8")
            light_list.write_text("a::t1: test\n", encoding="utf-8")
            heavy_list.write_text(f"{REQ_A3}: test\n{REQ_INC}: test\n", encoding="utf-8")

            # 1. Duplicate test line in run log rejected by record-light
            dup_log = root / "dup.log"
            dup_log.write_text("test a::t1 ... ok\ntest a::t1 ... ok\n", encoding="utf-8")
            r_dup = self.run_cli(
                "record-light",
                "--full-list", str(full_list),
                "--light-list", str(light_list),
                "--run-log", str(dup_log),
                "--out", str(root / "dup-out"),
            )
            self.assertNotEqual(r_dup.returncode, 0)
            self.assertIn("Duplicate test execution", r_dup.stderr)

            # 2. FAILED test in verify rejected
            light_out = root / "light-fail"
            heavy_out = root / "heavy-fail"
            light_out.mkdir()
            heavy_out.mkdir()
            (light_out / "full.txt").write_text(f"a::t1\n{REQ_A3}\n{REQ_INC}\n", encoding="utf-8")
            (light_out / "expected-heavy.txt").write_text(f"{REQ_A3}\n{REQ_INC}\n", encoding="utf-8")
            (light_out / "executed-light.tsv").write_text("a::t1\tFAILED\n", encoding="utf-8")
            (heavy_out / "executed-heavy.tsv").write_text(f"{REQ_A3}\tok\n{REQ_INC}\tok\n", encoding="utf-8")
            r_fail = self.run_cli("verify", "--light-dir", str(light_out), "--heavy-dir", str(heavy_out))
            self.assertNotEqual(r_fail.returncode, 0)
            self.assertIn("Default lib coverage saw failed tests", r_fail.stderr)

            # 3. Required heavy lock marked ignored rejected
            (light_out / "executed-light.tsv").write_text("a::t1\tok\n", encoding="utf-8")
            (heavy_out / "executed-heavy.tsv").write_text(f"{REQ_A3}\tignored\n{REQ_INC}\tok\n", encoding="utf-8")
            r_ign = self.run_cli("verify", "--light-dir", str(light_out), "--heavy-dir", str(heavy_out))
            self.assertNotEqual(r_ign.returncode, 0)
            self.assertIn("Required heavy lock not ok in coverage verify", r_ign.stderr)


if __name__ == "__main__":
    unittest.main()
