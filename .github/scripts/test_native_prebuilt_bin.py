import importlib.util
import json
import math
import os
import pathlib
import shutil
import stat
import subprocess
import tempfile
import unittest
from unittest import mock

SCRIPTS_DIR = pathlib.Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location(
    "native_prebuilt_bin", SCRIPTS_DIR / "native-prebuilt-bin.py"
)
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)

NATIVE_FEATURES = [
    "default",
    "s_bin_slim_lib_testonly",
    "s_capture_native_testonly",
    "s_incremental",
    "s_native_delta_subset_testonly",
    "s_session",
]
NATIVE_FULL_FEATURES = [
    "default",
    "s_bin_slim_lib_testonly",
    "s_capture_native_testonly",
    "s_incremental",
    "s_session",
]
BASE_FEATURES = ["default", "s_bin_slim_lib_testonly", "s_session"]


def _make_fake_repo(root: pathlib.Path, *, base_tests: list[str], native_tests: list[str]):
    rust = root / "rust"
    (rust / "src/bin").mkdir(parents=True)
    (rust / "src/bin/s_structure_session.rs").write_text("fn main() {}\n", encoding="utf-8")
    (rust / "Cargo.toml").write_text("[package]\nname = \"newchan_rust\"\n", encoding="utf-8")
    target = rust / "target/debug/deps"
    target.mkdir(parents=True)

    def write_bin(name: str, tests: list[str]) -> pathlib.Path:
        script = target / name
        listed = "\\n".join(f"{t}: test" for t in tests)
        body = (
            "#!/usr/bin/env bash\n"
            "set -euo pipefail\n"
            "if [[ \"${1:-}\" == \"--list\" ]]; then\n"
            f"  printf '{listed}\\n'\n"
            "  exit 0\n"
            "fi\n"
            "if [[ -z \"${CARGO_MANIFEST_DIR:-}\" ]]; then\n"
            "  echo 'missing CARGO_MANIFEST_DIR' >&2\n"
            "  exit 2\n"
            "fi\n"
            "if [[ -n \"${RECORD_RAN_FILE:-}\" ]]; then\n"
            "  shift\n"
            "  for t in \"$@\"; do echo \"$t\" >> \"$RECORD_RAN_FILE\"; done\n"
            "fi\n"
            "exit 0\n"
        )
        script.write_text(body, encoding="utf-8")
        script.chmod(script.stat().st_mode | stat.S_IXUSR)
        return script

    base_bin = write_bin("s_structure_session-base", base_tests)
    native_bin = write_bin("s_structure_session-native", native_tests)

    def make_log(exe: pathlib.Path, features: list[str], with_retry: bool = False) -> pathlib.Path:
        artifact = {
            "reason": "compiler-artifact",
            "profile": {"test": True},
            "executable": str(exe),
            "features": features,
            "target": {
                "name": "s_structure_session",
                "kind": ["bin"],
                "src_path": str(rust / "src/bin/s_structure_session.rs"),
            },
            "manifest_path": str(rust / "Cargo.toml"),
        }
        lines = []
        if with_retry:
            lines.append(json.dumps({"reason": "build-finished", "success": False}))
            lines.append(MODULE.RETRY_MARKER + "cause=EACCES")
        lines.append(json.dumps(artifact))
        lines.append(json.dumps({"reason": "build-finished", "success": True}))
        log_path = root / f"{exe.name}.json"
        log_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
        return log_path

    return (
        rust,
        make_log(base_bin, BASE_FEATURES),
        make_log(native_bin, NATIVE_FEATURES, with_retry=True),
    )


class NativePrebuiltBinTest(unittest.TestCase):
    def test_package_unpack_verify_and_delta_shards_end_to_end(self):
        base_tests = ["a::base_1", "a::base_2"]
        native_tests = [
            "a::base_1",
            "a::base_2",
            "n::delta_1",
            "n::delta_2",
            "n::delta_3",
            "n::delta_4",
            "n::delta_5",
            "n::skipped_1488",
        ]
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            rust, base_log, native_log = _make_fake_repo(
                root, base_tests=base_tests, native_tests=native_tests
            )
            bin_art = root / "art-bin"
            base_art = root / "art-base"
            unpacked = root / "unpacked/s_structure_session"
            fake_git = ("1" * 40, "2" * 40)

            with mock.patch.object(MODULE, "git_identity", return_value=fake_git):
                self.assertEqual(
                    MODULE.main(
                        [
                            "package-bin",
                            "--build-log",
                            str(native_log),
                            "--rust-dir",
                            str(rust),
                            "--out-dir",
                            str(bin_art),
                            "--codec",
                            "gzip",
                        ]
                    ),
                    0,
                )
                self.assertEqual(
                    MODULE.main(
                        [
                            "package-list",
                            "--build-log",
                            str(base_log),
                            "--rust-dir",
                            str(rust),
                            "--out-dir",
                            str(base_art),
                        ]
                    ),
                    0,
                )
                self.assertEqual(
                    MODULE.main(
                        [
                            "unpack-and-verify",
                            "--bin-artifact",
                            str(bin_art),
                            "--base-artifact",
                            str(base_art),
                            "--rust-dir",
                            str(rust),
                            "--out-bin",
                            str(unpacked),
                        ]
                    ),
                    0,
                )

            skip_file = root / "skip.txt"
            skip_file.write_text("bin n::skipped_1488\nlib x::ignored_lib\n", encoding="utf-8")
            ran_all: list[str] = []
            for part in ("0/4", "1/4", "2/4", "3/4"):
                ran_file = root / f"ran-{part.replace('/', '_')}.txt"
                env = dict(os.environ)
                env.update(
                    {
                        "CI_DELTA_TARGETS": "bin",
                        "CI_DELTA_SKIP_FILE": str(skip_file),
                        "CI_DELTA_PREBUILT_BIN": str(unpacked),
                        "CI_DELTA_BASE_LIST": str(base_art / "bin.base"),
                        "CI_DELTA_FEATURE_LIST": str(bin_art / "bin.feature"),
                        "CI_TEST_PART": part,
                        "RECORD_RAN_FILE": str(ran_file),
                    }
                )
                proc = subprocess.run(
                    [str(SCRIPTS_DIR / "test-feature-delta.sh"), "s_capture_native_testonly"],
                    cwd=rust,
                    env=env,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    text=True,
                    check=False,
                )
                self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
                if ran_file.exists():
                    ran_all.extend(ran_file.read_text(encoding="utf-8").splitlines())

            self.assertEqual(
                sorted(ran_all),
                ["n::delta_1", "n::delta_2", "n::delta_3", "n::delta_4", "n::delta_5"],
            )
            self.assertEqual(len(ran_all), len(set(ran_all)))

    def test_unpack_rejects_tampering_and_manifest_or_git_mismatch(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            rust, base_log, native_log = _make_fake_repo(
                root, base_tests=["a::b"], native_tests=["a::b", "n::d"]
            )
            bin_art = root / "art-bin"
            base_art = root / "art-base"
            unpacked = root / "unpacked/s_structure_session"
            fake_git = ("a" * 40, "b" * 40)

            with (
                mock.patch.object(MODULE, "git_identity", return_value=fake_git),
                mock.patch.dict(os.environ, {"RUNNER_ENVIRONMENT": "github-hosted"}, clear=False),
            ):
                self.assertEqual(
                    MODULE.main(
                        [
                            "package-bin",
                            "--build-log",
                            str(native_log),
                            "--rust-dir",
                            str(rust),
                            "--out-dir",
                            str(bin_art),
                            "--codec",
                            "gzip",
                        ]
                    ),
                    0,
                )
                self.assertEqual(
                    MODULE.main(
                        [
                            "package-list",
                            "--build-log",
                            str(base_log),
                            "--rust-dir",
                            str(rust),
                            "--out-dir",
                            str(base_art),
                        ]
                    ),
                    0,
                )

            # 1. Git SHA mismatch rejected
            with (
                mock.patch.object(MODULE, "git_identity", return_value=("c" * 40, "b" * 40)),
                mock.patch.dict(os.environ, {"RUNNER_ENVIRONMENT": "github-hosted"}, clear=False),
            ):
                self.assertEqual(
                    MODULE.main(
                        [
                            "unpack-and-verify",
                            "--bin-artifact",
                            str(bin_art),
                            "--base-artifact",
                            str(base_art),
                            "--rust-dir",
                            str(rust),
                            "--out-bin",
                            str(unpacked),
                        ]
                    ),
                    1,
                )

            # 2. manifest_dir mismatch rejected
            other_rust = root / "other/rust"
            other_rust.mkdir(parents=True)
            with (
                mock.patch.object(MODULE, "git_identity", return_value=fake_git),
                mock.patch.dict(os.environ, {"RUNNER_ENVIRONMENT": "github-hosted"}, clear=False),
            ):
                self.assertEqual(
                    MODULE.main(
                        [
                            "unpack-and-verify",
                            "--bin-artifact",
                            str(bin_art),
                            "--base-artifact",
                            str(base_art),
                            "--rust-dir",
                            str(other_rust),
                            "--out-bin",
                            str(unpacked),
                        ]
                    ),
                    1,
                )

            # 2b. runner_environment mismatch rejected regardless of host RUNNER_ENVIRONMENT
            import contextlib
            import io

            err = io.StringIO()
            with (
                mock.patch.object(MODULE, "git_identity", return_value=fake_git),
                mock.patch.dict(os.environ, {"RUNNER_ENVIRONMENT": "self-hosted"}, clear=False),
                contextlib.redirect_stderr(err),
            ):
                self.assertEqual(
                    MODULE.main(
                        [
                            "unpack-and-verify",
                            "--bin-artifact",
                            str(bin_art),
                            "--base-artifact",
                            str(base_art),
                            "--rust-dir",
                            str(rust),
                            "--out-bin",
                            str(unpacked),
                        ]
                    ),
                    1,
                )
            self.assertIn("runner_environment mismatch", err.getvalue())

            # 3. bin.feature tamper rejected
            orig_feature = (bin_art / "bin.feature").read_text(encoding="utf-8")
            (bin_art / "bin.feature").write_text(orig_feature + "n::tampered\n", encoding="utf-8")
            with (
                mock.patch.object(MODULE, "git_identity", return_value=fake_git),
                mock.patch.dict(os.environ, {"RUNNER_ENVIRONMENT": "github-hosted"}, clear=False),
            ):
                self.assertEqual(
                    MODULE.main(
                        [
                            "unpack-and-verify",
                            "--bin-artifact",
                            str(bin_art),
                            "--base-artifact",
                            str(base_art),
                            "--rust-dir",
                            str(rust),
                            "--out-bin",
                            str(unpacked),
                        ]
                    ),
                    1,
                )
            (bin_art / "bin.feature").write_text(orig_feature, encoding="utf-8")

            # 4. Feature closure mismatch rejected during package-bin
            bad_log = root / "bad.json"
            bad_log.write_text(
                native_log.read_text(encoding="utf-8").replace("s_incremental", "wrong_feature"),
                encoding="utf-8",
            )
            with mock.patch.object(MODULE, "git_identity", return_value=fake_git):
                self.assertEqual(
                    MODULE.main(
                        [
                            "package-bin",
                            "--build-log",
                            str(bad_log),
                            "--rust-dir",
                            str(rust),
                            "--out-dir",
                            str(root / "bad-out"),
                            "--codec",
                            "gzip",
                        ]
                    ),
                    1,
                )

    def test_delta_script_rejects_partial_prebuilt_env_and_live_list_drift(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            rust, base_log, native_log = _make_fake_repo(
                root, base_tests=["a::b"], native_tests=["a::b", "n::d"]
            )
            bin_art = root / "art-bin"
            base_art = root / "art-base"
            unpacked = root / "unpacked/s_structure_session"
            with mock.patch.object(MODULE, "git_identity", return_value=("1" * 40, "2" * 40)):
                self.assertEqual(
                    MODULE.main(
                        [
                            "package-bin",
                            "--build-log",
                            str(native_log),
                            "--rust-dir",
                            str(rust),
                            "--out-dir",
                            str(bin_art),
                            "--codec",
                            "gzip",
                        ]
                    ),
                    0,
                )
                self.assertEqual(
                    MODULE.main(
                        [
                            "package-list",
                            "--build-log",
                            str(base_log),
                            "--rust-dir",
                            str(rust),
                            "--out-dir",
                            str(base_art),
                        ]
                    ),
                    0,
                )
                self.assertEqual(
                    MODULE.main(
                        [
                            "unpack-and-verify",
                            "--bin-artifact",
                            str(bin_art),
                            "--base-artifact",
                            str(base_art),
                            "--rust-dir",
                            str(rust),
                            "--out-bin",
                            str(unpacked),
                        ]
                    ),
                    0,
                )

            # Incomplete prebuilt env -> exit 64
            env = dict(os.environ)
            env.update({"CI_DELTA_TARGETS": "bin", "CI_DELTA_PREBUILT_BIN": str(unpacked)})
            proc = subprocess.run(
                [str(SCRIPTS_DIR / "test-feature-delta.sh"), "s_capture_native_testonly"],
                cwd=rust,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 64)

            # Drift between live --list and CI_DELTA_FEATURE_LIST -> exit 1
            drifted_list = root / "drifted.feature"
            drifted_list.write_text("a::b\nn::d\nn::phantom\n", encoding="utf-8")
            env.update(
                {
                    "CI_DELTA_BASE_LIST": str(base_art / "bin.base"),
                    "CI_DELTA_FEATURE_LIST": str(drifted_list),
                    "CI_TEST_PART": "0/1",
                }
            )
            proc = subprocess.run(
                [str(SCRIPTS_DIR / "test-feature-delta.sh"), "s_capture_native_testonly"],
                cwd=rust,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 1)
            self.assertIn("Prebuilt feature list mismatch", proc.stderr)

    def test_unpack_bin_verifies_live_list_and_rejects_drift_or_count_mismatch(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            rust, _, native_log = _make_fake_repo(
                root, base_tests=["a::b"], native_tests=["a::b", "n::d"]
            )
            bin_art = root / "art-bin"
            unpacked = root / "unpacked/s_structure_session"
            fake_git = ("1" * 40, "2" * 40)

            with (
                mock.patch.object(MODULE, "git_identity", return_value=fake_git),
                mock.patch.dict(os.environ, {"RUNNER_ENVIRONMENT": "self-hosted"}, clear=False),
            ):
                self.assertEqual(
                    MODULE.main(
                        [
                            "package-bin",
                            "--build-log",
                            str(native_log),
                            "--rust-dir",
                            str(rust),
                            "--out-dir",
                            str(bin_art),
                            "--codec",
                            "gzip",
                        ]
                    ),
                    0,
                )
                env_out = root / "github.env"
                self.assertEqual(
                    MODULE.main(
                        [
                            "unpack-bin",
                            "--bin-artifact",
                            str(bin_art),
                            "--rust-dir",
                            str(rust),
                            "--out-bin",
                            str(unpacked),
                            "--write-env",
                            str(env_out),
                        ]
                    ),
                    0,
                )
                self.assertTrue(unpacked.is_file())
                env_map = dict(
                    line.split("=", 1)
                    for line in env_out.read_text(encoding="utf-8").splitlines()
                    if "=" in line
                )
                self.assertEqual(env_map["PREBUILT_NATIVE_BIN"], str(unpacked.resolve()))
                self.assertEqual(env_map["PREBUILT_NATIVE_SHA256"], MODULE.sha256_file(unpacked))
                self.assertEqual(
                    env_map["PREBUILT_NATIVE_METADATA_SHA256"],
                    MODULE.sha256_file(bin_art / "metadata.json"),
                )

                # Live --list drift must fail closed and remove unpacked binary
                unpacked2 = root / "unpacked2/s_structure_session"
                with mock.patch.object(MODULE, "list_binary_tests", return_value=["a::b"]):
                    self.assertEqual(
                        MODULE.main(
                            [
                                "unpack-bin",
                                "--bin-artifact",
                                str(bin_art),
                                "--rust-dir",
                                str(rust),
                                "--out-bin",
                                str(unpacked2),
                            ]
                        ),
                        1,
                    )
                self.assertFalse(unpacked2.exists())

                # Metadata test_count mismatch must fail closed and remove unpacked binary
                meta_path = bin_art / "metadata.json"
                meta = json.loads(meta_path.read_text(encoding="utf-8"))
                meta["test_count"] = 99
                meta_path.write_text(json.dumps(meta), encoding="utf-8")
                self.assertEqual(
                    MODULE.main(
                        [
                            "unpack-bin",
                            "--bin-artifact",
                            str(bin_art),
                            "--rust-dir",
                            str(rust),
                            "--out-bin",
                            str(unpacked2),
                        ]
                    ),
                    1,
                )
                self.assertFalse(unpacked2.exists())

    def test_ci_native_delta_extra_skips_and_shards_match_1488_fields(self):
        import re

        ci_path = SCRIPTS_DIR.parent / "workflows/ci.yml"
        text = ci_path.read_text(encoding="utf-8")
        # Extract the rust-test-s-native and s-fields-native-1488 job blocks directly
        # without requiring PyYAML in minimal Python test environments.
        def job_block(job_id: str) -> str:
            m = re.search(rf"^  {re.escape(job_id)}:\n(.*?)(?=^  [a-zA-Z0-9_-]+:\n|\Z)", text, re.S | re.M)
            self.assertIsNotNone(m, f"missing job {job_id}")
            return m.group(1)

        delta_job = job_block("rust-test-s-native")
        fields_job = job_block("s-fields-native-1488")

        # Both jobs must share identical rust gate and prebuilt binary dependency
        self.assertIn("if: needs.changes.outputs.rust == 'true'", delta_job)
        self.assertIn("if: needs.changes.outputs.rust == 'true'", fields_job)
        self.assertIn("rust-build-s-native-bin", delta_job)
        self.assertIn("rust-build-s-native-bin", fields_job)

        # Shard matrix must provide a complete contiguous 0..(N-1) dual-bin partition
        # matching S_NATIVE_SHARDS (N >= 4) and use both native-full and native-heavy artifacts.
        m_shards = re.search(r"shard:\s*\[([0-9,\s]+)\]", delta_job)
        self.assertIsNotNone(m_shards, "missing shard matrix in rust-test-s-native")
        shards = [int(tok.strip()) for tok in m_shards.group(1).split(",") if tok.strip()]
        self.assertGreaterEqual(len(shards), 4, f"expected >= 4 shards, got {shards!r}")
        self.assertEqual(shards, list(range(len(shards))))
        m_env_shards = re.search(r'S_NATIVE_SHARDS:\s*"(\d+)"', delta_job)
        self.assertIsNotNone(m_env_shards, "missing S_NATIVE_SHARDS in rust-test-s-native")
        self.assertEqual(int(m_env_shards.group(1)), len(shards))
        self.assertIn("rust-build-s-native-list", delta_job)
        self.assertIn("--profile native-full", delta_job)
        self.assertIn("--profile native-heavy", delta_job)
        self.assertIn("--heavy-prebuilt-bin", delta_job)
        self.assertIn("--tests-file", delta_job)
        self.assertIn("--profile native-heavy", fields_job)

        # Every extra skipped lock appended to native-1488-locks.txt must be explicitly
        # required to pass by s-fields-native-1488.
        m_heredoc = re.search(
            r"cat <<'EOF' >> \"\$RUNNER_TEMP/native-1488-locks\.txt\"\n(.*?)\n[ ]*EOF",
            delta_job,
            re.S,
        )
        self.assertIsNotNone(m_heredoc, "missing extra #1488 fields/union skip heredoc")
        skipped = []
        for raw_line in m_heredoc.group(1).splitlines():
            line = raw_line.strip()
            self.assertTrue(line.startswith("bin "), f"unexpected skip entry: {raw_line!r}")
            skipped.append(line.split(" ", 1)[1])
        self.assertEqual(len(skipped), 5)
        self.assertEqual(len(skipped), len(set(skipped)))

        required_in_fields = set()
        for m_req in re.finditer(r"require_passed\s+\S+\s+\\\n((?:\s+\S+(?:\s*\\)?\n?)+)", fields_job):
            for tok in m_req.group(1).replace("\\", "").split():
                required_in_fields.add(tok)
        for name in skipped:
            self.assertIn(name, required_in_fields, f"{name} skipped in rust-test-s-native but not require_passed in s-fields-native-1488")

    def test_base_profile_package_unpack_and_unified_base_artifact_verify(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            rust, base_log, native_log = _make_fake_repo(
                root, base_tests=["a::b", "c::d"], native_tests=["a::b", "c::d", "n::e"]
            )
            base_art = root / "art-base-bin"
            native_art = root / "art-native-bin"
            unpacked_base = root / "unpacked-base/s_structure_session"
            unpacked_native = root / "unpacked-native/s_structure_session"
            fake_git = ("3" * 40, "4" * 40)

            with (
                mock.patch.object(MODULE, "git_identity", return_value=fake_git),
                mock.patch.dict(os.environ, {"RUNNER_ENVIRONMENT": "github-hosted"}, clear=False),
            ):
                self.assertEqual(
                    MODULE.main(
                        [
                            "package-bin",
                            "--profile",
                            "base",
                            "--build-log",
                            str(base_log),
                            "--rust-dir",
                            str(rust),
                            "--out-dir",
                            str(base_art),
                            "--codec",
                            "gzip",
                        ]
                    ),
                    0,
                )
                self.assertEqual(
                    MODULE.main(
                        [
                            "package-bin",
                            "--build-log",
                            str(native_log),
                            "--rust-dir",
                            str(rust),
                            "--out-dir",
                            str(native_art),
                            "--codec",
                            "gzip",
                        ]
                    ),
                    0,
                )

                env_out = root / "base.env"
                self.assertEqual(
                    MODULE.main(
                        [
                            "unpack-bin",
                            "--profile",
                            "base",
                            "--bin-artifact",
                            str(base_art),
                            "--rust-dir",
                            str(rust),
                            "--out-bin",
                            str(unpacked_base),
                            "--write-env",
                            str(env_out),
                        ]
                    ),
                    0,
                )
                env_map = dict(
                    line.split("=", 1)
                    for line in env_out.read_text(encoding="utf-8").splitlines()
                    if "=" in line
                )
                self.assertEqual(env_map["PREBUILT_BASE_BIN"], str(unpacked_base.resolve()))
                self.assertEqual(env_map["PREBUILT_BASE_SHA256"], MODULE.sha256_file(unpacked_base))
                self.assertEqual(
                    env_map["PREBUILT_BASE_METADATA_SHA256"],
                    MODULE.sha256_file(base_art / "metadata.json"),
                )

                # Cross-profile unpack must fail closed
                self.assertEqual(
                    MODULE.main(
                        [
                            "unpack-bin",
                            "--profile",
                            "native",
                            "--bin-artifact",
                            str(base_art),
                            "--rust-dir",
                            str(rust),
                            "--out-bin",
                            str(root / "wrong-profile/bin"),
                        ]
                    ),
                    1,
                )

                # Unified base bin artifact works directly as --base-artifact for unpack-and-verify
                verified_base_list = root / "verified.bin.base"
                verified_feature_list = root / "verified.bin.feature"
                self.assertEqual(
                    MODULE.main(
                        [
                            "unpack-and-verify",
                            "--bin-artifact",
                            str(native_art),
                            "--base-artifact",
                            str(base_art),
                            "--rust-dir",
                            str(rust),
                            "--out-bin",
                            str(unpacked_native),
                            "--out-base-list",
                            str(verified_base_list),
                            "--out-feature-list",
                            str(verified_feature_list),
                        ]
                    ),
                    0,
                )
                self.assertEqual(verified_base_list.read_text(encoding="utf-8"), "a::b\nc::d\n")
                self.assertEqual(verified_feature_list.read_text(encoding="utf-8"), "a::b\nc::d\nn::e\n")

                # Coherent tamper of bin.base + metadata.json (list_sha256 & test_count updated together
                # to hide a Native test inside base) must be rejected by live base binary --list check
                tampered_base = root / "art-base-tampered"
                shutil.copytree(base_art, tampered_base)
                fake_list = tampered_base / "bin.base"
                fake_list.write_text("a::b\nc::d\nn::e\n", encoding="utf-8")
                tmeta_path = tampered_base / "metadata.json"
                tmeta = json.loads(tmeta_path.read_text(encoding="utf-8"))
                tmeta["list_sha256"] = MODULE.sha256_file(fake_list)
                tmeta["test_count"] = 3
                tmeta_path.write_text(json.dumps(tmeta), encoding="utf-8")
                tampered_out_bin = root / "tampered-out/s_structure_session"
                tampered_out_list = root / "tampered-out/verified.bin.base"
                self.assertEqual(
                    MODULE.main(
                        [
                            "unpack-and-verify",
                            "--bin-artifact",
                            str(native_art),
                            "--base-artifact",
                            str(tampered_base),
                            "--rust-dir",
                            str(rust),
                            "--out-bin",
                            str(tampered_out_bin),
                            "--out-base-list",
                            str(tampered_out_list),
                        ]
                    ),
                    1,
                )
                self.assertFalse(tampered_out_bin.exists())
                self.assertFalse(tampered_out_list.exists())

                # Ambiguous base artifact (both metadata.json and base-metadata.json) rejected
                (base_art / "base-metadata.json").write_text("{}", encoding="utf-8")
                self.assertEqual(
                    MODULE.main(
                        [
                            "unpack-and-verify",
                            "--bin-artifact",
                            str(native_art),
                            "--base-artifact",
                            str(base_art),
                            "--rust-dir",
                            str(rust),
                            "--out-bin",
                            str(root / "ambig/bin"),
                        ]
                    ),
                    1,
                )
                (base_art / "base-metadata.json").unlink()

                # Base metadata test_count mismatch rejected
                meta_path = base_art / "metadata.json"
                meta = json.loads(meta_path.read_text(encoding="utf-8"))
                meta["test_count"] = 999
                meta_path.write_text(json.dumps(meta), encoding="utf-8")
                self.assertEqual(
                    MODULE.main(
                        [
                            "unpack-and-verify",
                            "--bin-artifact",
                            str(native_art),
                            "--base-artifact",
                            str(base_art),
                            "--rust-dir",
                            str(rust),
                            "--out-bin",
                            str(root / "bad-count/bin"),
                        ]
                    ),
                    1,
                )

    def test_delta_script_with_lpt_weights_balances_heavy_tests_and_rejects_unreadable(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            base_tests = ["a::base"]
            delta_tests = ["n::heavy_a", "n::heavy_b", "n::light_1", "n::light_2", "n::light_3", "n::edge_space "]
            rust, base_log, native_log = _make_fake_repo(
                root, base_tests=base_tests, native_tests=base_tests + delta_tests
            )
            base_art = root / "art-base"
            native_art = root / "art-native"
            unpacked = root / "unpacked/s_structure_session"
            out_base_list = root / "verified.bin.base"
            out_feature_list = root / "verified.bin.feature"
            fake_git = ("5" * 40, "6" * 40)

            with (
                mock.patch.object(MODULE, "git_identity", return_value=fake_git),
                mock.patch.dict(os.environ, {"RUNNER_ENVIRONMENT": "github-hosted"}, clear=False),
            ):
                self.assertEqual(
                    MODULE.main(
                        [
                            "package-bin",
                            "--profile",
                            "base",
                            "--build-log",
                            str(base_log),
                            "--rust-dir",
                            str(rust),
                            "--out-dir",
                            str(base_art),
                            "--codec",
                            "gzip",
                        ]
                    ),
                    0,
                )
                self.assertEqual(
                    MODULE.main(
                        [
                            "package-bin",
                            "--build-log",
                            str(native_log),
                            "--rust-dir",
                            str(rust),
                            "--out-dir",
                            str(native_art),
                            "--codec",
                            "gzip",
                        ]
                    ),
                    0,
                )
                self.assertEqual(
                    MODULE.main(
                        [
                            "unpack-and-verify",
                            "--bin-artifact",
                            str(native_art),
                            "--base-artifact",
                            str(base_art),
                            "--rust-dir",
                            str(rust),
                            "--out-bin",
                            str(unpacked),
                            "--out-base-list",
                            str(out_base_list),
                            "--out-feature-list",
                            str(out_feature_list),
                        ]
                    ),
                    0,
                )

            weights = root / "weights.tsv"
            weights.write_text(
                "20.00\tn::heavy_a\n15.00\tn::heavy_b\n0.10\tn::light_1\n0.10\tn::light_2\n",
                encoding="utf-8",
            )
            executed_by_shard: list[list[str]] = []
            for i in range(2):
                ran_file = root / f"ran-{i}.txt"
                env = dict(os.environ)
                env.update(
                    {
                        "CI_DELTA_TARGETS": "bin",
                        "CI_DELTA_PREBUILT_BIN": str(unpacked),
                        "CI_DELTA_BASE_LIST": str(out_base_list),
                        "CI_DELTA_FEATURE_LIST": str(out_feature_list),
                        "CI_DELTA_WEIGHTS_FILE": str(weights),
                        "CI_TEST_PART": f"{i}/2",
                        "RECORD_RAN_FILE": str(ran_file),
                    }
                )
                proc = subprocess.run(
                    [str(SCRIPTS_DIR / "test-feature-delta.sh"), "s_capture_native_testonly"],
                    cwd=rust,
                    env=env,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    text=True,
                    check=False,
                )
                self.assertEqual(proc.returncode, 0, proc.stderr)
                ran = [line for line in ran_file.read_text(encoding="utf-8").splitlines() if line]
                executed_by_shard.append(ran)

            all_ran = [t for shard_ran in executed_by_shard for t in shard_ran]
            self.assertEqual(sorted(all_ran), sorted(delta_tests))
            self.assertEqual(len(all_ran), len(set(all_ran)))
            # Heavy tests must be split across shard 0 and shard 1
            heavy_shards = [i for i, shard_ran in enumerate(executed_by_shard) for t in shard_ran if "heavy_" in t]
            self.assertEqual(len(set(heavy_shards)), 2)

            # With RUST_TEST_THREADS=4 and heavy test >= 10s, prebuilt mode head-starts the heaviest test
            head_ran: list[str] = []
            head_starts = 0
            for i in range(2):
                ran_file = root / f"head-ran-{i}.txt"
                env_hs = dict(os.environ)
                env_hs.update(
                    {
                        "CI_DELTA_TARGETS": "bin",
                        "CI_DELTA_PREBUILT_BIN": str(unpacked),
                        "CI_DELTA_BASE_LIST": str(out_base_list),
                        "CI_DELTA_FEATURE_LIST": str(out_feature_list),
                        "CI_DELTA_WEIGHTS_FILE": str(weights),
                        "CI_TEST_PART": f"{i}/2",
                        "RUST_TEST_THREADS": "4",
                        "RECORD_RAN_FILE": str(ran_file),
                    }
                )
                proc_hs = subprocess.run(
                    [str(SCRIPTS_DIR / "test-feature-delta.sh"), "s_capture_native_testonly"],
                    cwd=rust,
                    env=env_hs,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    text=True,
                    check=False,
                )
                self.assertEqual(proc_hs.returncode, 0, proc_hs.stderr)
                if "feature_delta head_start" in proc_hs.stdout:
                    self.assertIn("threads=1+3", proc_hs.stdout)
                    head_starts += 1
                head_ran.extend(
                    line for line in ran_file.read_text(encoding="utf-8").splitlines() if line
                )
            self.assertGreaterEqual(head_starts, 1)
            self.assertEqual(sorted(head_ran), sorted(delta_tests))
            self.assertEqual(len(head_ran), len(set(head_ran)))

            # Unreadable weights file must fail closed
            env_bad = dict(os.environ)
            env_bad.update(
                {
                    "CI_DELTA_TARGETS": "bin",
                    "CI_DELTA_PREBUILT_BIN": str(unpacked),
                    "CI_DELTA_BASE_LIST": str(out_base_list),
                    "CI_DELTA_FEATURE_LIST": str(out_feature_list),
                    "CI_DELTA_WEIGHTS_FILE": str(root / "missing-weights.tsv"),
                    "CI_TEST_PART": "0/2",
                }
            )
            proc_bad = subprocess.run(
                [str(SCRIPTS_DIR / "test-feature-delta.sh"), "s_capture_native_testonly"],
                cwd=rust,
                env=env_bad,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                check=False,
            )
            self.assertEqual(proc_bad.returncode, 1)
            self.assertIn("Feature delta weights file unreadable", proc_bad.stderr)

            # Checked-in s-native-delta-weights.tsv parses cleanly with positive finite weights
            real_weights = SCRIPTS_DIR / "s-native-delta-weights.tsv"
            self.assertTrue(real_weights.is_file())
            parsed_count = 0
            for raw in real_weights.read_text(encoding="utf-8").splitlines():
                line = raw.strip()
                if not line or line.startswith("#"):
                    continue
                sec, name = line.split("\t", 1)
                self.assertGreaterEqual(float(sec), 0.0)
                self.assertTrue(name)
                parsed_count += 1
            self.assertGreaterEqual(parsed_count, 400)

    def test_economic_lib_profile_roundtrip_rejects_mismatches_and_weights_valid(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            rust = root / "rust"
            (rust / "src").mkdir(parents=True)
            (rust / "Cargo.toml").write_text('[package]\nname = "newchan_rust"\n', encoding="utf-8")
            (rust / "src/lib.rs").write_text("// stub lib\n", encoding="utf-8")
            target_dir = rust / "target/debug/deps"
            target_dir.mkdir(parents=True)
            lib_bin = target_dir / "newchan_rust-econ"
            listed = "\\n".join(
                f"{t}: test"
                for t in [
                    "economic_session::tests::case_a",
                    "history_simulation::tests::case_b",
                    "session_protocol::tests::case_c",
                    "session_transport::tests::case_d",
                    "unrelated_theta::tests::case_e",
                ]
            )
            lib_bin.write_text(
                f"#!/usr/bin/env bash\nset -euo pipefail\nif [[ \"${{1:-}}\" == \"--list\" ]]; then\n  printf '{listed}\\n'\n  exit 0\nfi\nexit 0\n",
                encoding="utf-8",
            )
            lib_bin.chmod(0o755)
            lib_log = root / "economic-lib-build.json"
            lib_log.write_text(
                "\n".join(
                    [
                        json.dumps(
                            {
                                "reason": "compiler-artifact",
                                "manifest_path": str(rust / "Cargo.toml"),
                                "target": {
                                    "name": "newchan_rust",
                                    "kind": ["cdylib", "rlib"],
                                    "src_path": str(rust / "src/lib.rs"),
                                },
                                "profile": {"test": True},
                                "features": ["default", "s_economic_slim_lib_testonly", "s_session"],
                                "executable": str(lib_bin),
                            }
                        ),
                        json.dumps({"reason": "build-finished", "success": True}),
                    ]
                )
                + "\n",
                encoding="utf-8",
            )

            art_dir = root / "art-econ"
            unpacked = root / "unpacked/newchan_rust_lib"
            env_out = root / "github.env"
            fake_git = ("a" * 40, "b" * 40)
            with (
                mock.patch.object(MODULE, "git_identity", return_value=fake_git),
                mock.patch.dict(os.environ, {"RUNNER_ENVIRONMENT": "github-hosted"}, clear=False),
            ):
                self.assertEqual(
                    MODULE.main(
                        [
                            "package-bin",
                            "--profile",
                            "economic-lib",
                            "--build-log",
                            str(lib_log),
                            "--rust-dir",
                            str(rust),
                            "--out-dir",
                            str(art_dir),
                            "--codec",
                            "gzip",
                        ]
                    ),
                    0,
                )
                # Wrong profile (base) must reject economic-lib artifact
                self.assertEqual(
                    MODULE.main(
                        [
                            "unpack-bin",
                            "--profile",
                            "base",
                            "--bin-artifact",
                            str(art_dir),
                            "--rust-dir",
                            str(rust),
                            "--out-bin",
                            str(unpacked),
                        ]
                    ),
                    1,
                )
                self.assertEqual(
                    MODULE.main(
                        [
                            "unpack-bin",
                            "--profile",
                            "economic-lib",
                            "--bin-artifact",
                            str(art_dir),
                            "--rust-dir",
                            str(rust),
                            "--out-bin",
                            str(unpacked),
                            "--write-env",
                            str(env_out),
                        ]
                    ),
                    0,
                )
                # Legacy non-slim feature closure must be rejected by economic-lib profile
                old_econ_log = root / "old-econ-lib.json"
                old_econ_log.write_text(
                    lib_log.read_text(encoding="utf-8").replace('"s_economic_slim_lib_testonly", ', ""),
                    encoding="utf-8",
                )
                with self.assertRaisesRegex(ValueError, "feature closure mismatch for economic-lib"):
                    MODULE.select_s_session_bin(
                        old_econ_log.read_text(encoding="utf-8"), rust, rust / "target", "economic-lib"
                    )
                # Wrong target kind (bin log) must be rejected by economic-lib profile
                wrong_kind_log = root / "wrong-kind.json"
                wrong_kind_log.write_text(
                    lib_log.read_text(encoding="utf-8").replace('["cdylib", "rlib"]', '["bin"]'),
                    encoding="utf-8",
                )
                self.assertEqual(
                    MODULE.main(
                        [
                            "package-bin",
                            "--profile",
                            "economic-lib",
                            "--build-log",
                            str(wrong_kind_log),
                            "--rust-dir",
                            str(rust),
                            "--out-dir",
                            str(root / "art-wrong"),
                            "--codec",
                            "gzip",
                        ]
                    ),
                    1,
                )

            env_map = dict(line.split("=", 1) for line in env_out.read_text(encoding="utf-8").splitlines() if line)
            self.assertEqual(env_map["PREBUILT_ECONOMIC_LIB_BIN"], str(unpacked.resolve()))
            self.assertEqual(len(env_map["PREBUILT_ECONOMIC_LIB_SHA256"]), 64)
            self.assertEqual(len(env_map["PREBUILT_ECONOMIC_LIB_METADATA_SHA256"]), 64)

            # Checked-in s-economic-test-weights.tsv parses cleanly with finite non-negative weights and unique keys
            econ_weights = SCRIPTS_DIR / "s-economic-test-weights.tsv"
            self.assertTrue(econ_weights.is_file())
            seen_names: set[str] = set()
            for raw in econ_weights.read_text(encoding="utf-8").splitlines():
                line = raw.strip()
                if not line or line.startswith("#"):
                    continue
                sec, name = line.split("\t", 1)
                val = float(sec)
                self.assertTrue(math.isfinite(val))
                self.assertGreaterEqual(val, 0.0)
                self.assertTrue(name and name not in seen_names)
                seen_names.add(name)
            self.assertGreaterEqual(len(seen_names), 350)


    def test_package_rejects_non_slim_base_and_native_closures(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            rust, base_log, native_log = _make_fake_repo(root, base_tests=["a::t1"], native_tests=["a::t1", "a::t2"])
            old_base_log = root / "old_base.json"
            old_base_log.write_text(base_log.read_text(encoding="utf-8").replace('"s_bin_slim_lib_testonly", ', ""), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "feature closure mismatch for base"):
                MODULE.select_s_session_bin(old_base_log.read_text(encoding="utf-8"), rust, rust / "target", "base")
            old_native_log = root / "old_native.json"
            old_native_log.write_text(native_log.read_text(encoding="utf-8").replace('"s_bin_slim_lib_testonly", ', ""), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "feature closure mismatch for native"):
                MODULE.select_s_session_bin(old_native_log.read_text(encoding="utf-8"), rust, rust / "target", "native")

    def test_feature_delta_custom_base_features_and_validation(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            rust = root / "rust"
            rust.mkdir()
            fake_bin = root / "bin"
            fake_bin.mkdir()
            calls_log = root / "cargo-calls.log"
            fake_cargo = fake_bin / "cargo"
            fake_cargo.write_text(
                "#!/usr/bin/env bash\n"
                "set -euo pipefail\n"
                "printf '%s\\n' \"$*\" >> \"$FAKE_CARGO_LOG\"\n"
                "features=\"\"\n"
                "is_list=0\n"
                "prev=\"\"\n"
                "for arg in \"$@\"; do\n"
                "  if [[ \"$prev\" == \"--features\" ]]; then features=\"$arg\"; fi\n"
                "  if [[ \"$arg\" == \"--list\" ]]; then is_list=1; fi\n"
                "  prev=\"$arg\"\n"
                "done\n"
                "if (( is_list == 1 )); then\n"
                "  printf 's_content::tests::base_case: test\\n'\n"
                "  if [[ \",$features,\" == *\",s_capture_native_testonly,\"* ]]; then\n"
                "    printf 's_content::tests::native_only_case: test\\n'\n"
                "  fi\n"
                "fi\n",
                encoding="utf-8",
            )
            fake_cargo.chmod(0o755)

            env = dict(os.environ)
            env.update(
                {
                    "PATH": f"{fake_bin}:{os.environ.get('PATH', '')}",
                    "FAKE_CARGO_LOG": str(calls_log),
                    "CI_DELTA_TARGETS": "lib",
                    "CI_DELTA_BASE_FEATURES": "s_session,s_content_slim_lib_testonly",
                }
            )
            proc = subprocess.run(
                [str(SCRIPTS_DIR / "test-feature-delta.sh"), "s_capture_native_testonly"],
                cwd=rust,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            calls = calls_log.read_text(encoding="utf-8").splitlines()
            self.assertEqual(len(calls), 3)
            self.assertIn("--features s_session,s_content_slim_lib_testonly --lib", calls[0])
            self.assertIn("--features s_session,s_content_slim_lib_testonly,s_capture_native_testonly --lib", calls[1])
            self.assertIn("--exact s_content::tests::native_only_case", calls[2])

            for bad_base, expected_err in [
                ("", "Invalid CI_DELTA_BASE_FEATURES"),
                ("s_session, bad", "Invalid CI_DELTA_BASE_FEATURES"),
                ("s_session,", "Invalid CI_DELTA_BASE_FEATURES"),
                ("s_content_slim_lib_testonly", "must include s_session"),
                ("s_session,s_capture_native_testonly", "must not already include target feature"),
            ]:
                bad_env = dict(env)
                bad_env["CI_DELTA_BASE_FEATURES"] = bad_base
                proc_bad = subprocess.run(
                    [str(SCRIPTS_DIR / "test-feature-delta.sh"), "s_capture_native_testonly"],
                    cwd=rust,
                    env=bad_env,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    text=True,
                    check=False,
                )
                self.assertEqual(proc_bad.returncode, 64, (bad_base, proc_bad.stderr))
                self.assertIn(expected_err, proc_bad.stderr)

            prebuilt_bin = root / "fake-prebuilt"
            prebuilt_bin.write_text("#!/usr/bin/env bash\nexit 0\n", encoding="utf-8")
            prebuilt_bin.chmod(0o755)
            base_list = root / "base.list"
            feat_list = root / "feat.list"
            base_list.write_text("a::t1\n", encoding="utf-8")
            feat_list.write_text("a::t1\na::t2\n", encoding="utf-8")
            prebuilt_env = dict(env)
            prebuilt_env.update(
                {
                    "CI_DELTA_TARGETS": "bin",
                    "CI_DELTA_PREBUILT_BIN": str(prebuilt_bin),
                    "CI_DELTA_BASE_LIST": str(base_list),
                    "CI_DELTA_FEATURE_LIST": str(feat_list),
                    "CI_DELTA_BASE_FEATURES": "s_session",
                }
            )
            proc_prebuilt = subprocess.run(
                [str(SCRIPTS_DIR / "test-feature-delta.sh"), "s_capture_native_testonly"],
                cwd=rust,
                env=prebuilt_env,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                check=False,
            )
            self.assertEqual(proc_prebuilt.returncode, 64, proc_prebuilt.stderr)
            self.assertIn("CI_DELTA_BASE_FEATURES cannot be set in prebuilt mode", proc_prebuilt.stderr)

    def test_verify_native_delta_coverage_happy_and_negative_cases(self):
        base_tests = ["a::base_1", "a::base_2", "a::base_3"]
        full_tests = base_tests + ["n::delta_1", "n::delta_2"]
        subset_tests = ["a::base_2", "n::delta_1", "n::delta_2"]
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            rust, base_log, subset_log = _make_fake_repo(
                root, base_tests=base_tests, native_tests=subset_tests
            )
            unpack_root = root / "unpack-root"

            def make_bin_and_log(name: str, tests: list[str], features: list[str]) -> pathlib.Path:
                exe = rust / "target/debug/deps" / name
                listed = "\\n".join(f"{t}: test" for t in tests)
                exe.write_text(
                    "#!/usr/bin/env bash\nset -euo pipefail\n"
                    f"if [[ \"${{1:-}}\" == \"--list\" ]]; then printf '{listed}\\n'; exit 0; fi\n"
                    "exit 0\n",
                    encoding="utf-8",
                )
                exe.chmod(0o755)
                log = root / f"{name}.json"
                log.write_text(
                    json.dumps({
                        "reason": "compiler-artifact",
                        "profile": {"test": True},
                        "executable": str(exe),
                        "features": features,
                        "target": {
                            "name": "s_structure_session",
                            "kind": ["bin"],
                            "src_path": str(rust / "src/bin/s_structure_session.rs"),
                        },
                        "manifest_path": str(rust / "Cargo.toml"),
                    })
                    + "\n"
                    + json.dumps({"reason": "build-finished", "success": True})
                    + "\n",
                    encoding="utf-8",
                )
                return log

            full_log = make_bin_and_log("s_structure_session-full", full_tests, NATIVE_FULL_FEATURES)
            base_art = root / "art-base"
            subset_art = root / "art-subset"
            full_art = root / "art-full"
            fake_git = ("a" * 40, "b" * 40)

            with (
                mock.patch.object(MODULE, "git_identity", return_value=fake_git),
                mock.patch.dict(os.environ, {"RUNNER_ENVIRONMENT": "github-hosted"}, clear=False),
            ):
                self.assertEqual(
                    MODULE.main(["package-bin", "--profile", "base", "--build-log", str(base_log), "--rust-dir", str(rust), "--out-dir", str(base_art), "--codec", "gzip"]),
                    0,
                )
                self.assertEqual(
                    MODULE.main(["package-bin", "--profile", "native", "--build-log", str(subset_log), "--rust-dir", str(rust), "--out-dir", str(subset_art), "--codec", "gzip"]),
                    0,
                )
                self.assertEqual(
                    MODULE.main(["package-bin", "--profile", "native-full", "--build-log", str(full_log), "--rust-dir", str(rust), "--out-dir", str(full_art), "--codec", "gzip"]),
                    0,
                )

                # Happy path: unpacks all 3 real binaries, verifies sha256/manifest_dir/runner_environment,
                # runs live --list on all 3, and proves base <= full & (full - base) == (subset - base).
                self.assertEqual(
                    MODULE.main([
                        "verify-native-delta-coverage",
                        "--base-artifact", str(base_art),
                        "--subset-artifact", str(subset_art),
                        "--full-artifact", str(full_art),
                        "--rust-dir", str(rust),
                        "--unpack-root", str(unpack_root),
                    ]),
                    0,
                )

                # 1. Cross-runner mismatch must fail (same fail-closed rule as unpack-and-verify)
                with mock.patch.dict(os.environ, {"RUNNER_ENVIRONMENT": "self-hosted"}, clear=False):
                    self.assertEqual(
                        MODULE.main([
                            "verify-native-delta-coverage",
                            "--base-artifact", str(base_art),
                            "--subset-artifact", str(subset_art),
                            "--full-artifact", str(full_art),
                            "--rust-dir", str(rust),
                            "--unpack-root", str(unpack_root),
                        ]),
                        1,
                    )

                # 2. Self-consistently forged bin.full + metadata.json against real full binary MUST FAIL
                # because live --list of the unpacked full binary disagrees with bin.full!
                full_forged_list = root / "art-full-forged-list"
                shutil.copytree(full_art, full_forged_list)
                lp = full_forged_list / "bin.full"
                forged_names = base_tests + ["n::delta_1"]
                lp.write_text("\n".join(forged_names) + "\n", encoding="utf-8")
                mp = full_forged_list / "metadata.json"
                meta = json.loads(mp.read_text(encoding="utf-8"))
                meta["test_count"] = len(forged_names)
                meta["list_sha256"] = MODULE.sha256_file(lp)
                mp.write_text(json.dumps(meta, indent=2, sort_keys=True) + "\n", encoding="utf-8")
                self.assertEqual(
                    MODULE.main([
                        "verify-native-delta-coverage",
                        "--base-artifact", str(base_art),
                        "--subset-artifact", str(subset_art),
                        "--full-artifact", str(full_forged_list),
                        "--rust-dir", str(rust),
                        "--unpack-root", str(unpack_root),
                    ]),
                    1,
                )

                # 3. Real subset binary missing a delta test must fail
                sub_missing_log = make_bin_and_log("s_structure_session-sub-miss", ["a::base_2", "n::delta_1"], NATIVE_FEATURES)
                sub_missing_art = root / "art-sub-missing"
                self.assertEqual(
                    MODULE.main(["package-bin", "--profile", "native", "--build-log", str(sub_missing_log), "--rust-dir", str(rust), "--out-dir", str(sub_missing_art), "--codec", "gzip"]),
                    0,
                )
                self.assertEqual(
                    MODULE.main([
                        "verify-native-delta-coverage",
                        "--base-artifact", str(base_art),
                        "--subset-artifact", str(sub_missing_art),
                        "--full-artifact", str(full_art),
                        "--rust-dir", str(rust),
                        "--unpack-root", str(unpack_root),
                    ]),
                    1,
                )

                # 4. Real full binary removing a base test must fail
                full_removed_log = make_bin_and_log("s_structure_session-full-rem", ["a::base_1", "a::base_2", "n::delta_1", "n::delta_2"], NATIVE_FULL_FEATURES)
                full_removed_art = root / "art-full-removed"
                self.assertEqual(
                    MODULE.main(["package-bin", "--profile", "native-full", "--build-log", str(full_removed_log), "--rust-dir", str(rust), "--out-dir", str(full_removed_art), "--codec", "gzip"]),
                    0,
                )
                self.assertEqual(
                    MODULE.main([
                        "verify-native-delta-coverage",
                        "--base-artifact", str(base_art),
                        "--subset-artifact", str(subset_art),
                        "--full-artifact", str(full_removed_art),
                        "--rust-dir", str(rust),
                        "--unpack-root", str(unpack_root),
                    ]),
                    1,
                )

                # 5. Real subset binary introducing an extra test not in full build must fail
                sub_extra_log = make_bin_and_log("s_structure_session-sub-extra", ["a::base_2", "n::delta_1", "n::delta_2", "n::phantom"], NATIVE_FEATURES)
                sub_extra_art = root / "art-sub-extra"
                self.assertEqual(
                    MODULE.main(["package-bin", "--profile", "native", "--build-log", str(sub_extra_log), "--rust-dir", str(rust), "--out-dir", str(sub_extra_art), "--codec", "gzip"]),
                    0,
                )
                self.assertEqual(
                    MODULE.main([
                        "verify-native-delta-coverage",
                        "--base-artifact", str(base_art),
                        "--subset-artifact", str(sub_extra_art),
                        "--full-artifact", str(full_art),
                        "--rust-dir", str(rust),
                        "--unpack-root", str(unpack_root),
                    ]),
                    1,
                )

                # 6. manifest_dir mismatch in full artifact must fail
                full_bad_dir = root / "art-full-dir"
                shutil.copytree(full_art, full_bad_dir)
                mp2 = full_bad_dir / "metadata.json"
                m2 = json.loads(mp2.read_text(encoding="utf-8"))
                m2["manifest_dir"] = "/tmp/other/rust"
                mp2.write_text(json.dumps(m2, indent=2, sort_keys=True) + "\n", encoding="utf-8")
                self.assertEqual(
                    MODULE.main([
                        "verify-native-delta-coverage",
                        "--base-artifact", str(base_art),
                        "--subset-artifact", str(subset_art),
                        "--full-artifact", str(full_bad_dir),
                        "--rust-dir", str(rust),
                        "--unpack-root", str(unpack_root),
                    ]),
                    1,
                )

    def test_feature_delta_allow_subset_base_prebuilt_and_ci_wiring(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            rust = root / "rust"
            rust.mkdir()
            ran_file = root / "ran.txt"
            prebuilt_bin = root / "fake-prebuilt"
            prebuilt_bin.write_text(
                "#!/usr/bin/env bash\n"
                "set -euo pipefail\n"
                "if [[ \"${1:-}\" == \"--list\" ]]; then\n"
                "  printf 'a::base_2: test\\nn::delta_1: test\\nn::delta_2: test\\n'\n"
                "  exit 0\n"
                "fi\n"
                "shift\n"
                "for t in \"$@\"; do echo \"$t\" >> \"$RECORD_RAN_FILE\"; done\n",
                encoding="utf-8",
            )
            prebuilt_bin.chmod(0o755)
            base_list = root / "base.list"
            feat_list = root / "feat.list"
            base_list.write_text("a::base_1\na::base_2\n", encoding="utf-8")
            feat_list.write_text("a::base_2\nn::delta_1\nn::delta_2\n", encoding="utf-8")

            base_env = dict(os.environ)
            base_env.update({
                "CI_DELTA_TARGETS": "bin",
                "CI_DELTA_PREBUILT_BIN": str(prebuilt_bin),
                "CI_DELTA_BASE_LIST": str(base_list),
                "CI_DELTA_FEATURE_LIST": str(feat_list),
                "RECORD_RAN_FILE": str(ran_file),
            })
            # Without CI_DELTA_ALLOW_SUBSET_BASE=1, omitted base test fails closed (exit 1).
            proc_fail = subprocess.run(
                [str(SCRIPTS_DIR / "test-feature-delta.sh"), "s_capture_native_testonly"],
                cwd=rust, env=base_env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, check=False,
            )
            self.assertEqual(proc_fail.returncode, 1)
            self.assertIn("removed 1 tests", proc_fail.stderr)

            # With CI_DELTA_ALLOW_SUBSET_BASE=1 in prebuilt mode, executes exact delta.
            ok_env = dict(base_env)
            ok_env["CI_DELTA_ALLOW_SUBSET_BASE"] = "1"
            proc_ok = subprocess.run(
                [str(SCRIPTS_DIR / "test-feature-delta.sh"), "s_capture_native_testonly"],
                cwd=rust, env=ok_env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, check=False,
            )
            self.assertEqual(proc_ok.returncode, 0, proc_ok.stderr)
            self.assertEqual(ran_file.read_text(encoding="utf-8").splitlines(), ["n::delta_1", "n::delta_2"])

            # Invalid value or non-prebuilt mode must fail closed with exit 64.
            bad_val_env = dict(base_env)
            bad_val_env["CI_DELTA_ALLOW_SUBSET_BASE"] = "yes"
            proc_bad_val = subprocess.run(
                [str(SCRIPTS_DIR / "test-feature-delta.sh"), "s_capture_native_testonly"],
                cwd=rust, env=bad_val_env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, check=False,
            )
            self.assertEqual(proc_bad_val.returncode, 64)

            non_prebuilt_env = dict(os.environ)
            non_prebuilt_env["CI_DELTA_ALLOW_SUBSET_BASE"] = "1"
            proc_non_pb = subprocess.run(
                [str(SCRIPTS_DIR / "test-feature-delta.sh"), "s_capture_native_testonly"],
                cwd=rust, env=non_prebuilt_env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, check=False,
            )
            self.assertEqual(proc_non_pb.returncode, 64)

        # Verify ci.yml and rust-job-setup wiring
        ci_text = (SCRIPTS_DIR.parent / "workflows/ci.yml").read_text(encoding="utf-8")
        self.assertIn("s_native_heavy_subset_testonly", ci_text)
        self.assertIn("rust-build-s-native-list:", ci_text)
        self.assertIn("rust-test-s-native-coverage:", ci_text)
        self.assertIn("verify-native-delta-coverage", ci_text)
        self.assertIn("--heavy-artifact", ci_text)
        self.assertIn("s-native-heavy-bin-test", ci_text)
        setup_text = (SCRIPTS_DIR.parent / "actions/rust-job-setup/action.yml").read_text(encoding="utf-8")
        self.assertIn("rust-build-s-native-bin", setup_text)
        self.assertIn("rust-build-s-native-list", setup_text)

    def test_verify_native_delta_coverage_two_way_disjoint_union_and_fail_closed(self):
        part_a_features = sorted(MODULE.FEATURE_CLOSURES["native-part-a"])
        part_b_features = sorted(MODULE.FEATURE_CLOSURES["native-part-b"])
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            base_tests = ["a::base_1", "a::base_2"]
            full_tests = base_tests + ["n::delta_a1", "n::delta_b1", "n::delta_b2"]
            rust, base_log, _ = _make_fake_repo(root, base_tests=base_tests, native_tests=full_tests)
            unpack_root = root / "unpack"

            def make_bin_and_log(bin_name: str, listed: list[str], features: list[str]) -> pathlib.Path:
                b = rust / "target/debug/deps" / bin_name
                body = "".join(f"{t}: test\\n" for t in listed)
                b.write_text(
                    "#!/usr/bin/env bash\n"
                    "set -euo pipefail\n"
                    "if [[ \"${1:-}\" == \"--list\" ]]; then\n"
                    f"  printf '{body}'\n"
                    "  exit 0\n"
                    "fi\n"
                    "exit 0\n",
                    encoding="utf-8",
                )
                b.chmod(0o755)
                log = root / f"{bin_name}.json"
                log.write_text(
                    json.dumps({
                        "reason": "compiler-artifact",
                        "profile": {"test": True},
                        "executable": str(b),
                        "features": features,
                        "target": {
                            "name": "s_structure_session",
                            "kind": ["bin"],
                            "src_path": str(rust / "src/bin/s_structure_session.rs"),
                        },
                        "manifest_path": str(rust / "Cargo.toml"),
                    })
                    + "\n"
                    + json.dumps({"reason": "build-finished", "success": True})
                    + "\n",
                    encoding="utf-8",
                )
                return log

            full_log = make_bin_and_log("s_structure_session-full2", full_tests, NATIVE_FULL_FEATURES)
            part_a_log = make_bin_and_log("s_structure_session-pa", ["a::base_2", "n::delta_a1"], part_a_features)
            part_b_log = make_bin_and_log("s_structure_session-pb", ["n::delta_b1", "n::delta_b2"], part_b_features)
            part_b_overlap_log = make_bin_and_log("s_structure_session-pb-ov", ["n::delta_a1", "n::delta_b1", "n::delta_b2"], part_b_features)
            part_b_miss_log = make_bin_and_log("s_structure_session-pb-miss", ["n::delta_b1"], part_b_features)
            part_b_extra_log = make_bin_and_log("s_structure_session-pb-ext", ["n::delta_b1", "n::delta_b2", "n::phantom"], part_b_features)

            base_art = root / "art-base2"
            full_art = root / "art-full2"
            pa_art = root / "art-pa"
            pb_art = root / "art-pb"
            pb_ov_art = root / "art-pb-ov"
            pb_miss_art = root / "art-pb-miss"
            pb_ext_art = root / "art-pb-ext"
            fake_git = ("a" * 40, "b" * 40)

            with (
                mock.patch.object(MODULE, "git_identity", return_value=fake_git),
                mock.patch.dict(os.environ, {"RUNNER_ENVIRONMENT": "github-hosted"}, clear=False),
            ):
                for prof, log, out in [
                    ("base", base_log, base_art),
                    ("native-full", full_log, full_art),
                    ("native-part-a", part_a_log, pa_art),
                    ("native-part-b", part_b_log, pb_art),
                    ("native-part-b", part_b_overlap_log, pb_ov_art),
                    ("native-part-b", part_b_miss_log, pb_miss_art),
                    ("native-part-b", part_b_extra_log, pb_ext_art),
                ]:
                    self.assertEqual(
                        MODULE.main(["package-bin", "--profile", prof, "--build-log", str(log), "--rust-dir", str(rust), "--out-dir", str(out), "--codec", "gzip"]),
                        0,
                    )

                # Happy 4-binary verification
                self.assertEqual(
                    MODULE.main([
                        "verify-native-delta-coverage",
                        "--base-artifact", str(base_art),
                        "--subset-part-a-artifact", str(pa_art),
                        "--subset-part-b-artifact", str(pb_art),
                        "--full-artifact", str(full_art),
                        "--rust-dir", str(rust),
                        "--unpack-root", str(unpack_root),
                    ]),
                    0,
                )

                # unpack-and-verify accepts matching profile and rejects swapped part a/b profiles
                out_a = root / "unpacked-a"
                self.assertEqual(
                    MODULE.main([
                        "unpack-and-verify",
                        "--profile", "native-part-a",
                        "--bin-artifact", str(pa_art),
                        "--base-artifact", str(base_art),
                        "--rust-dir", str(rust),
                        "--out-bin", str(out_a),
                    ]),
                    0,
                )
                self.assertEqual(
                    MODULE.main([
                        "unpack-and-verify",
                        "--profile", "native-part-b",
                        "--bin-artifact", str(pa_art),
                        "--base-artifact", str(base_art),
                        "--rust-dir", str(rust),
                        "--out-bin", str(root / "unpacked-wrong"),
                    ]),
                    1,
                )

                # Overlap between part a and part b fails closed
                self.assertEqual(
                    MODULE.main([
                        "verify-native-delta-coverage",
                        "--base-artifact", str(base_art),
                        "--subset-part-a-artifact", str(pa_art),
                        "--subset-part-b-artifact", str(pb_ov_art),
                        "--full-artifact", str(full_art),
                        "--rust-dir", str(rust),
                        "--unpack-root", str(unpack_root),
                    ]),
                    1,
                )

                # Missing delta test fails closed
                self.assertEqual(
                    MODULE.main([
                        "verify-native-delta-coverage",
                        "--base-artifact", str(base_art),
                        "--subset-part-a-artifact", str(pa_art),
                        "--subset-part-b-artifact", str(pb_miss_art),
                        "--full-artifact", str(full_art),
                        "--rust-dir", str(rust),
                        "--unpack-root", str(unpack_root),
                    ]),
                    1,
                )

                # Extra test not in full fails closed
                self.assertEqual(
                    MODULE.main([
                        "verify-native-delta-coverage",
                        "--base-artifact", str(base_art),
                        "--subset-part-a-artifact", str(pa_art),
                        "--subset-part-b-artifact", str(pb_ext_art),
                        "--full-artifact", str(full_art),
                        "--rust-dir", str(rust),
                        "--unpack-root", str(unpack_root),
                    ]),
                    1,
                )

                # Swapping part_a and part_b artifacts fails closed on profile/schema check
                self.assertEqual(
                    MODULE.main([
                        "verify-native-delta-coverage",
                        "--base-artifact", str(base_art),
                        "--subset-part-a-artifact", str(pb_art),
                        "--subset-part-b-artifact", str(pa_art),
                        "--full-artifact", str(full_art),
                        "--rust-dir", str(rust),
                        "--unpack-root", str(unpack_root),
                    ]),
                    1,
                )

    def test_base_heavy_profile_package_unpack_and_cross_profile_rejection(self):
        heavy_features = [
            "default",
            "s_bin_slim_lib_testonly",
            "s_lock_subset_testonly",
            "s_s4_lock_subset_testonly",
            "s_session",
            "s_session_heavy_subset_testonly",
        ]
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            rust, _, _ = _make_fake_repo(root, base_tests=["a::b", "c::d"], native_tests=["a::b"])
            heavy_bin = rust / "target/debug/deps/s_structure_session-heavy"
            heavy_bin.write_text(
                "#!/usr/bin/env bash\n"
                "set -euo pipefail\n"
                "if [[ \"${1:-}\" == \"--list\" ]]; then\n"
                "  printf 'a::b: test\\n'\n"
                "  exit 0\n"
                "fi\n"
                "exit 0\n",
                encoding="utf-8",
            )
            heavy_bin.chmod(0o755)
            heavy_log = root / "heavy.json"
            heavy_log.write_text(
                json.dumps(
                    {
                        "reason": "compiler-artifact",
                        "profile": {"test": True},
                        "executable": str(heavy_bin),
                        "features": heavy_features,
                        "target": {
                            "name": "s_structure_session",
                            "kind": ["bin"],
                            "src_path": str(rust / "src/bin/s_structure_session.rs"),
                        },
                        "manifest_path": str(rust / "Cargo.toml"),
                    }
                )
                + "\n"
                + json.dumps({"reason": "build-finished", "success": True})
                + "\n",
                encoding="utf-8",
            )
            art = root / "art-heavy"
            unpacked = root / "unpacked/s_structure_session_heavy"
            env_out = root / "heavy.env"
            fake_git = ("7" * 40, "8" * 40)
            with (
                mock.patch.object(MODULE, "git_identity", return_value=fake_git),
                mock.patch.dict(os.environ, {"RUNNER_ENVIRONMENT": "github-hosted"}, clear=False),
            ):
                self.assertEqual(
                    MODULE.main(
                        [
                            "package-bin",
                            "--profile",
                            "base-heavy",
                            "--build-log",
                            str(heavy_log),
                            "--rust-dir",
                            str(rust),
                            "--out-dir",
                            str(art),
                            "--codec",
                            "gzip",
                        ]
                    ),
                    0,
                )
                self.assertEqual(
                    MODULE.main(
                        [
                            "unpack-bin",
                            "--profile",
                            "base-heavy",
                            "--bin-artifact",
                            str(art),
                            "--rust-dir",
                            str(rust),
                            "--out-bin",
                            str(unpacked),
                            "--write-env",
                            str(env_out),
                        ]
                    ),
                    0,
                )
                env_map = dict(
                    line.split("=", 1)
                    for line in env_out.read_text(encoding="utf-8").splitlines()
                    if "=" in line
                )
                self.assertEqual(env_map["PREBUILT_BASE_HEAVY_BIN"], str(unpacked.resolve()))
                self.assertEqual(env_map["PREBUILT_BASE_HEAVY_SHA256"], MODULE.sha256_file(unpacked))
                self.assertEqual(
                    MODULE.main(
                        [
                            "unpack-bin",
                            "--profile",
                            "base",
                            "--bin-artifact",
                            str(art),
                            "--rust-dir",
                            str(rust),
                            "--out-bin",
                            str(root / "wrong/bin"),
                        ]
                    ),
                    1,
                )

        ci_text = (SCRIPTS_DIR.parent / "workflows/ci.yml").read_text(encoding="utf-8")
        self.assertIn("rust-build-s-session-heavy-bin:", ci_text)
        self.assertIn("s_session_heavy_subset_testonly", ci_text)
        self.assertIn("--heavy-prebuilt-bin", ci_text)
        setup_text = (SCRIPTS_DIR.parent / "actions/rust-job-setup/action.yml").read_text(encoding="utf-8")
        self.assertIn("rust-build-s-session-heavy-bin", setup_text)

    def test_feature_delta_head_start_recovers_full_threads_and_propagates_chunk_failure(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            rust = root / "rust"
            rust.mkdir()
            base_tests = ["b::one"]
            light_tests = [f"n::a_fast_{k:02d}" for k in range(14)] + ["n::z_heavy_rest"]
            feat_tests = base_tests + ["n::heavy_head"] + light_tests
            base_list = root / "base.list"
            feat_list = root / "feat.list"
            base_list.write_text("\n".join(sorted(base_tests)) + "\n", encoding="utf-8")
            feat_list.write_text("\n".join(sorted(feat_tests)) + "\n", encoding="utf-8")
            weights = root / "weights.tsv"
            weights.write_text(
                "20.00\tn::heavy_head\n"
                "14.00\tn::z_heavy_rest\n"
                + "".join(f"0.10\tn::a_fast_{k:02d}\n" for k in range(14)),
                encoding="utf-8",
            )
            stub = root / "delta_thr_bin"
            stub.write_text(
                "#!/usr/bin/env bash\n"
                "set -euo pipefail\n"
                "if [[ \"${1:-}\" == \"--list\" ]]; then\n"
                + "".join(f"  printf '{t}: test\\n'\n" for t in feat_tests)
                + "  exit 0\n"
                "fi\n"
                "shift\n"
                "if [[ \"$*\" == \"n::heavy_head\" ]]; then\n"
                "  sleep 0.05\n"
                "elif [[ \"${RUST_TEST_THREADS:-}\" == \"3\" ]]; then\n"
                "  sleep 0.15\n"
                "fi\n"
                "printf '%s\\t%s\\n' \"${RUST_TEST_THREADS:-}\" \"$*\" >> \"$DELTA_THR_LOG\"\n"
                "for t in \"$@\"; do\n"
                "  if [[ \"${FAIL_TARGET:-}\" == \"$t\" ]]; then exit 101; fi\n"
                "done\n"
                "exit 0\n",
                encoding="utf-8",
            )
            stub.chmod(0o755)

            thr_log = root / "thr.log"
            env = dict(
                os.environ,
                CI_DELTA_TARGETS="bin",
                CI_DELTA_WEIGHTS_FILE=str(weights),
                CI_DELTA_PREBUILT_BIN=str(stub),
                CI_DELTA_BASE_LIST=str(base_list),
                CI_DELTA_FEATURE_LIST=str(feat_list),
                CI_TEST_PART="0/1",
                RUST_TEST_THREADS="4",
                DELTA_THR_LOG=str(thr_log),
            )
            proc = subprocess.run(
                [str(SCRIPTS_DIR / "test-feature-delta.sh"), "s_capture_native_testonly"],
                cwd=rust,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            rows = [line.split("\t") for line in thr_log.read_text(encoding="utf-8").splitlines()]
            rest_rows = [r for r in rows if r[1] != "n::heavy_head"]
            self.assertEqual([r[0] for r in rest_rows], ["3", "4"])
            # Heaviest rest test (alphabetically last) runs first in the initial 3-thread chunk
            self.assertEqual(rest_rows[0][1].split()[0], "n::z_heavy_rest")
            ran_lights = [t for r in rest_rows for t in r[1].split()]
            self.assertEqual(sorted(ran_lights), sorted(light_tests))

            # Non-zero exit code from either first 3-thread chunk or merged 4-thread tail propagates
            for fail_target in ("n::z_heavy_rest", light_tests[-2]):
                flog = root / f"fail-{fail_target.split('::')[-1]}.log"
                pfail = subprocess.run(
                    [str(SCRIPTS_DIR / "test-feature-delta.sh"), "s_capture_native_testonly"],
                    cwd=rust,
                    env=dict(env, DELTA_THR_LOG=str(flog), FAIL_TARGET=fail_target),
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    text=True,
                    check=False,
                )
                self.assertEqual(pfail.returncode, 101)

    def test_verify_native_delta_coverage_heavy_dual_bin_and_fail_closed(self):
        heavy_features = sorted(MODULE.FEATURE_CLOSURES["native-heavy"])
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            base_tests = ["a::base_1", "a::base_2"]
            full_tests = base_tests + ["n::heavy_1", "n::light_1", "n::light_2"]
            rust, base_log, _ = _make_fake_repo(root, base_tests=base_tests, native_tests=full_tests)
            unpack_root = root / "unpack"

            def make_bin_and_log(bin_name: str, listed: list[str], features: list[str]) -> pathlib.Path:
                b = rust / "target/debug/deps" / bin_name
                body = "".join(f"{t}: test\\n" for t in listed)
                b.write_text(
                    "#!/usr/bin/env bash\n"
                    "set -euo pipefail\n"
                    "if [[ \"${1:-}\" == \"--list\" ]]; then\n"
                    f"  printf '{body}'\n"
                    "  exit 0\n"
                    "fi\n"
                    "exit 0\n",
                    encoding="utf-8",
                )
                b.chmod(0o755)
                log = root / f"{bin_name}.json"
                log.write_text(
                    json.dumps({
                        "reason": "compiler-artifact",
                        "profile": {"test": True},
                        "executable": str(b),
                        "features": features,
                        "target": {
                            "name": "s_structure_session",
                            "kind": ["bin"],
                            "src_path": str(rust / "src/bin/s_structure_session.rs"),
                        },
                        "manifest_path": str(rust / "Cargo.toml"),
                    })
                    + "\n"
                    + json.dumps({"reason": "build-finished", "success": True})
                    + "\n",
                    encoding="utf-8",
                )
                return log

            full_log = make_bin_and_log("s_structure_session-full-h", full_tests, NATIVE_FULL_FEATURES)
            heavy_ok_log = make_bin_and_log("s_structure_session-heavy-ok", ["a::base_2", "n::heavy_1"], heavy_features)
            heavy_extra_log = make_bin_and_log("s_structure_session-heavy-ext", ["n::heavy_1", "n::phantom"], heavy_features)
            heavy_empty_delta_log = make_bin_and_log("s_structure_session-heavy-empty", ["a::base_2"], heavy_features)

            base_art = root / "art-base-h"
            full_art = root / "art-full-h"
            heavy_art = root / "art-heavy-ok"
            heavy_extra_art = root / "art-heavy-ext"
            heavy_empty_art = root / "art-heavy-empty"
            fake_git = ("c" * 40, "d" * 40)

            with (
                mock.patch.object(MODULE, "git_identity", return_value=fake_git),
                mock.patch.dict(os.environ, {"RUNNER_ENVIRONMENT": "github-hosted"}, clear=False),
            ):
                for prof, log, out in [
                    ("base", base_log, base_art),
                    ("native-full", full_log, full_art),
                    ("native-heavy", heavy_ok_log, heavy_art),
                    ("native-heavy", heavy_extra_log, heavy_extra_art),
                    ("native-heavy", heavy_empty_delta_log, heavy_empty_art),
                ]:
                    self.assertEqual(
                        MODULE.main(["package-bin", "--profile", prof, "--build-log", str(log), "--rust-dir", str(rust), "--out-dir", str(out), "--codec", "gzip"]),
                        0,
                    )

                # Valid dual-bin coverage passes
                self.assertEqual(
                    MODULE.main([
                        "verify-native-delta-coverage",
                        "--base-artifact", str(base_art),
                        "--heavy-artifact", str(heavy_art),
                        "--full-artifact", str(full_art),
                        "--rust-dir", str(rust),
                        "--unpack-root", str(unpack_root),
                    ]),
                    0,
                )

                # unpack-and-verify with --profile native-full --write-env writes verified PREBUILT_NATIVE_FULL_* vars
                env_out = root / "native-full.env"
                unpacked_full = root / "unpacked-full/s_structure_session"
                base_list_out = root / "out.base"
                full_list_out = root / "out.full"
                self.assertEqual(
                    MODULE.main([
                        "unpack-and-verify",
                        "--profile", "native-full",
                        "--bin-artifact", str(full_art),
                        "--base-artifact", str(base_art),
                        "--rust-dir", str(rust),
                        "--out-bin", str(unpacked_full),
                        "--out-base-list", str(base_list_out),
                        "--out-feature-list", str(full_list_out),
                        "--write-env", str(env_out),
                    ]),
                    0,
                )
                env_text = env_out.read_text(encoding="utf-8")
                self.assertIn("PREBUILT_NATIVE_FULL_BIN=", env_text)
                self.assertIn("PREBUILT_NATIVE_FULL_SHA256=", env_text)
                self.assertEqual(base_list_out.read_text(encoding="utf-8").splitlines(), base_tests)
                self.assertEqual(full_list_out.read_text(encoding="utf-8").splitlines(), full_tests)

                # Phantom test in heavy fails closed
                self.assertEqual(
                    MODULE.main([
                        "verify-native-delta-coverage",
                        "--base-artifact", str(base_art),
                        "--heavy-artifact", str(heavy_extra_art),
                        "--full-artifact", str(full_art),
                        "--rust-dir", str(rust),
                        "--unpack-root", str(unpack_root),
                    ]),
                    1,
                )

                # Heavy with empty delta fails closed
                self.assertEqual(
                    MODULE.main([
                        "verify-native-delta-coverage",
                        "--base-artifact", str(base_art),
                        "--heavy-artifact", str(heavy_empty_art),
                        "--full-artifact", str(full_art),
                        "--rust-dir", str(rust),
                        "--unpack-root", str(unpack_root),
                    ]),
                    1,
                )

                # Combining --heavy-artifact with --subset-artifact fails closed
                self.assertEqual(
                    MODULE.main([
                        "verify-native-delta-coverage",
                        "--base-artifact", str(base_art),
                        "--heavy-artifact", str(heavy_art),
                        "--subset-artifact", str(heavy_art),
                        "--full-artifact", str(full_art),
                        "--rust-dir", str(rust),
                        "--unpack-root", str(unpack_root),
                    ]),
                    1,
                )

if __name__ == "__main__":
    unittest.main()
