import importlib.util
import json
import pathlib
import subprocess
import sys
import tempfile
import tomllib
import unittest

SCRIPTS_DIR = pathlib.Path(__file__).resolve().parent
SCRIPT = SCRIPTS_DIR / "default-nonlib-targets.py"
SPEC = importlib.util.spec_from_file_location("default_nonlib_targets", SCRIPT)
MODULE = importlib.util.module_from_spec(SPEC)
assert SPEC.loader is not None
SPEC.loader.exec_module(MODULE)


def _sample_metadata(
    extra_targets: list[dict] | None = None,
    features: dict[str, list[str]] | None = None,
) -> dict:
    targets = [
        {"name": "build-script-build", "kind": ["custom-build"], "test": False},
        {"name": "newchan_rust", "kind": ["cdylib", "rlib"], "test": True},
        {"name": "default_bin_a", "kind": ["bin"], "test": True},
        {"name": "gated_bin", "kind": ["bin"], "required-features": ["s_session"], "test": True},
        {"name": "zeta_test", "kind": ["test"], "test": True},
        {"name": "alpha_test", "kind": ["test"], "test": True},
        {"name": "gated_test", "kind": ["test"], "required-features": ["backtest_bin"], "test": True},
        {"name": "disabled_test", "kind": ["test"], "test": False},
    ]
    if extra_targets:
        targets.extend(extra_targets)
    pkg_features = {"default": []} if features is None else features
    return {"packages": [{"name": "newchan_rust", "features": pkg_features, "targets": targets}]}


class DefaultNonlibTargetsTest(unittest.TestCase):
    def test_resolves_bins_and_sorted_default_tests(self) -> None:
        args = MODULE.resolve_nonlib_target_args(_sample_metadata())
        self.assertEqual(args, ["--bins", "--test", "alpha_test", "--test", "zeta_test"])

    def test_cli_outputs_one_arg_per_line(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            meta_path = pathlib.Path(tmp) / "meta.json"
            meta_path.write_text(json.dumps(_sample_metadata()), encoding="utf-8")
            proc = subprocess.run(
                [sys.executable, str(SCRIPT), "--metadata-json", str(meta_path)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual(proc.stdout.splitlines(), ["--bins", "--test", "alpha_test", "--test", "zeta_test"])

    def test_rejects_default_example_or_bench_target(self) -> None:
        for kind in ("example", "bench"):
            with self.subTest(kind=kind):
                meta = _sample_metadata([{"name": f"my_{kind}", "kind": [kind], "test": True}])
                with self.assertRaises(ValueError) as ctx:
                    MODULE.resolve_nonlib_target_args(meta)
                self.assertIn("unexpected default-feature target kinds", str(ctx.exception))

    def test_allows_feature_gated_example_or_bench(self) -> None:
        meta = _sample_metadata(
            [{"name": "gated_example", "kind": ["example"], "required-features": ["backtest_bin"], "test": True}]
        )
        self.assertEqual(
            MODULE.resolve_nonlib_target_args(meta),
            ["--bins", "--test", "alpha_test", "--test", "zeta_test"],
        )

    def test_includes_targets_requiring_default_feature_and_rejects_default_gated_example(self) -> None:
        meta = _sample_metadata(
            extra_targets=[
                {"name": "default_only", "kind": ["test"], "required-features": ["default"], "test": True},
                {"name": "default_and_gated", "kind": ["test"], "required-features": ["default", "s_session"], "test": True},
            ]
        )
        self.assertEqual(
            MODULE.resolve_nonlib_target_args(meta),
            ["--bins", "--test", "alpha_test", "--test", "default_only", "--test", "zeta_test"],
        )

        bad_example = _sample_metadata(
            extra_targets=[
                {"name": "default_example", "kind": ["example"], "required-features": ["default"], "test": True},
            ]
        )
        with self.assertRaises(ValueError) as ctx:
            MODULE.resolve_nonlib_target_args(bad_example)
        self.assertIn("unexpected default-feature target kinds", str(ctx.exception))

        # When `[features]` does not define `default`, Cargo does not enable a `default` feature.
        no_default_key = _sample_metadata(
            extra_targets=[
                {"name": "default_only", "kind": ["test"], "required-features": ["default"], "test": True},
            ],
            features={},
        )
        self.assertEqual(
            MODULE.resolve_nonlib_target_args(no_default_key),
            ["--bins", "--test", "alpha_test", "--test", "zeta_test"],
        )

    def test_rejects_non_empty_default_features(self) -> None:
        meta = _sample_metadata(
            extra_targets=[
                {"name": "enabled_example", "kind": ["example"], "required-features": ["enabled"], "test": True}
            ],
            features={"default": ["enabled"], "enabled": []},
        )
        with self.assertRaises(ValueError) as ctx:
            MODULE.resolve_nonlib_target_args(meta)
        self.assertIn("non-empty default features", str(ctx.exception))

    def test_rejects_malformed_required_features_including_null(self) -> None:
        for bad_value in (None, "s_session", [123], [""]):
            with self.subTest(bad_value=bad_value):
                meta = _sample_metadata(
                    extra_targets=[
                        {"name": "null_req", "kind": ["test"], "required-features": bad_value, "test": True}
                    ]
                )
                with self.assertRaises(ValueError) as ctx:
                    MODULE.resolve_nonlib_target_args(meta)
                self.assertIn("malformed required-features", str(ctx.exception))

    def test_rejects_malformed_fields_even_on_feature_gated_targets(self) -> None:
        bad_targets = [
            {"name": None, "kind": ["test"], "required-features": ["s_session"], "test": True},
            {"name": "gated_bad_kind", "kind": None, "required-features": ["s_session"], "test": True},
            {"name": "gated_empty_kind", "kind": [], "required-features": ["s_session"], "test": True},
            {"name": "gated_bad_test", "kind": ["test"], "required-features": ["s_session"], "test": None},
            {"name": "gated_missing_test", "kind": ["bin"], "required-features": ["s_session"]},
            {"name": "default_missing_test", "kind": ["test"]},
        ]
        for bad_target in bad_targets:
            with self.subTest(bad_target=bad_target):
                meta = _sample_metadata(extra_targets=[bad_target])
                with self.assertRaises(ValueError) as ctx:
                    MODULE.resolve_nonlib_target_args(meta)
                self.assertIn("malformed", str(ctx.exception))

    def test_rejects_missing_features_table(self) -> None:
        meta = _sample_metadata()
        del meta["packages"][0]["features"]
        with self.assertRaises(ValueError) as ctx:
            MODULE.resolve_nonlib_target_args(meta)
        self.assertIn("missing features table", str(ctx.exception))

    def test_rejects_missing_lib_bins_or_tests(self) -> None:
        no_tests = {
            "packages": [
                {
                    "name": "newchan_rust",
                    "features": {"default": []},
                    "targets": [
                        {"name": "newchan_rust", "kind": ["rlib"], "test": True},
                        {"name": "only_bin", "kind": ["bin"], "test": True},
                    ],
                }
            ]
        }
        with self.assertRaises(ValueError):
            MODULE.resolve_nonlib_target_args(no_tests)

        no_bins = {
            "packages": [
                {
                    "name": "newchan_rust",
                    "features": {"default": []},
                    "targets": [
                        {"name": "newchan_rust", "kind": ["rlib"], "test": True},
                        {"name": "only_test", "kind": ["test"], "test": True},
                    ],
                }
            ]
        }
        with self.assertRaises(ValueError):
            MODULE.resolve_nonlib_target_args(no_bins)

        multi_pkg = {
            "packages": [
                _sample_metadata()["packages"][0],
                {"name": "other_crate", "features": {"default": []}, "targets": []},
            ]
        }
        with self.assertRaises(ValueError) as ctx:
            MODULE.resolve_nonlib_target_args(multi_pkg)
        self.assertIn("expected single workspace package", str(ctx.exception))

    def test_repo_has_no_unhandled_examples_or_benches(self) -> None:
        rust_dir = SCRIPTS_DIR.parent.parent / "rust"
        cargo = tomllib.loads((rust_dir / "Cargo.toml").read_text(encoding="utf-8"))
        self.assertEqual(cargo.get("features", {}).get("default", []), [])
        self.assertFalse((rust_dir / "examples").exists())
        self.assertFalse((rust_dir / "benches").exists())
        self.assertFalse(cargo.get("example"))
        self.assertFalse(cargo.get("bench"))


if __name__ == "__main__":
    unittest.main()
