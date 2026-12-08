#!/usr/bin/env python3
"""clone-cargo-target-deps.py 单元测试（#1875）。"""

from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


SCRIPT = Path(__file__).resolve().parent / "clone-cargo-target-deps.py"


class CloneCargoTargetDepsTest(unittest.TestCase):
    def run_cli(self, *args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True,
            text=True,
            check=False,
        )

    def test_v2_hardlinks_out_deep_copies_fingerprint_and_skips_own_crate(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src = root / "target"
            dst = root / "par-target"

            # Layout v2 third-party crates: rusqlite + hyphenated nautilus-backtest
            unit = src / "debug" / "build" / "rusqlite" / "abc123"
            (unit / "out").mkdir(parents=True)
            (unit / "fingerprint").mkdir(parents=True)
            out_rlib = unit / "out" / "librusqlite.rlib"
            out_rlib.write_bytes(b"rlib-payload")
            fp_file = unit / "fingerprint" / "lib-rusqlite.json"
            fp_file.write_text('{"hash":1}')
            ts_file = unit / "invoked.timestamp"
            ts_file.write_text("ts")

            nb_unit = src / "debug" / "build" / "nautilus-backtest" / "xyz789"
            (nb_unit / "out").mkdir(parents=True)
            (nb_unit / "fingerprint").mkdir(parents=True)
            (nb_unit / "out" / "libnautilus_backtest.rlib").write_bytes(b"nb")
            (nb_unit / "fingerprint" / "lib-nb.json").write_text('{"hash":2}')

            # Own crate under Layout v2 must be skipped completely
            own_unit = src / "debug" / "build" / "newchan_rust" / "def456"
            (own_unit / "out").mkdir(parents=True)
            (own_unit / "fingerprint").mkdir(parents=True)
            (own_unit / "out" / "libnewchan_rust.rlib").write_bytes(b"own")
            (own_unit / "fingerprint" / "lib-newchan_rust.json").write_text("{}")

            res = self.run_cli(
                "--src", str(src),
                "--dst", str(dst),
                "--profile", "debug",
                "--require-crate", "rusqlite",
                "--require-crate", "nautilus_backtest",
            )
            self.assertEqual(res.returncode, 0, res.stderr)
            self.assertIn("layout=v2", res.stdout)

            # Own crate excluded
            self.assertFalse((dst / "debug" / "build" / "newchan_rust").exists())

            # out/ hardlinked (same inode)
            dst_rlib = dst / "debug" / "build" / "rusqlite" / "abc123" / "out" / "librusqlite.rlib"
            self.assertTrue(dst_rlib.is_file())
            self.assertEqual(os.stat(out_rlib).st_ino, os.stat(dst_rlib).st_ino)

            # fingerprint/ and invoked.timestamp copied independently (distinct inodes)
            dst_fp = dst / "debug" / "build" / "rusqlite" / "abc123" / "fingerprint" / "lib-rusqlite.json"
            dst_ts = dst / "debug" / "build" / "rusqlite" / "abc123" / "invoked.timestamp"
            self.assertEqual(dst_fp.read_text(), '{"hash":1}')
            self.assertNotEqual(os.stat(fp_file).st_ino, os.stat(dst_fp).st_ino)
            self.assertNotEqual(os.stat(ts_file).st_ino, os.stat(dst_ts).st_ino)

    def test_v1_fallback_and_missing_crate_returns_2(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src = root / "target"
            dst = root / "par-target"

            (src / "debug" / "deps").mkdir(parents=True)
            (src / "debug" / ".fingerprint" / "rusqlite-111").mkdir(parents=True)
            (src / "debug" / ".fingerprint" / "newchan_rust-222").mkdir(parents=True)
            dep = src / "debug" / "deps" / "librusqlite-111.rlib"
            dep.write_bytes(b"v1-rlib")
            (src / "debug" / "deps" / "libnewchan_rust-222.rlib").write_bytes(b"own")
            fp = src / "debug" / ".fingerprint" / "rusqlite-111" / "lib-rusqlite"
            fp.write_text("fp")
            (src / "debug" / ".fingerprint" / "newchan_rust-222" / "lib-own").write_text("own")

            # Pre-existing stale dst must be cleaned up on exit 2
            dst.mkdir(parents=True)
            (dst / "stale.tmp").write_text("stale")
            miss = self.run_cli(
                "--src", str(src),
                "--dst", str(dst),
                "--require-crate", "rusqlite",
                "--require-crate", "nautilus_backtest",
            )
            self.assertEqual(miss.returncode, 2)
            self.assertFalse(dst.exists())

            # Present required crate -> v1 success
            ok = self.run_cli(
                "--src", str(src),
                "--dst", str(dst),
                "--require-crate", "rusqlite",
            )
            self.assertEqual(ok.returncode, 0, ok.stderr)
            self.assertIn("layout=v1", ok.stdout)
            dst_dep = dst / "debug" / "deps" / "librusqlite-111.rlib"
            dst_fp = dst / "debug" / ".fingerprint" / "rusqlite-111" / "lib-rusqlite"
            self.assertEqual(os.stat(dep).st_ino, os.stat(dst_dep).st_ino)
            self.assertNotEqual(os.stat(fp).st_ino, os.stat(dst_fp).st_ino)
            self.assertFalse((dst / "debug" / "deps" / "libnewchan_rust-222.rlib").exists())
            self.assertFalse((dst / "debug" / ".fingerprint" / "newchan_rust-222").exists())


if __name__ == "__main__":
    unittest.main()
