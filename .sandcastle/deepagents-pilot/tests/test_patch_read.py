from pathlib import Path

import pytest
from conftest import git

from pilot1742.patch_read import (
    FrozenPatch,
    covered_candidate_files,
    reads_candidate_patch,
)


@pytest.fixture
def patch_repo(tmp_path):
    git(tmp_path, "init", "-q", "--template=")
    git(tmp_path, "config", "user.name", "test")
    git(tmp_path, "config", "user.email", "test@example.test")
    (tmp_path / "a").write_text("removed a, specific and long\n")
    (tmp_path / "mode").write_text("only mode differs\n")
    (tmp_path / "photo").write_bytes(b"\x00old")
    (tmp_path / "rename-from").write_text("same content under new name\n")
    git(tmp_path, "add", ".")
    git(tmp_path, "commit", "-qm", "base")
    base = git(tmp_path, "rev-parse", "HEAD")
    (tmp_path / "a").unlink()
    (tmp_path / "photo").write_bytes(b"\x00new")
    (tmp_path / "mode").chmod(0o755)
    (tmp_path / "rename-from").rename(tmp_path / "rename-to")
    git(tmp_path, "add", "-A")
    git(tmp_path, "commit", "-qm", "early changes")
    (tmp_path / "z").write_text("short\n")
    git(tmp_path, "add", "z")
    git(tmp_path, "commit", "-qm", "last change")
    head = git(tmp_path, "rev-parse", "HEAD")
    command = f"git diff --no-ext-diff --no-textconv {base} {head}"
    frozen = git(tmp_path, "diff", "--no-ext-diff", "--no-textconv", "-U0", base, head)
    return tmp_path, FrozenPatch.from_diff(head, base, base, frozen), command


def _diff(root: Path, patch: FrozenPatch, *args: str) -> str:
    return git(root, "diff", "--no-ext-diff", "--no-textconv", patch.merge_base_sha, patch.head_sha, *args)


def test_coverage_is_per_file_and_can_be_combined(patch_repo):
    root, patch, command = patch_repo
    full = _diff(root, patch)
    files = {f.header for f in patch.files}
    a, mode, photo, renamed, z = (f.header for f in patch.files)
    assert files == {"diff --git a/a b/a", "diff --git a/mode b/mode", "diff --git a/photo b/photo",
                     "diff --git a/rename-from b/rename-to", "diff --git a/z b/z"}
    assert covered_candidate_files(command, full, patch) == files
    assert covered_candidate_files(command, full.split(mode, 1)[0], patch) == {a}
    assert covered_candidate_files(command + " | head -n 7", "\n".join(full.splitlines()[:7]), patch) == {a}
    assert covered_candidate_files("git show HEAD", git(root, "show", "HEAD"), patch) == {z}
    assert covered_candidate_files(command + " -Sshort", _diff(root, patch, "-Sshort"), patch) == {z}
    assert covered_candidate_files(command + " | grep removed", "-removed a, specific and long", patch) == set()

    # 改名的两个路径一起给 git，才保留冻结的改名头。
    parts = ("a mode photo", "rename-from rename-to z")
    covered = [covered_candidate_files(command + " -- " + paths, _diff(root, patch, "--", *paths.split()), patch)
               for paths in parts]
    assert covered == [{a, mode, photo}, {renamed, z}]
    assert covered[0] | covered[1] == files
    assert not reads_candidate_patch(command + " -- z", _diff(root, patch, "--", "z"), patch)


def test_no_cross_file_evidence_or_unknown_header_carryover(patch_repo):
    _, patch, command = patch_repo
    first = patch.files[0].header
    wrong = "diff --git a/elsewhere b/elsewhere"
    assert covered_candidate_files(command, f"{first}\n+short\n", patch) == set()
    assert covered_candidate_files(command, f"{first}\n{wrong}\n-removed a, specific and long\n", patch) == set()
    assert covered_candidate_files(command, f"{first}\n-removed a, specific and long\u2028bad\n", patch) == set()


def test_blob_coverage_is_bound_to_changed_head_paths():
    head, base = "a" * 40, "b" * 40
    header = "diff --git a/x b/x"
    proof = "new_frozen_line = True"
    patch = FrozenPatch.from_diff(head, base, base, f"{header}\n+++ b/x\n@@ -0,0 +1 @@\n+{proof}\n")
    assert covered_candidate_files("git show HEAD:x | nl -ba", f"  1\t{proof}\n", patch) == {header}
    assert covered_candidate_files("git show HEAD:unrelated", proof, patch) == set()
    assert covered_candidate_files("git show HEAD:x HEAD:unrelated", proof, patch) == set()
