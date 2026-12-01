import shlex
from pathlib import Path

import pytest
from conftest import git

from pilot1742.patch_read import (
    FrozenPatch,
    covered_whole_patch_files,
    reads_candidate_patch,
)


def _init_repo(root):
    git(root, "init", "-q", "--template=")
    git(root, "config", "user.name", "test")
    git(root, "config", "user.email", "test@example.test")
    git(root, "config", "core.quotePath", "true")


@pytest.fixture
def patch_repo(tmp_path):
    _init_repo(tmp_path)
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
    patch, command = _freeze(tmp_path, base, head)
    return tmp_path, patch, command


def _freeze(root, base, head):
    frozen = git(root, "diff", "--no-ext-diff", "--no-textconv", "-U0", base, head)
    return FrozenPatch.from_diff(head, base, base, frozen), f"git diff --no-ext-diff --no-textconv {base} {head}"


def _diff(root: Path, patch: FrozenPatch, *args: str) -> str:
    return git(root, "diff", "--no-ext-diff", "--no-textconv", patch.merge_base_sha, patch.head_sha, *args)


def test_coverage_is_per_file_and_can_be_combined(patch_repo):
    root, patch, command = patch_repo
    full = _diff(root, patch)
    a, mode, photo, renamed, z = ("a", "a"), ("mode", "mode"), ("photo", "photo"), ("rename-from", "rename-to"), ("z", "z")
    files = {a, mode, photo, renamed, z}
    assert {f.identity for f in patch.files} == files
    assert covered_whole_patch_files(command, full, patch) == files
    assert covered_whole_patch_files(command, full.split("diff --git a/mode", 1)[0], patch) == {a}
    # 即使提供与冻结补丁一致的 stdout，也不接收有损或宽松的命令。
    for restricted in (command + " | head -n 5", command + " | tail -n 5", command + " | grep removed",
                       command.replace(" diff ", " diff -S short "), command + " --stat", command + " 2>/dev/null", f"bash -lc {shlex.quote(command)} >/tmp/patch",
                       command.replace("git ", "git -C /review "),
                       f"git diff {patch.merge_base_sha}", f"git diff {patch.head_sha} {patch.merge_base_sha}"):
        assert covered_whole_patch_files(restricted, full, patch) == set()

    # 原来发现者允许的读法继续可用；冻结范围的元数据后接法也不变。
    assert reads_candidate_patch(command + " | head -n 7", "\n".join(full.splitlines()[:7]), patch)
    metadata = "\n" + git(root, "show", "-s", "--format=%H", "HEAD")
    assert covered_whole_patch_files(command + "; git show -s --format=%H HEAD", full + metadata, patch) == files

    # 改名的两个路径一起给 git，才保留冻结的改名头。
    parts = ("a mode photo", "rename-from rename-to z")
    covered = [covered_whole_patch_files(command + " -- " + paths, _diff(root, patch, "--", *paths.split()), patch)
               for paths in parts]
    assert covered == [{a, mode, photo}, {renamed, z}]
    assert covered[0] | covered[1] == files
    assert not reads_candidate_patch(command + " -- z", _diff(root, patch, "--", "z"), patch)


def test_no_cross_file_evidence_or_unknown_header_carryover(patch_repo):
    _, patch, command = patch_repo
    first = patch.files[0].header
    wrong = "diff --git a/elsewhere b/elsewhere"
    assert covered_whole_patch_files(command, f"{first}\n+short\n", patch) == set()
    assert covered_whole_patch_files(command, f"{first}\n{wrong}\n-removed a, specific and long\n", patch) == set()
    assert covered_whole_patch_files(command, f"{first}\n-removed a, specific and long\u2028bad\n", patch) == set()



def test_whole_coverage_rejects_a_file_mid_hunk_or_after_first_complete_hunk(tmp_path):
    _init_repo(tmp_path)
    path = tmp_path / "a.py"
    contents = [f"original line {i}\n" for i in range(30)]
    path.write_text("".join(contents))
    git(tmp_path, "add", ".")
    git(tmp_path, "commit", "-qm", "base")
    base = git(tmp_path, "rev-parse", "HEAD")
    for row, replacement in [(2, "changed early line\n"), (27, "\n")]:
        contents[row:row + 1] = [replacement] if row == 2 else [replacement, contents[row]]
        path.write_text("".join(contents))
        git(tmp_path, "commit", "-qam", f"edit row {row}")
    head = git(tmp_path, "rev-parse", "HEAD")
    patch, command = _freeze(tmp_path, base, head)
    full = _diff(tmp_path, patch)
    first = "\n@@ ".join(full.split("\n@@ ", 2)[:2])
    assert reads_candidate_patch(command, first, patch)
    assert covered_whole_patch_files(command, first, patch) == set()  # 第二块只增加一行空行
    assert covered_whole_patch_files(command, full[:full.index("+changed early")], patch) == set()
    assert covered_whole_patch_files(command, full, patch) == {("a.py", "a.py")}
    assert covered_whole_patch_files("git show HEAD", git(tmp_path, "show", "HEAD"), patch) == set()
    assert covered_whole_patch_files("git diff HEAD~1 HEAD", git(tmp_path, "diff", "HEAD~1", "HEAD"), patch) == set()


def test_shared_import_in_multiple_blobs_is_not_file_coverage(tmp_path):
    _init_repo(tmp_path)
    git(tmp_path, "commit", "--allow-empty", "-qm", "base")
    base = git(tmp_path, "rev-parse", "HEAD")
    for name in ("a.py", "b.py"):
        (tmp_path / name).write_text("from __future__ import annotations\n")
    git(tmp_path, "add", ".")
    git(tmp_path, "commit", "-qm", "add two files")
    head = git(tmp_path, "rev-parse", "HEAD")
    patch, _ = _freeze(tmp_path, base, head)
    a, b = f"{head}:a.py", f"{head}:b.py"
    assert reads_candidate_patch(f"git show {a} {b}", git(tmp_path, "show", a), patch)
    assert covered_whole_patch_files(f"git show {a} {b}", git(tmp_path, "show", a), patch) == set()


def test_quoted_and_unquoted_identity_with_spaces_and_ambiguous_renames(tmp_path):
    _init_repo(tmp_path)
    names = ("中文.py", "my file.py", 'quote" and \\ backslash.py', "same b/space.py")
    renames = [("old b/from file", "new b/to file"), ('quoted" old', "unquoted new")]
    for name in (*names, *(old for old, _ in renames)):
        path = tmp_path / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(f"unique original {name}\n")
    git(tmp_path, "add", ".")
    git(tmp_path, "commit", "-qm", "base")
    base = git(tmp_path, "rev-parse", "HEAD")
    for name in names:
        (tmp_path / name).write_text(f"replacement for {name}\n")
    for old, new in renames:
        new_path = tmp_path / new
        new_path.parent.mkdir(parents=True, exist_ok=True)
        (tmp_path / old).rename(new_path)
    git(tmp_path, "add", "-A")
    git(tmp_path, "commit", "-qm", "edit and rename")
    head = git(tmp_path, "rev-parse", "HEAD")
    patch, command = _freeze(tmp_path, base, head)
    assert any(r'"a/\344\270\255\346\226\207.py"' in f.header for f in patch.files)
    files = {(name, name) for name in names} | set(renames)
    assert {f.identity for f in patch.files} == files
    assert covered_whole_patch_files(command, _diff(tmp_path, patch), patch) == files
    config = ("-c", "core.quotePath=false")
    unquoted = git(tmp_path, *config, "diff", base, head)
    command = command.replace("git diff", "git -c core.quotePath=false diff")
    assert "diff --git a/中文.py b/中文.py" in unquoted
    assert covered_whole_patch_files(command, unquoted, patch) == files
    path = shlex.quote("my file.py")
    assert covered_whole_patch_files(command + f" -- {path}", git(
        tmp_path, *config, "diff", base, head, "--", "my file.py"), patch) == {("my file.py", "my file.py")}


@pytest.mark.parametrize(("paths", "last_header"), [
    (("mode",), "new mode "), (("photo",), "Binary files "), (("rename-from", "rename-to"), "rename to "),
])
def test_metadata_only_file_needs_its_complete_extended_header(patch_repo, paths, last_header):
    root, patch, command = patch_repo
    command += " -- " + " ".join(paths)
    stdout = _diff(root, patch, "--", *paths)
    assert covered_whole_patch_files(command, stdout.split(last_header, 1)[0], patch) == set()
    assert covered_whole_patch_files(command, stdout, patch) == {(paths[0], paths[-1])}


def test_file_type_change_needs_both_delete_and_add_blocks(tmp_path):
    _init_repo(tmp_path)
    path = tmp_path / "target"
    path.write_text("original regular file\n")
    git(tmp_path, "add", ".")
    git(tmp_path, "commit", "-qm", "base")
    base = git(tmp_path, "rev-parse", "HEAD")
    path.unlink()
    path.symlink_to("another-file")
    git(tmp_path, "add", ".")
    git(tmp_path, "commit", "-qm", "replace with symlink")
    head = git(tmp_path, "rev-parse", "HEAD")
    patch, command = _freeze(tmp_path, base, head)
    full = _diff(tmp_path, patch)
    marker = "diff --git a/target b/target"
    split_at = full.index(marker, len(marker))
    assert covered_whole_patch_files(command, full[:split_at], patch) == set()
    assert covered_whole_patch_files(command, full[split_at:], patch) == set()
    assert covered_whole_patch_files(command, full, patch) == {("target", "target")}
