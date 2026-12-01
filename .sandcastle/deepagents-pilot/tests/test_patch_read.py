import shlex
import subprocess
from pathlib import Path

import pytest
from conftest import git

from pilot1742.patch_read import (
    FrozenPatch,
    covered_whole_patch_files,
    covered_whole_patch_ranges,
    intervals_cover_all,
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
    frozen = _stdout(root, "diff", "--no-ext-diff", "--no-textconv", "-U0", base, head)
    return FrozenPatch.from_diff(head, base, base, frozen), f"git diff --no-ext-diff --no-textconv {base} {head}"


def _stdout(root: Path, *args: str) -> str:
    return subprocess.check_output(["git", "-C", str(root), *args]).decode()


def _diff(root: Path, patch: FrozenPatch, *args: str) -> str:
    return _stdout(root, "diff", "--no-ext-diff", "--no-textconv", patch.merge_base_sha, patch.head_sha, *args)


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


@pytest.fixture
def sliced_patch(tmp_path):
    _init_repo(tmp_path)
    name = "中文 segment.txt"
    path = tmp_path / name
    path.write_text("context\nold with form\x0cfeed\nold with a line\u2028separator\n-- a/text\n")
    git(tmp_path, "add", name)
    git(tmp_path, "commit", "-qm", "base")
    base = git(tmp_path, "rev-parse", "HEAD")
    path.write_text("context\nnew with form\x0cfeed\nnew with a line\u2028separator\n++ b/text\n")
    git(tmp_path, "commit", "-qam", "edit")
    patch, command = _freeze(tmp_path, base, git(tmp_path, "rev-parse", "HEAD"))
    return tmp_path, name, patch, command


def test_control_characters_are_verifier_content_not_command_arguments(sliced_patch):
    root, name, patch, command = sliced_patch
    file, = patch.files
    full = _diff(root, patch)
    assert _diff(root, patch, "-U0") == "\n".join(file.u0_lines) + "\n"
    assert covered_whole_patch_files(command, full, patch) == {file.identity}
    assert not covered_whole_patch_files(command, full.replace("line\u2028separator", "line\u2028forged"), patch)
    assert not covered_whole_patch_files(command + f" -- '{name}\u2028'", full, patch)
    assert not reads_candidate_patch(command, "+new with a line\u2028separator\n", patch)


def _output(lines):
    return "\n".join(lines) + "\n"


@pytest.mark.parametrize(("first", "second", "start", "complete"), [
    ("sed -n '1,5p'", "sed -n '6,20p'", 5, True),
    ("head -n 5", "tail -n +6", 5, True),
    ("sed -n '1,5p'", "sed -n '7,20p'", 6, False),
])
def test_verified_slices_must_cover_every_line(sliced_patch, first, second, start, complete):
    _, name, patch, command = sliced_patch
    file, = patch.files
    command += f" --unified=0 -- {shlex.quote(name)} | "
    lines = file.u0_lines
    prefix = covered_whole_patch_ranges(command + first, _output(lines[:5]), patch)
    suffix = covered_whole_patch_ranges(command + second, _output(lines[start:]), patch)
    assert prefix == {file.identity: [(0, 5)]}
    assert suffix == {file.identity: [(start, len(lines))]}
    assert intervals_cover_all(suffix[file.identity] + prefix[file.identity], len(lines)) is complete
    assert covered_whole_patch_ranges(command + "sed -n '6p'", _output(lines[5:6]), patch) == {file.identity: [(5, 6)]}


@pytest.mark.parametrize("pipe", ["", " | sed -n '1,6p'"])
def test_sliced_patch_resume_rereads_the_truncated_line(sliced_patch, pipe):
    _, name, patch, command = sliced_patch
    file, = patch.files
    command += f" -U0 -- {shlex.quote(name)}"
    lines = file.u0_lines
    first_output = _output(lines[:5]) + lines[5][:8]
    first = covered_whole_patch_ranges(command + pipe, first_output, patch)
    second = covered_whole_patch_ranges(command + " | tail -n +6", _output(lines[5:]), patch)
    assert first == {file.identity: [(0, 5)]}
    assert intervals_cover_all(first[file.identity] + second[file.identity], len(lines))
    assert not covered_whole_patch_ranges(command + pipe, first_output + "\n", patch)
    assert not covered_whole_patch_ranges(command + pipe, first_output + "forged", patch)


def test_sliced_patch_rejects_forgery_and_nonliteral_reads(sliced_patch):
    root, name, patch, command = sliced_patch
    file, = patch.files
    path = shlex.quote(name)
    slices = command + f" -U0 -- {path}"
    for invalid in (command + f" -- {path} | head -n 5", command + " -U0 | head -n 5",
                    command + " -U0 -- '*.txt' | head -n 5", command + " -U0 -- ./missing | head -n 5",
                    command + f" -U0 -- {path} missing | head -n 5", slices + " |& head -n 5",
                    slices + " | head -n 5 | cat", slices + " | head -n 5 >out", slices + " | sed -n '5,1p'",
                    slices + " | tail -n 5", slices + " | grep -n '^diff'"):
        assert not covered_whole_patch_ranges(invalid, _output(file.u0_lines[:5]), patch)

    # quotePath 只归一化真正的头；外形像 +++ 路径头的改动正文也必须逐字一致。
    unquoted = _stdout(root, "-c", "core.quotePath=false", "diff", "-U0", patch.merge_base_sha, patch.head_sha)
    full = slices.replace("git diff", "git -c core.quotePath=false diff") + " | tail -n +1"
    assert covered_whole_patch_ranges(full, unquoted, patch) == {file.identity: [(0, len(file.u0_lines))]}
    for observed in (unquoted.replace("+++ b/text\n", '+++ "b/text"\n'),
                     unquoted.replace("new with a line\u2028separator", "new with a line\u2028forged"),
                     unquoted.replace("index ", "index 0", 1),
                     _output((*file.u0_lines[:5], *reversed(file.u0_lines[5:])))):
        assert not covered_whole_patch_ranges(full, observed, patch)
    assert not covered_whole_patch_ranges(slices + " | head -n 5", unquoted, patch)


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
    unquoted = _stdout(tmp_path, *config, "diff", base, head)
    command = command.replace("git diff", "git -c core.quotePath=false diff")
    assert "diff --git a/中文.py b/中文.py" in unquoted
    assert covered_whole_patch_files(command, unquoted, patch) == files
    path = shlex.quote("my file.py")
    assert covered_whole_patch_files(command + f" -- {path}", _stdout(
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
    if last_header == "Binary files ":
        assert not covered_whole_patch_files(command, stdout.replace("Binary files a/photo", "Binary files a/other"), patch)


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
