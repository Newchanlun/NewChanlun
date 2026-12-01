import pytest

from pilot1742.patch_read import (
    FrozenPatch,
    reads_candidate_patch,
    reads_candidate_source,
    requests_whole_candidate_patch,
    shows_deleted_patch_content,
)

BASE = "a" * 40
HEAD = "b" * 40
TIP = "c" * 40
DIFF = f"git diff --no-ext-diff --no-textconv {BASE} {HEAD}"
EVIDENCE = "+a distinctive candidate line\n"
OUTPUT = "diff --git a/a.py b/a.py\n--- a/a.py\n+++ b/a.py\n@@ -0,0 +1 @@\n" + EVIDENCE
PATCH = FrozenPatch.from_diff(HEAD, BASE, TIP, OUTPUT)


@pytest.mark.parametrize("command", [
    DIFF,
    f"git diff {BASE}..{HEAD}",
    f"git diff {TIP}...{HEAD}",
    DIFF.replace("git diff", "git -c core.quotePath=false diff"),
    f"/bin/bash -lc '{DIFF}'",
])
def test_accepts_whole_range_independently_of_output(command):
    assert requests_whole_candidate_patch(command, PATCH)


@pytest.mark.parametrize("command", [
    "git show HEAD",
    "git show HEAD:a.py",
    DIFF + " -- a.py",
    DIFF + " | head -n 5",
    DIFF + " >/tmp/patch",
    DIFF + " 2>/dev/null",
    DIFF + " --name-only",
    DIFF + " --stat -p",
    *(DIFF.replace("git diff", f"git diff {flag}") for flag in ("-S foo", "-G foo", "-L 1,2:a.py")),
    DIFF + " '\u2028+a distinctive candidate line'",
    DIFF.replace("git diff", "git -C /review diff"),
    "GIT_EXTERNAL_DIFF=true " + DIFF,
    "echo heading; " + DIFF,
    "cd /review && " + DIFF,
    f"/bin/bash -lc 'cd /review && {DIFF}'",
    "export FOO=1; " + DIFF,
    DIFF + ";",
    DIFF + ";\n",
    f"/bin/bash -lc '{DIFF}';",
    f"({DIFF})",
    f"/bin/bash -lc '{DIFF}|'",
    DIFF + "; echo result",
    DIFF + "; git show --no-patch --format=%H HEAD",
    DIFF + " && git show --no-patch --format=%H HEAD",
    f"git diff {BASE}",
    f"/bin/bash -lc '{DIFF}' 2>/dev/null",
])
def test_rejects_partial_or_ambiguous_whole_range(command):
    assert not requests_whole_candidate_patch(command, PATCH)


def test_patch_evidence_is_independent_of_the_whole_range_request():
    assert requests_whole_candidate_patch(DIFF, PATCH)
    assert not reads_candidate_patch(DIFF, "", PATCH)
    assert reads_candidate_patch(DIFF + " -- a.py", OUTPUT, PATCH)
    trailing = DIFF + "; git show -s --format=%B HEAD"
    assert not reads_candidate_patch(trailing, "fatal: cannot read diff\n" + OUTPUT, PATCH)
    assert reads_candidate_patch(trailing, OUTPUT + HEAD + "\n", PATCH)


BLOB = frozenset({EVIDENCE[1:].strip()})
SHOW = f"git show {HEAD}:a.py"


@pytest.mark.parametrize(("command", "output"), [
    (SHOW, EVIDENCE[1:]),
    (SHOW + " | nl -ba | sed -n '1,2p'", "   1\t" + EVIDENCE[1:]),
    ("git show HEAD:a.py", EVIDENCE[1:]),
    (DIFF + " -- a.py", OUTPUT),
    (DIFF + " -- ':(literal)a.py'", OUTPUT),
])
def test_accepts_single_frozen_file_and_matching_content(command, output):
    assert reads_candidate_source(command, output, PATCH, "a.py", BLOB)


@pytest.mark.parametrize("command", [
    SHOW.replace("a.py", "other.py"), SHOW.replace("a.py", "/review/a.py"), SHOW.replace("a.py", "./x/../a.py"),
    SHOW + " --", SHOW + f" {HEAD}:other.py", SHOW + " 2>/dev/null", SHOW + " 2>&1",
    SHOW + "; git show HEAD:other.py", SHOW + " && git show HEAD:other.py", SHOW + " |& nl",
    SHOW.replace("git show", "git -C /review show"), SHOW.replace("git show", "git --git-dir=/elsewhere show"),
    "GIT_DIR=/elsewhere " + SHOW, SHOW + " | sed -n '1p' > /tmp/log",
    DIFF, DIFF + " -- a.py b.py", DIFF + " -- ':(glob)a.py'", DIFF + " -- x/../a.py",
    DIFF + " -- a.py; git show HEAD:a.py", DIFF + " 2>&1 -- a.py | nl",
    "cd /review && " + DIFF + " -- a.py",
    SHOW + ";", f"({SHOW})",
])
def test_rejects_other_files_or_ambiguous_sources_even_with_the_right_line(command):
    assert not reads_candidate_source(command, OUTPUT, PATCH, "a.py", BLOB)


@pytest.mark.parametrize(("command", "path"), [
    ("git show HEAD:./a.py", "a.py"),
    ("git show HEAD:dir/../a.py", "a.py"),
    ("git show HEAD:dir/./a.py", "dir/./a.py"),
    ("git show HEAD:dir//a.py", "dir//a.py"),
    (DIFF + " -- ./a.py", "a.py"),
])
def test_source_requires_canonical_root_relative_paths(command, path):
    assert not reads_candidate_source(command, EVIDENCE[1:], PATCH, path, BLOB)


def test_show_must_run_without_a_preliminary_command():
    assert not reads_candidate_source("cd /review && " + SHOW, EVIDENCE[1:], PATCH, "a.py", BLOB)


def test_text_sources_require_a_visible_line():
    assert not reads_candidate_source(SHOW, "", PATCH, "a.py", BLOB)
    assert not reads_candidate_source(SHOW, "其他文件\n", PATCH, "a.py", BLOB)
    assert not reads_candidate_source(SHOW, "错误\u2028" + EVIDENCE[1:], PATCH, "a.py", BLOB)
    assert not reads_candidate_source(DIFF + " -- a.py", "diff --git a/a.py b/a.py\n", PATCH, "a.py", BLOB)


def test_unchanged_and_deleted_files_use_the_correct_blob_revision():
    old_line = "def old_caller_only():"
    patch = FrozenPatch.from_diff(HEAD, BASE, TIP, "diff --git a/del.py b/del.py\n--- a/del.py\n+++ /dev/null\n"
                                  "@@ -1 +0,0 @@\n-" + old_line + "\n")
    blob = frozenset({old_line})
    assert patch.files[0].old_path == "del.py" and patch.files[0].path is None
    assert reads_candidate_source(f"git show {BASE}:del.py", old_line, patch, "del.py", blob, deleted=True)
    assert not reads_candidate_source(f"git show {HEAD}:del.py", old_line, patch, "del.py", blob, deleted=True)
    assert reads_candidate_source(DIFF + " -- del.py", "-" + old_line, patch, "del.py", blob, deleted=True)
    assert not reads_candidate_source(DIFF + " -- caller.py", old_line, patch, "caller.py", blob)
    assert reads_candidate_source(f"git show {HEAD}:caller.py", old_line, patch, "caller.py", blob)
    assert reads_candidate_source(f"git show '{HEAD}:pkg/a:b.py'", old_line, patch, "pkg/a:b.py", blob)


@pytest.mark.parametrize(("path", "lines", "metadata"), [
    ("empty.txt", frozenset(), "new file mode 100644"),
    ("bin.dat", None, "Binary files a/bin.dat and b/bin.dat differ"),
])
def test_empty_or_binary_source_needs_a_standalone_git_show(path, lines, metadata):
    show = f"git show {HEAD}:{path}"
    output = f"diff --git a/{path} b/{path}\n{metadata}\n"
    patch = FrozenPatch.from_diff(HEAD, BASE, TIP, output)
    assert reads_candidate_source(show, "", patch, path, lines)
    assert not reads_candidate_source(show + " | nl", "", patch, path, lines)
    assert not reads_candidate_source(DIFF + f" -- {path}", output, patch, path, lines)


def test_emptied_existing_file_needs_a_standalone_git_show():
    path = "emptied.txt"
    output = ("diff --git a/emptied.txt b/emptied.txt\n--- a/emptied.txt\n+++ b/emptied.txt\n"
              "@@ -1 +0,0 @@\n-previous nonempty content\n")
    patch = FrozenPatch.from_diff(HEAD, BASE, TIP, output)
    assert not reads_candidate_source(DIFF + " -- emptied.txt", output, patch, path, frozenset())
    assert not reads_candidate_source("git show HEAD:emptied.txt | nl", "", patch, path, frozenset())
    assert reads_candidate_source("git show HEAD:emptied.txt", "", patch, path, frozenset())


def test_deleted_blob_uses_its_own_short_lines_without_changing_finder_evidence():
    deletion = "diff --git a/flag.txt b/flag.txt\n--- a/flag.txt\n+++ /dev/null\n@@ -1 +0,0 @@\n-true\n"
    patch = FrozenPatch.from_diff(HEAD, BASE, TIP, OUTPUT + deletion)
    assert shows_deleted_patch_content("true\n", patch, "flag.txt")
    assert not shows_deleted_patch_content("false\n", patch, "flag.txt")
    assert not shows_deleted_patch_content("true\n", patch, "a.py")
    assert not reads_candidate_patch(DIFF, deletion, patch)


def test_pure_rename_decodes_both_paths_but_metadata_is_not_text_source():
    output = ('diff --git "a/\\303\\244.py" "b/\\303\\266 x.py"\nsimilarity index 100%\n'
              'rename from "\\303\\244.py"\nrename to "\\303\\266 x.py"\n')
    patch = FrozenPatch.from_diff(HEAD, BASE, TIP, output)
    assert (patch.files[0].old_path, patch.files[0].renamed_to) == ("ä.py", "ö x.py")
    assert not reads_candidate_source(DIFF + " -- 'ö x.py'", output, patch, "ö x.py", BLOB)
    assert reads_candidate_source(f"git show '{HEAD}:ö x.py'", EVIDENCE[1:], patch, "ö x.py", BLOB)
    # 发现者仍按原合同，只把有 `+++` 文本头的路径纳入 show 补丁证据。
    combined = FrozenPatch.from_diff(HEAD, BASE, TIP, output + OUTPUT)
    assert not reads_candidate_patch(f"git show '{HEAD}:ö x.py' {HEAD}:a.py", EVIDENCE[1:], combined)
