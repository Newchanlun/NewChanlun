import pytest

from pilot1742.patch_read import FrozenPatch, reads_whole_candidate_patch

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
    f'''/bin/bash -lc 'cd /review && {DIFF}; git show --no-patch --format=%H HEAD' ''',
])
def test_accepts_whole_range_with_evidence(command):
    assert reads_whole_candidate_patch(command, OUTPUT, PATCH)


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
    DIFF + "; echo result",
])
def test_rejects_partial_or_ambiguous_read_even_with_matching_output(command):
    assert not reads_whole_candidate_patch(command, OUTPUT, PATCH)


def test_requires_evidence_from_diff_but_accepts_a_truncated_log_with_evidence():
    assert reads_whole_candidate_patch(DIFF, OUTPUT + "diff --git a/b.py", PATCH)
    assert not reads_whole_candidate_patch(DIFF, "", PATCH)
    trailing = DIFF + "; git show -s --format=%B HEAD"
    assert not reads_whole_candidate_patch(trailing, "fatal: cannot read diff\n" + OUTPUT, PATCH)
