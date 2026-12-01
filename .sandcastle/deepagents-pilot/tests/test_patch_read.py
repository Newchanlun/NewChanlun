"""核实器的完整范围读取与发现者的局部读取是不同合同。"""
import pytest

from pilot1742.patch_read import (
    FrozenPatch,
    reads_candidate_patch,
    reads_whole_candidate_patch,
)

MB, BASE, HEAD = "a" * 40, "b" * 40, "c" * 40
DIFF = "diff --git a/a.py b/a.py\n--- a/a.py\n+++ b/a.py\n@@ -1 +1 @@\n-old_config = 0\n+new_config = 1\n"
PATCH = FrozenPatch.from_diff(HEAD, MB, BASE, DIFF)


@pytest.mark.parametrize("command", [
    f"git diff --no-ext-diff --no-textconv {MB} {HEAD}",
    f"git diff {MB}..{HEAD}",
    f"git diff {BASE}...{HEAD}",
    f"cd /review && git -c core.quotepath=false diff {MB} {HEAD}; git show -s --format=%H {HEAD}",
])
def test_reads_whole_patch_requires_frozen_output(command):
    assert reads_whole_candidate_patch(command, DIFF, PATCH)
    assert not reads_whole_candidate_patch(command, HEAD, PATCH)


@pytest.mark.parametrize("command", [
    f"git show {HEAD}",
    f"git show {HEAD}:a.py",
    f"git diff {MB} {HEAD} -- a.py",
    f"git diff {MB} {HEAD} | head -n 5",
    f"git diff -S foo {MB} {HEAD}",
    f"git diff --relative {MB} {HEAD}",
    f"git diff {MB} {HEAD} 2>/dev/null",
    f"git --git-dir=/elsewhere diff {MB} {HEAD}",
    f"git diff {MB}",
])
def test_partial_or_filtered_patch_is_not_verifier_evidence(command):
    assert not reads_whole_candidate_patch(command, DIFF, PATCH)


def test_discovery_still_accepts_reading_a_changed_blob():
    assert reads_candidate_patch(f"git show {HEAD}:a.py", "new_config = 1\n", PATCH)
