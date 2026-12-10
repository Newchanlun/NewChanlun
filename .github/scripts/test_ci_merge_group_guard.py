import contextlib
import importlib.util
import io
import json
import os
import pathlib
import re
import subprocess
import tempfile
import unittest
import zipfile
from unittest.mock import patch

SCRIPT = pathlib.Path(__file__).with_name("ci-merge-group-guard.py")
SHIPPING = pathlib.Path(__file__).resolve().parents[2] / ".agents/playbooks/shipping.md"
SPEC = importlib.util.spec_from_file_location("merge_group_guard", SCRIPT)
GUARD = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(GUARD)

BASE_FILES = {
    "README.md": "readme\n",
    "a.txt": "".join(f"line {i}\n" for i in range(1, 21)),
    "b.txt": "b\n",
    "rust/r.rs": "fn main() {}\n",
    "formal_lab/X.lean": "x\n",
    "formal_lab/Y.lean": "y\n",
    "formal_math/M.lean": "m\n",
    "formal_math/lean-toolchain": "leanprover/lean4:v4\n",
    "scripts/fm_env.sh": "export A=1\n",
}
GIT_ENV = {
    "GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@example.invalid",
    "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@example.invalid",
    "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1",
}
QUEUE = {"type": "merge_queue", "parameters": {"grouping_strategy": "ALLGREEN", "merge_method": "SQUASH",
                                                "max_entries_to_merge": 1}}
TRUSTED_STEP = "Validate pinned PR and fetch head object only"
TRUSTED_LOG = """\ufeff2026-12-10T08:00:01.0000000Z ##[group]Run set -euo pipefail
2026-12-10T08:00:01.0000001Z set -euo pipefail
2026-12-10T08:00:01.0000002Z shell: /usr/bin/bash -e {{0}}
2026-12-10T08:00:01.0000003Z env:
2026-12-10T08:00:01.0000004Z   GH_TOKEN: ***
2026-12-10T08:00:01.0000005Z   PR_NUMBER: {number}
2026-12-10T08:00:01.0000006Z   WANT_SHA: {head}
2026-12-10T08:00:01.0000007Z   REPO_FULL: o/r
2026-12-10T08:00:01.0000008Z ##[endgroup]
"""


def run(cwd, *args):
    return subprocess.run(["git", *args], cwd=cwd, check=True, capture_output=True,
                          env={**os.environ, **GIT_ENV}).stdout.decode().strip()


def write(root, files):
    for path, text in files.items():
        target = root / path
        target.parent.mkdir(parents=True, exist_ok=True)
        if isinstance(text, bytes):
            target.write_bytes(text)
        else:
            target.write_text(text)


def step_zip(job, number, text, step=TRUSTED_STEP):
    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, "w") as archive:
        archive.writestr(f"{job}/1_Set up job.txt", "setup\n")
        archive.writestr(f"{job}/{number}_{step}.txt", text)
    return buffer.getvalue()


def commit(root, files, message, executable=()):
    write(root, files)
    run(root, "add", "-A")
    for path in executable:
        (root / path).chmod(0o755)
        run(root, "add", path)
    run(root, "commit", "-qm", message)
    return run(root, "rev-parse", "HEAD")


def patch_id(root, base, head):
    """审查者的算法：默认 git 配置下 `git diff --full-index <base> <head> | git patch-id --stable`。"""
    env = {**os.environ, **GIT_ENV}
    diff = subprocess.run(["git", "diff", "--full-index", base, head], cwd=root, check=True, capture_output=True,
                          env=env).stdout
    out = subprocess.run(["git", "patch-id", "--stable"], cwd=root, input=diff, check=True, capture_output=True, env=env)
    return out.stdout.split()[0].decode()


def edit_line(text, number, new):
    lines = text.splitlines(keepends=True)
    lines[number - 1] = new + "\n"
    return "".join(lines)


def verdict(head, base, patch, word="PASS"):
    return f"verdict: {word} head_sha={head} base_sha={base} base_branch=main patch_id={patch}"


def comment(body, association="MEMBER", login="reviewer"):
    return {"body": body, "author_association": association, "user": {"login": login}}


class Queue:
    """一个 file:// 远端，加一个按 CI 方式浅检出（--depth=2 --filter=blob:none）合并组提交的工作区。"""

    def __init__(self, root, main_files, pr_files, later_pr_files=None, extra_in_group=None,
                 pr_steps=(), main_executable=()):
        root.mkdir(parents=True, exist_ok=True)
        self.src, self.origin, self.work = root / "src", root / "origin.git", root / "work"
        run(root, "init", "-q", "-b", "main", str(self.src))
        base = self.base = commit(self.src, BASE_FILES, "base")
        run(self.src, "switch", "-qc", "pr")
        self.steps = [commit(self.src, files(self) if callable(files) else files, "pr step") for files in pr_steps]
        self.reviewed = commit(self.src, pr_files(self) if callable(pr_files) else pr_files, "pr")
        run(self.src, "switch", "-q", "main")
        if main_files or main_executable:
            self.parent = commit(self.src, main_files, "main moved", main_executable)
        else:
            self.parent = base
        self.branch = f"gh-readonly-queue/main/pr-7-{self.parent}"
        run(self.src, "switch", "-qc", self.branch)
        run(self.src, "merge", "--squash", "-q", "pr")
        write(self.src, extra_in_group or {})
        run(self.src, "add", "-A")
        run(self.src, "commit", "-qm", "queue entry")
        self.head = run(self.src, "rev-parse", "HEAD")
        self.merge_base = base
        self.pr_head = self.reviewed
        self.patch = patch_id(self.src, base, self.reviewed)
        if later_pr_files:
            run(self.src, "switch", "-q", "pr")
            self.pr_head = commit(self.src, later_pr_files, "pushed after enqueue")
        run(self.src, "update-ref", "refs/pull/7/head", self.pr_head)
        run(root, "init", "-q", "--bare", str(self.origin))
        run(self.origin, "config", "uploadpack.allowFilter", "true")
        self.repo_id = 1
        run(self.src, "push", "-q", str(self.origin), "refs/heads/*:refs/heads/*", "refs/pull/*:refs/pull/*")
        run(root, "clone", "-q", "--no-checkout", "--depth=2", "--filter=blob:none",
            "--branch", self.branch, f"file://{self.origin}", str(self.work))
        self.event = {"merge_group": {"base_ref": "refs/heads/main", "base_sha": self.parent,
                                      "head_ref": f"refs/heads/{self.branch}", "head_sha": self.head}}
        self.pull = {"state": "open", "merged": False, "base": {"ref": "main", "repo": {"id": 1}},
                     "head": {"sha": self.pr_head, "ref": "pr", "repo": {"id": 1}}}
        self.permissions = {"reviewer": "write"}
        self.comments = [comment(f"独审：PASS\n\n{verdict(self.reviewed, base, self.patch)}\n")]
        self.rules = [QUEUE]
        self.checks = {}
        self.hidden_checks = 0
        self.dispatches = []

    def api(self, path):
        if path == "pulls/7":
            return self.pull
        if path == "rules/branches/main":
            return self.rules
        if match := re.fullmatch(r"collaborators/([\w-]+)/permission", path):
            if match.group(1) not in self.permissions:
                raise GUARD.NotFound(path)
            return {"permission": self.permissions[match.group(1)]}
        if path.startswith("compare/"):
            a, b = path.removeprefix("compare/").split("...")
            ancestor = subprocess.run(["git", "merge-base", "--is-ancestor", a, b], cwd=self.src).returncode == 0
            status = "identical" if a == b else "ahead" if ancestor else "diverged"
            return {"merge_base_commit": {"sha": run(self.src, "merge-base", a, b)}, "status": status}
        if path.startswith("actions/workflows/formal-math.yml/runs?"):
            return {"workflow_runs": [{"id": i, "path": ".github/workflows/formal-math.yml",
                                       "head_repository": {"id": 1}} for i, _ in enumerate(self.dispatches, 1)]}
        if re.fullmatch(r"actions/runs/\d+/jobs\?filter=latest&per_page=100", path):
            index = int(path.split("/")[2])
            name, conclusion, step, _ = self.dispatches[index - 1]
            steps = [{"number": 1, "name": "Set up job", "conclusion": "success"},
                     {"number": 3, "name": TRUSTED_STEP, "conclusion": step}]
            return {"jobs": [{"id": index, "name": name, "conclusion": conclusion, "run_attempt": 2, "steps": steps}]}
        if path.startswith("issues/7/comments?per_page=100&page="):
            return self.comments if path.endswith("page=1") else []
        if path.startswith(f"commits/{self.pr_head}/check-runs?"):
            name = re.search(r"check_name=([\w-]+)", path).group(1)
            runs = [run_ for run_, _ in self.checks.get(name, [])]
            return {"total_count": len(runs) + self.hidden_checks, "check_runs": runs}
        if path.startswith("actions/runs?check_suite_id="):
            suite = int(re.search(r"check_suite_id=(\d+)", path).group(1))
            for runs in self.checks.values():
                for check, workflow in runs:
                    if check["check_suite"]["id"] == suite:
                        return {"workflow_runs": [workflow]}
        raise AssertionError(f"unexpected API path {path}")

    def add_check(self, name, event, path, conclusion="success", started="2026-12-10T01:00:00Z", branch="pr", number=7):
        suite = 100 + sum(len(v) for v in self.checks.values())
        check = {"app": {"id": 15368}, "check_suite": {"id": suite}, "status": "completed",
                 "conclusion": conclusion, "started_at": started}
        workflow = {"event": event, "path": path, "head_branch": branch, "pull_requests": [{"number": number}]}
        self.checks.setdefault(name, []).append((check, workflow))

    def add_formal_math_pr(self, **kwargs):
        self.add_check("formal-math-pr", "pull_request_target", ".github/workflows/formal-math.yml", **kwargs)

    def add_formal_lab(self, **kwargs):
        self.add_check("formal-lab", "pull_request", ".github/workflows/formal-lab.yml", **kwargs)

    def add_dispatch(self, number=7, head=None, conclusion="success", name="formal-math-trusted-release",
                     step="success", log=None, archive=None):
        text = log or TRUSTED_LOG.format(number=number, head=head or self.pr_head)
        self.dispatches.append((name, conclusion, step, archive or step_zip(name, 3, text)))

    def logs(self, run_id, attempt):
        assert attempt == 2, attempt
        return self.dispatches[run_id - 1][3]

    def decide(self):
        with contextlib.chdir(self.work), patch.dict(os.environ, GIT_ENV):
            return GUARD.decide(self.api, self.logs, "o/r", self.event)


class MergeGroupGuardTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = pathlib.Path(self.tmp.name)
        patcher = patch.object(GUARD, "RETRY_DELAYS", (0, 0))
        patcher.start()
        self.addCleanup(patcher.stop)

    def tearDown(self):
        self.tmp.cleanup()

    def queue(self, main_files, pr_files, **kwargs):
        return Queue(self.root, main_files, pr_files, **kwargs)

    def assert_red(self, queue, needle):
        with self.assertRaises(GUARD.Red) as caught:
            queue.decide()
        self.assertIn(needle, str(caught.exception))

    def test_disjoint_change_lands_as_reviewed(self):
        lines = self.queue({"b.txt": "b2\n"}, {"a.txt": "changed\n"}).decide()
        self.assertTrue(lines[1].startswith("规则 0 通过：PASS"), lines)
        self.assertIn("规则 1 通过：1 条路径的改动与已审改动逐字节相同", lines)
        self.assertEqual(len(lines), 3, lines)

    def test_same_file_touched_on_main_is_red_even_without_conflict(self):
        q = self.queue({"a.txt": edit_line(BASE_FILES["a.txt"], 20, "main")},
                       {"a.txt": edit_line(BASE_FILES["a.txt"], 1, "pr")})
        self.assert_red(q, "raw diff 不同")

    def test_change_outside_the_pull_request_is_red(self):
        q = self.queue({"b.txt": "b2\n"}, {"a.txt": "changed\n"}, extra_in_group={"b.txt": "b\n"})
        self.assert_red(q, "raw diff 不同")

    def test_push_after_enqueue_has_no_verdict(self):
        q = self.queue({"b.txt": "b2\n"}, {"a.txt": "changed\n"}, later_pr_files={"c.txt": "late\n"})
        self.assert_red(q, "没有绑定 head")
        q.comments.append(comment(verdict(q.pr_head, q.merge_base, patch_id(q.src, q.merge_base, q.pr_head))))
        self.assert_red(q, "raw diff 不同")

    def test_verdict_must_be_last_pass_on_the_merge_base(self):
        q = self.queue({"b.txt": "b2\n"}, {"a.txt": "changed\n"})
        q.comments.append(comment("复核\n" + verdict(q.reviewed, q.merge_base, q.patch, "BLOCK")))
        self.assert_red(q, "最后一条结论是 BLOCK")
        q.comments.append(comment("`" + verdict(q.reviewed, q.merge_base, q.patch, "PASS+NOTES") + "`"))
        self.assertTrue(q.decide()[1].startswith("规则 0 通过：PASS+NOTES"))
        q.comments.append(comment(verdict(q.reviewed, q.parent, q.patch)))
        self.assert_red(q, "不是 PR head 与 main 的 merge-base")
        q.comments.append(comment(verdict(q.reviewed, q.merge_base, "e" * 40)))
        self.assert_red(q, "patch_id")
        q.comments = [comment(None), comment("独审：PASS head_sha=" + q.reviewed)]
        self.assert_red(q, "没有绑定 head")

    def test_verdict_counts_only_from_accounts_with_write_access(self):
        q = self.queue({"b.txt": "b2\n"}, {"a.txt": "changed\n"})
        q.permissions.update({"member": "read", "outsider": "read", "triager": "read"})
        q.comments = [comment(verdict(q.reviewed, q.merge_base, q.patch), association, login)
                      for association, login in (("NONE", "outsider"), ("MEMBER", "member"),
                                                 ("COLLABORATOR", "triager"), ("MEMBER", "ghost"))]
        self.assert_red(q, "有写权限者的评论里没有绑定")
        q.comments.append(comment(verdict(q.reviewed, q.merge_base, q.patch), "CONTRIBUTOR"))
        self.assertTrue(q.decide()[1].startswith("规则 0 通过：PASS"))
        q.permissions["admin"] = "admin"
        q.comments.append(comment(verdict(q.reviewed, q.merge_base, q.patch, "BLOCK"), "MEMBER", "member"))
        self.assertTrue(q.decide()[1].startswith("规则 0 通过：PASS"))
        q.comments.append(comment(verdict(q.reviewed, q.merge_base, q.patch, "BLOCK"), "NONE", "admin"))
        self.assert_red(q, "最后一条结论是 BLOCK")

    def test_patch_id_uses_default_quoting_for_non_ascii_paths(self):
        q = self.queue({"b.txt": "b2\n"}, {"文档/中文.txt": "内容\n"})
        self.assertTrue(q.decide()[1].startswith(f"规则 0 通过：PASS，patch_id {q.patch}"))

    def test_patch_id_uses_full_object_names_for_binary_files(self):
        q = self.queue({"b.txt": "b2\n"}, {"img/logo.bin": bytes(range(256)) * 4})
        run(q.work, "config", "core.abbrev", "12")
        self.assertTrue(q.decide()[1].startswith(f"规则 0 通过：PASS，patch_id {q.patch}"))

    def test_api_head_must_match_fetched_pull_ref(self):
        q = self.queue({"b.txt": "b2\n"}, {"a.txt": "changed\n"})
        q.pull["head"]["sha"] = q.parent
        self.assert_red(q, "不一致")

    def test_formal_math_pull_request_needs_trusted_gate_from_its_workflow(self):
        q = self.queue({"rust/r.rs": "fn main() { }\n"}, {"formal_math/M.lean": "m2\n"})
        self.assert_red(q, "没有绑定 PR #7 与源分支 pr 的 formal-math-pr 检查")
        q.add_check("formal-math-pr", "pull_request", ".github/workflows/fake.yml")
        self.assert_red(q, "不全来自 .github/workflows/formal-math.yml 的 pull_request_target 运行")
        q.checks.clear()
        q.add_formal_math_pr(conclusion="success", started="2026-12-10T01:00:00Z")
        q.add_formal_math_pr(conclusion="failure", started="2026-12-10T02:00:00Z")
        self.assert_red(q, "绑定本 PR 的最新 formal-math-pr 检查不是 success")
        q.checks.clear()
        q.add_formal_math_pr(branch="infra/other")
        q.add_formal_math_pr(number=8, started="2026-12-10T03:00:00Z")
        self.assert_red(q, "没有绑定 PR #7 与源分支 pr 的 formal-math-pr 检查")
        q.add_formal_math_pr(started="2026-12-10T02:00:00Z")
        self.assertIn("规则 2（主线形式化）通过：输入与 PR head 相同，formal-math-pr 在 PR head 上为 success", q.decide())

    def test_check_listing_must_be_complete(self):
        q = self.queue({"rust/r.rs": "fn main() { }\n"}, {"formal_math/M.lean": "m2\n"})
        q.add_formal_math_pr()
        q.hidden_checks = 1
        self.assert_red(q, "只读到 1 项")

    def test_newline_in_file_names_cannot_dodge_formal_or_strict_rules(self):
        q = self.queue({"rust/r.rs": "fn main() { }\n"}, {"formal_lab/X\nY.lean": "x\n"})
        self.assert_red(q, "没有绑定 PR #7 与源分支 pr 的 formal-lab 检查")
        q = Queue(self.root / "2", {"rust/r.rs": "fn main() { }\n"}, {"formal_math/A\nB.lean": "a\n"})
        self.assert_red(q, "formal-math-pr 检查")
        q = Queue(self.root / "3", {"b.txt": "b2\n"}, {".github/workflows/x\ny.yml": "on: push\n"})
        self.assert_red(q, "严格路径")

    def test_formal_math_pull_request_ignores_research_lab_changes_on_main(self):
        q = self.queue({"formal_lab/Y.lean": "y2\n"}, {"formal_math/M.lean": "m2\n"})
        q.add_formal_math_pr()
        self.assertTrue(any(line.startswith("规则 2（主线形式化）通过") for line in q.decide()))

    def test_formal_math_input_changed_on_main_is_red(self):
        q = self.queue({"scripts/fm_env.sh": "export A=2\n"}, {"formal_math/M.lean": "m2\n"})
        q.add_formal_math_pr()
        self.assert_red(q, "scripts/fm_env.sh 在合并组提交上与 PR head 不同")
        q = Queue(self.root / "2", {}, {"formal_math/M.lean": "m2\n"}, main_executable=("scripts/fm_env.sh",))
        q.add_formal_math_pr()
        self.assert_red(q, "scripts/fm_env.sh 在合并组提交上与 PR head 不同（模式或对象）")

    def test_trusted_surface_change_needs_the_protected_release_job(self):
        q = self.queue({"rust/r.rs": "fn main() { }\n"}, {"formal_math/lean-toolchain": "leanprover/lean4:v5\n"})
        q.add_formal_math_pr(conclusion="failure")
        self.assert_red(q, "没有绑定 PR #7")
        q.add_dispatch(number=8)
        q.add_dispatch(head=q.merge_base)
        q.add_dispatch(conclusion="failure")
        q.add_dispatch(name="formal-math-paranoid")
        q.add_dispatch(step="skipped")
        twice = TRUSTED_LOG.format(number=7, head=q.pr_head)
        q.add_dispatch(log=twice + twice.replace("  PR_NUMBER: 7\n", "  PR_NUMBER: 9\n"))
        other_step = step_zip("formal-math-trusted-release", 4, twice, step="Static preflight (with --trusted-change-approved)")
        q.add_dispatch(archive=other_step)
        q.add_dispatch(archive=step_zip("formal-math-trusted-release", 3, twice.replace("  PR_NUMBER: 7\n", "")))
        self.assert_red(q, "没有绑定 PR #7")
        q.add_dispatch()
        self.assertIn("规则 2（主线形式化）通过：输入与 PR head 相同；改动触及受信面，放行作业见运行 9", q.decide())

    def test_research_lab_needs_both_trees_and_formal_lab(self):
        q = self.queue({"formal_lab/Y.lean": "y2\n"}, {"formal_lab/X.lean": "x2\n"})
        q.add_formal_lab()
        self.assert_red(q, "formal_lab 在合并组提交上与 PR head 不同")
        q = Queue(self.root / "2", {"formal_math/M.lean": "m2\n"}, {"formal_lab/X.lean": "x2\n"})
        q.add_formal_lab()
        self.assert_red(q, "formal_math 在合并组提交上与 PR head 不同")
        q = Queue(self.root / "3", {"rust/r.rs": "fn main() { }\n"}, {"formal_lab/X.lean": "x2\n"})
        self.assert_red(q, "没有绑定 PR #7 与源分支 pr 的 formal-lab 检查")
        q.add_formal_lab()
        self.assertIn("规则 2（研究库）通过：输入与 PR head 相同，formal-lab 在 PR head 上为 success，台账基线可达", q.decide())

    def test_research_lab_ledger_bases_must_be_reachable_after_squash(self):
        def ledger(base):
            return {"formal_lab/ledger.jsonl": json.dumps({"name": "N", "base_commit": base}) + "\n"}

        q = self.queue({"rust/r.rs": "fn main() { }\n"}, lambda q: {"formal_lab/X.lean": "x2\n", **ledger(q.base)})
        q.add_formal_lab()
        self.assertTrue(any(line.startswith("规则 2（研究库）通过") for line in q.decide()))
        q = Queue(self.root / "2", {"rust/r.rs": "fn main() { }\n"}, lambda q: {"formal_lab/X.lean": "x2\n", **ledger(q.steps[0])},
                  pr_steps=({"formal_math/M.lean": "m2\n"},))
        q.add_formal_lab()
        q.add_formal_math_pr()
        self.assert_red(q, "不是合并组提交的祖先（diverged）")

    def test_non_formal_pull_request_ignores_formal_changes_on_main(self):
        lines = self.queue({"formal_lab/Y.lean": "y2\n"}, {"rust/r.rs": "fn main() { }\n"}).decide()
        self.assertFalse(any(line.startswith("规则 2") for line in lines), lines)

    def test_strict_paths_must_land_as_the_reviewed_tree(self):
        q = self.queue({"b.txt": "b2\n"}, {".github/workflows/x.yml": "on: push\n"})
        self.assert_red(q, "严格路径（如 .github/workflows/x.yml）")
        q = Queue(self.root / "2", {"b.txt": "b2\n"}, {"rust/src/trading/order.rs": "// live\n"})
        self.assert_red(q, "严格路径（如 rust/src/trading/order.rs）")
        q = Queue(self.root / "3", {}, {".github/workflows/x.yml": "on: push\n", "config/Secrets.YAML": "x\n"})
        self.assertIn("规则 3 通过：命中 2 条严格路径，合并组的树等于 PR head 的树", q.decide())

    def test_queue_must_be_squash_allgreen_one_at_a_time(self):
        q = self.queue({"b.txt": "b2\n"}, {"a.txt": "changed\n"})
        for change in ({"grouping_strategy": "HEADGREEN"}, {"merge_method": "MERGE"}, {"max_entries_to_merge": 3}):
            q.rules = [{"type": "merge_queue", "parameters": {**QUEUE["parameters"], **change}}]
            self.assert_red(q, "每次合入 1 条")
        q.rules = []
        self.assert_red(q, "恰为 1 条")

    def test_fork_and_closed_pull_requests_are_red(self):
        q = self.queue({"b.txt": "b2\n"}, {"a.txt": "changed\n"})
        q.pull["head"]["repo"] = {"id": 2}
        self.assert_red(q, "来自 fork")
        q.pull["head"]["repo"] = {"id": 1}
        q.pull["state"] = "closed"
        self.assert_red(q, "打开且未合入")
        q.pull["state"] = "open"
        q.pull["base"]["ref"] = "dev"
        self.assert_red(q, "目标分支不是 main")

    def test_event_must_describe_this_queue_entry(self):
        q = self.queue({"b.txt": "b2\n"}, {"a.txt": "changed\n"})
        group = q.event["merge_group"]
        for key, value, needle in (
            ("base_ref", "refs/heads/dev", "不是 main"),
            ("head_ref", "refs/heads/gh-readonly-queue/main/pr-x", "分支名不合形"),
            ("head_sha", q.parent, "不是合并组提交"),
            ("base_sha", q.merge_base, "父提交与 merge_group.base_sha"),
        ):
            saved = group[key]
            group[key] = value
            self.assert_red(q, needle)
            group[key] = saved

    def test_transient_api_errors_are_retried_then_red(self):
        q = self.queue({"b.txt": "b2\n"}, {"a.txt": "changed\n"})
        failures = iter([GUARD.Transient("HTTP 502"), GUARD.Transient("timeout")])

        def flaky(path):
            if path == "pulls/7":
                error = next(failures, None)
                if error:
                    raise error
            return q.api(path)

        with contextlib.chdir(q.work), patch.dict(os.environ, GIT_ENV):
            self.assertEqual(len(GUARD.decide(lambda p: GUARD.retried(flaky, p), q.logs, "o/r", q.event)), 3)
            with self.assertRaises(GUARD.Transient):
                GUARD.retried(lambda: (_ for _ in ()).throw(GUARD.Transient("down")))

    def test_step_env_reads_only_the_runner_header(self):
        head = "a" * 40
        header = TRUSTED_LOG.format(number=7, head=head)
        body = "2026-12-10T08:00:02.0000000Z   WANT_SHA: " + "b" * 40 + "\n2026-12-10T08:00:02.0000001Z env:\n"
        self.assertEqual(GUARD.step_envs(header + body), [{"GH_TOKEN": "***", "PR_NUMBER": "7", "WANT_SHA": head,
                                                           "REPO_FULL": "o/r"}])
        doubled = header.replace("  PR_NUMBER: 7\n", "  PR_NUMBER: 7\n2026-12-10T08:00:01.0000005Z   PR_NUMBER: 8\n")
        self.assertEqual(GUARD.step_envs(doubled), [None])
        second = header.replace("##[endgroup]", "shell: x\n2026-12-10T08:00:01.0000009Z env:\n"
                                "2026-12-10T08:00:01.0000010Z   OTHER: 1\n2026-12-10T08:00:01.0000011Z ##[endgroup]")
        self.assertEqual(GUARD.step_envs(second), [None])

    def test_ledger_read_failure_is_red_not_empty(self):
        q = self.queue({}, {"formal_lab/ledger.jsonl": json.dumps({"base_commit": "a" * 40}) + "\n"})
        real = GUARD.git

        def broken(*args, check=True, **kwargs):
            if args and args[0] == "show":
                if check:
                    raise GUARD.Red("git show 失败")
                return subprocess.CompletedProcess(args, 128, b"", b"")
            return real(*args, check=check, **kwargs)

        with contextlib.chdir(q.work), patch.dict(os.environ, GIT_ENV), patch.object(GUARD, "git", broken):
            self.assertEqual(GUARD.ledger_bases("HEAD^1"), set())
            with self.assertRaises(GUARD.Red):
                GUARD.ledger_bases("HEAD")

    def test_run_logs_follow_the_signed_link_without_the_token(self):
        calls = []

        def fake(host, path, headers):
            calls.append((host, path, headers))
            if host == "api.github.com":
                return 302, "https://results.example.net/logs/9.zip?sig=abc", b""
            return 200, None, b"PK"

        with patch.object(GUARD, "request", fake):
            _, logs = GUARD.github("o/r", "secret-token")
            self.assertEqual(logs(9, 2), b"PK")
        self.assertEqual(calls[0][:2], ("api.github.com", "/repos/o/r/actions/runs/9/attempts/2/logs"))
        self.assertEqual(calls[1][:2], ("results.example.net", "/logs/9.zip?sig=abc"))
        self.assertNotIn("Authorization", calls[1][2])
        with patch.object(GUARD, "request", lambda host, path, headers: (302, "/relative/x", b"")):
            with self.assertRaises(GUARD.Red):
                GUARD.github("o/r", "t")[1](9, 1)

    def test_human_confirmation_paths_match_shipping(self):
        body = SHIPPING.read_text(encoding="utf-8")
        for title, expected in (("**实盘下单与资金**", GUARD.LIVE_TRADING_PATTERNS),
                                ("**密钥与凭证**（忽略大小写）", GUARD.SECRET_PATTERNS)):
            block = re.search(rf"^[ \t]*-[ \t]+{re.escape(title)}[：:]\s*\n((?:[ \t]+-[ \t]+`[^`]+`\s*\n)+)", body, re.M)
            self.assertIsNotNone(block, title)
            self.assertEqual(tuple(re.findall(r"`([^`]+)`", block[1])), expected)

    def test_path_classes(self):
        for pattern, hits, misses in (
            (GUARD.MAIN_RE, ("formal_math/Chan.lean", "Formal_Math/x", "scripts/fm_env.sh", ".GitHub/Workflows/Formal-Math.yml",
                             "formal_math/a\nb"),
             ("formal_mathx/a", "formal_lab/x", "scripts/fm_env.sh.bak")),
            (GUARD.LAB_RE, ("formal_lab/x", "Formal_Lab/y", ".github/workflows/formal-lab.yml", "formal_lab/a\nb"),
             ("formal_math/x", "docs/formal_lab/x")),
            (GUARD.TRUSTED_RE, ("formal_math/lake-manifest.json", "formal_math/verification/ci/x.sh", ".github/workflows/formal-math.yml",
                                "formal_math/verification/a\nb"),
             ("formal_math/M.lean", "formal_math/verificationx")),
            (GUARD.GATE_RE, (".github/workflows/ci.yml", ".github/scripts/ci-merge-group-guard.py", ".GITHUB/actions/a/action.yml",
                             ".github/workflows/x\ny.yml"),
             (".github/devskim-reviewed-1488.json", ".github/CODEOWNERS")),
        ):
            for path in hits:
                self.assertTrue(pattern.fullmatch(path), (pattern.pattern, path))
            for path in misses:
                self.assertFalse(pattern.fullmatch(path), (pattern.pattern, path))

    def test_main_reads_the_event_and_fails_closed(self):
        out = io.StringIO()
        with patch.dict(os.environ, {}, clear=True), contextlib.redirect_stdout(out):
            self.assertEqual(GUARD.main(), 1)
        self.assertTrue(out.getvalue().endswith("guard=fail\n"))
        event = self.root / "event.json"
        event.write_text(json.dumps({"merge_group": {}}))
        out = io.StringIO()
        env = {"GH_TOKEN": "t", "GITHUB_REPOSITORY": "o/r", "GITHUB_EVENT_PATH": str(event)}
        with patch.dict(os.environ, env, clear=True), contextlib.redirect_stdout(out):
            self.assertEqual(GUARD.main(), 1)
        self.assertIn("KeyError", out.getvalue())


if __name__ == "__main__":
    unittest.main()
