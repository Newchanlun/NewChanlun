import importlib.util
import io
import json
import pathlib
import subprocess
import sys
import unittest
from contextlib import redirect_stderr, redirect_stdout
from unittest.mock import patch

SCRIPT = pathlib.Path(__file__).with_name("ci-push-dedup.py")
SPEC = importlib.util.spec_from_file_location("push_dedup", SCRIPT)
DEDUP = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(DEDUP)

PUSHED, BASE, HEAD, TREE = (char * 40 for char in "abcd")
SKIP = r"^(\.sandcastle/.+|package\.json)$"
COMMIT = f"git/commits/{PUSHED}"
PULLS = f"commits/{PUSHED}/pulls?per_page=10"
HEAD_COMMIT = f"git/commits/{HEAD}"
COMPARE = f"compare/{BASE}...{PUSHED}"
RUNS = f"actions/workflows/ci.yml/runs?event=pull_request&status=success&head_sha={HEAD}&per_page=20"
JOBS = "actions/runs/7/jobs?filter=latest&per_page=100"
QUEUE_RUNS = f"actions/workflows/ci.yml/runs?event=merge_group&status=success&head_sha={PUSHED}&per_page=20"
QUEUE_JOBS = "actions/runs/9/jobs?filter=latest&per_page=100"


def pr(**changes):
    return {
        "merge_commit_sha": PUSHED,
        "base": {"ref": "main", "repo": {"id": 1}},
        "head": {"sha": HEAD, "repo": {"id": 1}},
        **changes,
    }


class PushDedupTest(unittest.TestCase):
    def setUp(self):
        self.responses = {
            COMMIT: {"parents": [{"sha": BASE}], "tree": {"sha": TREE}},
            PULLS: [pr()],
            HEAD_COMMIT: {"tree": {"sha": TREE}},
            COMPARE: {"files": [{"filename": "rust/src/lib.rs"}]},
            RUNS: {"workflow_runs": [{"id": 7, "head_repository": {"id": 1}, "repository": {"id": 1}}]},
            JOBS: {"total_count": 1, "jobs": [{"name": "rust-green abc", "conclusion": "success"}]},
            QUEUE_RUNS: {"workflow_runs": []},
        }

    def queue_run(self, **changes):
        self.responses[QUEUE_RUNS]["workflow_runs"].append({
            "id": 9, "head_branch": f"gh-readonly-queue/main/pr-5-{BASE}",
            "head_repository": {"id": 1}, "repository": {"id": 1}, **changes,
        })
        self.responses[QUEUE_JOBS] = {"total_count": 1, "jobs": [{"name": "rust-green nokey", "conclusion": "success"}]}

    def decide(self):
        return DEDUP.decide(self.responses.__getitem__, PUSHED, SKIP)

    def test_squash_same_tree_with_green_pr(self):
        self.responses[PULLS] += [pr(merge_commit_sha=HEAD)]
        self.assertEqual(self.decide(), (False, "PR run 7 ran Rust on the same tree"))

    def test_squash_only_skip_set_paths_does_not_query_runs(self):
        self.responses[COMPARE]["files"] = [
            {"filename": "package.json"},
            {"filename": ".sandcastle/new.ts", "previous_filename": ".sandcastle/old.ts"},
        ]
        del self.responses[RUNS]
        self.assertEqual(self.decide(), (False, "only skip-set files changed"))

    def test_squash_lockfile_change_or_rename_runs_even_if_skip_pattern_includes_it(self):
        for file in (
            {"filename": "rust/Cargo.lock"},
            {"filename": ".sandcastle/old-lock", "previous_filename": "rust/Cargo.lock"},
        ):
            with self.subTest(file=file):
                self.responses[COMPARE]["files"] = [file]
                self.assertEqual(
                    DEDUP.decide(self.responses.__getitem__, PUSHED, ".*"),
                    (True, "Cargo.lock changed"),
                )

    def test_squash_rust_job_setup_change_or_rename_runs_to_warm_main_cache(self):
        for file in (
            {"filename": ".github/actions/rust-job-setup/action.yml"},
            {
                "filename": ".sandcastle/old-setup.yml",
                "previous_filename": ".github/actions/rust-job-setup/action.yml",
            },
        ):
            with self.subTest(file=file):
                self.responses[COMPARE]["files"] = [file]
                self.assertEqual(
                    DEDUP.decide(self.responses.__getitem__, PUSHED, ".*"),
                    (True, "rust-job-setup changed"),
                )

    def test_squash_ci_workflow_change_or_rename_runs_to_warm_main_cache(self):
        for file in (
            {"filename": ".github/workflows/ci.yml"},
            {
                "filename": ".sandcastle/old-ci.yml",
                "previous_filename": ".github/workflows/ci.yml",
            },
        ):
            with self.subTest(file=file):
                self.responses[COMPARE]["files"] = [file]
                self.assertEqual(
                    DEDUP.decide(self.responses.__getitem__, PUSHED, ".*"),
                    (True, "ci.yml changed"),
                )

    def test_rename_from_rust_to_skip_set_still_needs_green_job(self):
        self.responses[COMPARE]["files"] = [
            {"filename": ".sandcastle/example.rs", "previous_filename": "rust/src/example.rs"},
        ]
        del self.responses[RUNS]
        self.assertTrue(self.decide()[0])

    def test_squash_requires_one_matching_same_repo_main_pr(self):
        for pulls in (
            [],
            [pr(), pr()],
            [pr(merge_commit_sha=HEAD)],
            [pr(head={"sha": HEAD, "repo": {"id": 2}})],
            [pr(base={"ref": "release", "repo": {"id": 1}})],
            [pr(), *[pr(merge_commit_sha=HEAD)] * 9],
        ):
            with self.subTest(pulls=pulls):
                self.responses[PULLS] = pulls
                self.assertTrue(self.decide()[0])

    def test_squash_tree_mismatch_runs_even_with_skip_set_only_changes(self):
        self.responses[HEAD_COMMIT]["tree"]["sha"] = HEAD
        self.responses[COMPARE]["files"] = [{"filename": ".sandcastle/x.ts"}]
        self.assertTrue(self.decide()[0])

    def test_missing_tree_sha_runs(self):
        self.responses[COMMIT]["tree"]["sha"] = ""
        self.responses[HEAD_COMMIT]["tree"]["sha"] = ""
        self.assertTrue(self.decide()[0])

    def test_api_failure_and_timeout_run(self):
        for error in (OSError("API unavailable"), TimeoutError("slow response")):
            with self.subTest(error=error):
                def api(path):
                    if path == PULLS:
                        raise error
                    return self.responses[path]

                self.assertTrue(DEDUP.decide(api, PUSHED, SKIP)[0])

    def test_empty_truncated_or_malformed_compare_runs(self):
        for files in ([], [{"filename": ".sandcastle/x.ts"}] * 300, [{"status": "renamed", "filename": ".sandcastle/new.ts"}], [{}]):
            with self.subTest(length=len(files)):
                self.responses[COMPARE]["files"] = files
                self.assertTrue(self.decide()[0])

    def test_only_real_green_job_counts(self):
        for jobs in (
            [{"name": "ci-ok", "conclusion": "success"}],
            [{"name": "rust-green", "conclusion": "success"}],
            [{"name": "rust-green abc", "conclusion": "skipped"}],
            [{"name": "rust-green abc"}],
        ):
            with self.subTest(jobs=jobs):
                self.responses[JOBS] = {"total_count": len(jobs), "jobs": jobs}
                self.assertTrue(self.decide()[0])

    def test_truncated_or_missing_jobs_count_runs(self):
        self.responses[JOBS]["total_count"] = 101
        self.assertTrue(self.decide()[0])
        self.responses[JOBS]["total_count"] = 0
        self.assertTrue(self.decide()[0])
        del self.responses[JOBS]["total_count"]
        self.assertTrue(self.decide()[0])

    def test_fork_run_does_not_count(self):
        self.responses[RUNS]["workflow_runs"][0]["head_repository"]["id"] = 2
        self.assertTrue(self.decide()[0])

    def test_merge_commit_uses_second_parent_without_pr_lookup(self):
        self.responses[COMMIT]["parents"].append({"sha": HEAD})
        del self.responses[PULLS]
        self.assertFalse(self.decide()[0])
        self.responses[HEAD_COMMIT]["tree"]["sha"] = HEAD
        self.assertTrue(self.decide()[0])

    def test_unsupported_parent_counts_run(self):
        for parents in ([], [{"sha": BASE}] * 3):
            with self.subTest(count=len(parents)):
                self.responses[COMMIT]["parents"] = parents
                self.assertTrue(self.decide()[0])

    def test_queue_merge_reuses_merge_group_run_on_the_same_commit(self):
        self.queue_run()
        self.responses[HEAD_COMMIT]["tree"]["sha"] = HEAD
        del self.responses[PULLS]
        self.assertEqual(self.decide(), (False, "merge group run 9 ran Rust on the same commit"))

    def test_queue_merge_keeps_cache_warming_exceptions(self):
        self.queue_run()
        self.responses[COMPARE]["files"] = [{"filename": "rust/Cargo.lock"}]
        self.assertEqual(self.decide(), (True, "Cargo.lock changed"))

    def test_queue_run_needs_same_repo_queue_branch_and_green_rust(self):
        for changes, jobs in (
            ({"head_repository": {"id": 2}}, None),
            ({"head_branch": "feature"}, None),
            ({}, [{"name": "rust-green nokey", "conclusion": "skipped"}]),
        ):
            with self.subTest(changes=changes, jobs=jobs):
                self.responses[QUEUE_RUNS]["workflow_runs"] = []
                self.queue_run(**changes)
                if jobs:
                    self.responses[QUEUE_JOBS] = {"total_count": len(jobs), "jobs": jobs}
                self.responses[HEAD_COMMIT]["tree"]["sha"] = HEAD
                self.assertEqual(self.decide(), (True, "pushed tree differs from PR head"))

    def test_cli_with_token_reads_authorized_rest_routes_and_closes_connection(self):
        class Connection:
            def request(connection, method, path, headers):
                self.assertEqual(method, "GET")
                self.assertEqual(headers["Authorization"], "Bearer fixture")
                self.assertTrue(path.startswith("/repos/owner/repo/"))
                data = self.responses[path.removeprefix("/repos/owner/repo/")]
                connection.response = io.BytesIO(json.dumps(data).encode())
                connection.response.status = 200

            def getresponse(connection):
                return connection.response

            def close(connection):
                connection.closed = True

        connection = Connection()
        stdout = io.StringIO()
        with (patch.dict(DEDUP.os.environ, GH_TOKEN="fixture"),
              patch.object(DEDUP.http.client, "HTTPSConnection", return_value=connection),
              redirect_stdout(stdout), redirect_stderr(io.StringIO())):
            self.assertEqual(DEDUP.main(["owner/repo", PUSHED, SKIP]), 0)
        self.assertTrue(connection.closed)
        self.assertEqual(stdout.getvalue(), "rust=false\n")

    def test_cli_missing_token_exits_zero_and_prints_only_rust_true(self):
        result = subprocess.run(
            [sys.executable, "-I", str(SCRIPT), "owner/repo", PUSHED, SKIP],
            env={"GH_TOKEN": ""},
            capture_output=True,
            text=True,
            check=True,
            timeout=5,
        )
        self.assertEqual(result.stdout, "rust=true\n")


if __name__ == "__main__":
    unittest.main()
