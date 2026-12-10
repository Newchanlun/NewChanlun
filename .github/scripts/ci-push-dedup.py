#!/usr/bin/env python3
"""判断 main 的 push 是否需要重跑 Rust。stdout 只输出 rust=true 或 rust=false。"""

import argparse
import http.client
import json
import os
import re
import sys
from contextlib import closing

SHA = re.compile(r"[0-9a-f]{40}")
REPO = re.compile(r"[\w.-]+/[\w.-]+", re.ASCII)


class RunRust(ValueError):
    pass


def commit_sha(value):
    if not SHA.fullmatch(value):
        raise RunRust("invalid commit or tree SHA")
    return value


def positive_id(value):
    if type(value) is not int or value <= 0:
        raise RunRust("invalid repository or workflow run ID")
    return value


def items(value):
    if not isinstance(value, list):
        raise RunRust("invalid API list")
    return value


def squash_head(api, pushed):
    pulls = items(api(f"commits/{pushed}/pulls?per_page=10"))
    if len(pulls) >= 10:
        raise RunRust("associated PR list may be truncated")
    matches = [
        pr for pr in pulls
        if pr["merge_commit_sha"] == pushed
        and pr["base"]["ref"] == "main"
        and positive_id(pr["base"]["repo"]["id"]) == positive_id(pr["head"]["repo"]["id"])
    ]
    if len(matches) != 1:
        raise RunRust("no unique same-repository PR merged to main")
    return commit_sha(matches[0]["head"]["sha"])


def changed_paths(api, parent, pushed):
    files = items(api(f"compare/{parent}...{pushed}")["files"])
    if not 0 < len(files) < 300:
        raise RunRust("empty or potentially truncated compare file list")
    paths = []
    for file in files:
        names = [file["filename"]]
        if "previous_filename" in file or file.get("status") == "renamed":
            names.append(file["previous_filename"])
        if any(not isinstance(name, str) or not name for name in names):
            raise RunRust("invalid changed path")
        paths.extend(names)
    return paths


def rust_green(api, run_id):
    result = api(f"actions/runs/{run_id}/jobs?filter=latest&per_page=100")
    jobs = items(result["jobs"])
    total = result["total_count"]
    if type(total) is not int or total != len(jobs):
        raise RunRust("invalid or truncated jobs list")
    return any(job["name"].startswith("rust-green ") and job["conclusion"] == "success" for job in jobs)


def merge_group_run(api, pushed):
    """#1926：经合并队列合入时 main 快进到合并组提交，推送的提交就是合并组 run 测过的同一个 SHA。"""
    runs = api(f"actions/workflows/ci.yml/runs?event=merge_group&status=success&head_sha={pushed}&per_page=20")
    for run in items(runs["workflow_runs"]):
        if positive_id(run["head_repository"]["id"]) != positive_id(run["repository"]["id"]):
            continue
        if not run["head_branch"].startswith("gh-readonly-queue/main/"):
            continue
        run_id = positive_id(run["id"])
        if rust_green(api, run_id):
            return run_id
    return None


def skip_reason(api, pushed, skip):
    commit = api(f"git/commits/{pushed}")
    parents = items(commit["parents"])
    if len(parents) not in (1, 2):
        raise RunRust("unsupported parent count")
    parent = commit_sha(parents[0]["sha"])
    queued = merge_group_run(api, pushed) if len(parents) == 1 else None
    if queued is None:
        head = commit_sha(parents[1]["sha"]) if len(parents) == 2 else squash_head(api, pushed)
        if commit_sha(commit["tree"]["sha"]) != commit_sha(api(f"git/commits/{head}")["tree"]["sha"]):
            raise RunRust("pushed tree differs from PR head")
    paths = changed_paths(api, parent, pushed)
    if "rust/Cargo.lock" in paths:
        raise RunRust("Cargo.lock changed")
    if ".github/actions/rust-job-setup/action.yml" in paths:
        raise RunRust("rust-job-setup changed")
    if ".github/workflows/ci.yml" in paths:
        raise RunRust("ci.yml changed")
    if all(skip.fullmatch(path) for path in paths):
        return "only skip-set files changed"
    if queued is not None:
        return f"merge group run {queued} ran Rust on the same commit"

    runs = api(f"actions/workflows/ci.yml/runs?event=pull_request&status=success&head_sha={head}&per_page=20")
    for run in items(runs["workflow_runs"]):
        if positive_id(run["head_repository"]["id"]) != positive_id(run["repository"]["id"]):
            continue
        run_id = positive_id(run["id"])
        if rust_green(api, run_id):
            return f"PR run {run_id} ran Rust on the same tree"
    raise RunRust("no PR run on the same tree that ran Rust")


def decide(api, pushed, skip_re):
    try:
        reason = skip_reason(api, commit_sha(pushed), re.compile(skip_re))
    except RunRust as error:
        return True, str(error)
    except (AttributeError, KeyError, TypeError, ValueError, re.error):
        return True, "invalid API response or skip pattern"
    except (OSError, http.client.HTTPException):
        return True, "GitHub API request failed or timed out"
    return False, reason


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", help="GitHub repository (owner/name)")
    parser.add_argument("sha", help="main push commit")
    parser.add_argument("skip_re", help="regular expression for Rust-independent paths")
    args = parser.parse_args(argv)
    token = os.environ.get("GH_TOKEN")
    if not token or not REPO.fullmatch(args.repo):
        rust, reason = True, "missing GH_TOKEN or invalid repository"
    else:
        with closing(http.client.HTTPSConnection("api.github.com", timeout=10)) as connection:
            def api(path):
                connection.request("GET", f"/repos/{args.repo}/{path}", headers={
                    "Accept": "application/vnd.github+json",
                    "Authorization": f"Bearer {token}",
                    "User-Agent": "NewChanlun-ci-push-dedup",
                    "X-GitHub-Api-Version": "2022-11-28",
                })
                with connection.getresponse() as response:
                    if response.status != 200:
                        raise RunRust(f"GitHub API HTTP {response.status}")
                    return json.load(response)

            rust, reason = decide(api, args.sha, args.skip_re)
    print(reason, file=sys.stderr)
    print(f"rust={'true' if rust else 'false'}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
