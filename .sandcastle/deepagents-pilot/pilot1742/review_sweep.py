"""#1742 正式审查的自动触发、对账与原生 auto-merge 撤销。

常驻入口是 executor serve 的每轮钩子（ServeRound）；本模块的 main 供手动运行。
同仓、非草稿、活动窗内的开放 main PR 按可沿用 PASS、再按 head 提交时间派审。
同一 PR 同时只派一次；只认当前坐标的最新登记轮，被覆盖报 needs-reconcile，不阻挡其他 PR。
中断或发布未完成的同一登记轮只认领一次；子进程登记或认领前退出，短期派发冷却不耗续跑机会。
限流退避只延后新审查与审查续跑，不影响发布续跑、对账与撤销。

#2131 R09 切换前无自动合入、无自动追平。兼容 --review-sweep-auto-merge / --auto-merge，
但只增加只读的三门与改动分类诊断，诊断不授权合入。获准人工合入者按 graph-engineering.md 核验；
切换后合入只走 R09 受控入口，sweep 不持合入凭据。

先撤销仓库所有开放 PR 的已知或未知挂载，再诊断和派审；仓库设置非明确关闭时整轮不派审／续发。
本轮见到任一已知或未知挂载，整仓等下一轮确认无挂载才派审／续发。原生挂载等必要证据读超时中止本轮并尝试撤销；
单笔撤销失败或超时记未确认，继续逐个尝试撤销其余候选，本轮仍不派审、不续发。
"""
from __future__ import annotations

import argparse
import json
import math
import os
import re
import subprocess
import sys
import time
import traceback
from collections.abc import Callable, Mapping
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any, NamedTuple, Protocol
from urllib.parse import parse_qs, quote, urlencode

from . import external_review
from .delivery import EffectPending
from .external_review import (
    DEFAULT_IDENTITY,
    OPEN_PULL_PARAMS,
    REPOSITORY,
    REPOSITORY_ID,
    STATE_ROOT,
    ExternalReview,
    OpenPullInventory,
    OpenPullsUnverified,
    SourceUnreadable,
    _git,
    _read,
    _save,
    git_environment,
    latest_review_status,
    open_pull_head,
    require_listed_target,
    reuse_status_is_later,
    review_status_matches,
    stable_open_pulls,
    verified_pages,
)
from .github_app import IdentityError
from .run import _ps_rows
from .workunit import REPO


class ResumeRun(NamedTuple):
    base_sha: str
    run_id: str
    publish_only: bool
    controller_code_head: str | None = None


Rows = list[tuple[int, int, str, str]]
Spawn = Callable[[int, int, str, Path, ResumeRun | None, str], int]
Sync = Callable[[int, str, str], None]
LAUNCH_BACKOFF_SECONDS = 600
# 限流退避：最近 RATE_LIMIT_RUNS 个已完结的审查 run 都有 reviewer 以 failure_code=rate_limited 失败时，自最后一个完结起
# RATE_LIMIT_BACKOFF_SECONDS 内不派新审查（不派 launch、不续跑 resume-review）；发布续跑、对账、撤 auto-merge 照常。
RATE_LIMIT_RUNS = 2
RATE_LIMIT_BACKOFF_SECONDS = 1800
MIN_LOOP_SECONDS = 180
# 派发先后：head 提交早于这么久的 PR 排在最后（只在没有更新的 PR 等着时才轮到）。
STALE_PUSH = timedelta(hours=48)
MERGE_CHECKS = ("deepagents/review", "ci-ok", "DevSkim")
GATE = frozenset(MERGE_CHECKS)
FILES_CAP = 3000
FETCH_TIMEOUT_SECONDS = 120
REVIEW_APP_ID = 5664795
ACTIONS_APP_ID = 15368
WORKFLOWS = {"ci-ok": ".github/workflows/ci.yml", "DevSkim": ".github/workflows/devskim.yml"}
BASE_CHANGE_EVENTS = frozenset({"base_ref_changed", "automatic_base_change_succeeded", "automatic_base_change_failed"})
REVIEW_STATUS = re.compile(
    r"run=([a-f0-9-]{36}) b=([a-f0-9]{12}) h=([a-f0-9]{12}) (success|pending|failure|error)"
    r"(?: reuse=([a-f0-9-]{36}) p=([a-f0-9]{12}))?"
)
# Commit Status 只露出 bot 账号；用 GET /apps/{slug} 核数值身份。
REVIEW_PUBLISHER = (REVIEW_APP_ID, "newchanlun-review-gate")
GH_TIMEOUT_SECONDS = 60
GITHUB_HOST = "github.com"
# 执行器 App：交付时在冻结 head 上自写 deepagents/review=success（作者侧独审，不是正式非作者双审）。
EXECUTOR_APP_ID = DEFAULT_IDENTITY["app_id"]


def configured_publisher(config: Path | None = None) -> tuple[int, str] | None:
    """和正式发布读取同一身份配置；缺席用执行器 App，坏配置不回退。这里只验证元数据，不读取私钥。"""
    try:
        identity = external_review.load_identity(config or external_review.IDENTITY_CONFIG, Path("/unused"))
    except (IdentityError, OSError):
        return None
    return identity.app_id, identity.app_slug

# 人工确认只剩两类：实盘下单或资金、密钥或凭证。出处：用户 2026-11-07、2026-11-08 的裁定，原话留痕在
#   https://github.com/Newchanlun/NewChanlun/issues/1742#issuecomment-6719202631
# CI 与分支保护配置不属于两类；来源及合入规程见 graph-engineering.md。
# 两类的边界按仓库实际入口定（2026-11-07 逐个核对用途），不按名字猜；新增同类入口时更新本表。
#   实盘下单或资金：X 执行域、E 经济、B 域、唯一生产 launcher（会话命名约定 x_/e_/b_/production_），E/B 经济事实库
#     （账本 book、allocation、finance……）、trading、funding_record；Python 实盘 runner、执行器与券商/交易所配置
#     （trading_system/config/broker_config.py：IBKR 实盘/纸交易端口、Hyperliquid 主网/测试网）；会连实盘端口下单的脚本
#     （tws_margin_check.py、analysis/buy_28316_warrant.py：TWS 7496 提交 LMT 单）。
#     不含：diagnostic_fill（头注释：不产生正式成交或持仓）、回测、行情抓取、其余 analysis。
#   密钥或凭证：密钥材料与凭证配置文件本身；不含讲到 token 的普通代码或文档。
HUMAN_GATED: dict[str, re.Pattern[str]] = {
    "live-trading-or-funds": re.compile(
        r"^rust/src/bin/(x_|e_|b_|production_)[^/]*session[^/]*\.rs$"
        r"|^rust/src/(economic_session|trading|funding_record)/|^rust/src/funding_record\.rs$"
        r"|^trading_system/(live|execution)/|^trading_system/config/broker_config\.py$|^src/newchan/trading/"
        r"|^tws_margin_check\.py$|^analysis/buy_28316_warrant\.py$"),
    "secrets-or-credentials": re.compile(
        r"\.(pem|key|p12|pfx|p8)$|(^|/)\.env(\.[^/]*)?$|(^|/)\.(envrc|netrc|npmrc|pypirc)$|(^|/)id_(rsa|ed25519|ecdsa|dsa)$"
        r"|(^|/)(secrets?|credentials?)\.(json|ya?ml|toml|ini)$",
        re.IGNORECASE),
}
# 没有动作的状态，不写日志。review-backoff 由本轮一行 rate-limit-backoff 汇总，不逐个 PR 记。
QUIET = frozenset({"done", "draft", "stale-pr", "review-backoff"})


class EvidenceInsufficient(RuntimeError):
    """证据不足：清单、检查或必需检查读不全，撤原生 auto-merge，不升级成人工确认。"""


def _github_second(stamp: str) -> int:
    try:
        return external_review.github_second(stamp)
    except ValueError as error:
        raise EvidenceInsufficient(str(error)) from error


def _numeric_id(item: dict) -> int:
    value = item.get("id")
    if type(value) is not int or value <= 0:
        raise ValueError("缺正整数 ID")
    return value


def _github_object_ids(item: dict) -> tuple[int | str, ...]:
    ids: list[int | str] = []
    if item.get("id") is not None:
        ids.append(_numeric_id(item))
    if item.get("node_id") is not None:
        node = item["node_id"]
        if not isinstance(node, str) or not re.fullmatch(r"[A-Za-z0-9_+/\-]+={0,2}", node):
            raise ValueError("GitHub node_id 无效")
        ids.append(node)
    if not ids:
        raise ValueError("GitHub 对象缺身份")
    return tuple(ids)


def _timeline_ids(item: dict) -> tuple[object, ...]:
    event = item["event"]
    if not isinstance(event, str) or not re.fullmatch(r"[a-z][a-z0-9_-]*", event):
        raise ValueError("时间线缺事件类型")
    if event == "committed":
        sha = item.get("sha")
        if not isinstance(sha, str) or not re.fullmatch(r"[0-9a-fA-F]{40}", sha):
            raise ValueError("提交事件缺完整 SHA")
        return ((event, sha.lower()),)
    if event == "cross-referenced":
        # GitHub Timeline REST 不为交叉引用提供事件 ID；updated_at 可变，不作身份。
        source, actor = item["source"], item.get("actor")
        if source.get("type", "issue") != "issue":
            raise ValueError("交叉引用缺 issue 来源")
        issue_ids = _github_object_ids(source["issue"])
        actor_ids = (None,) if actor is None else _github_object_ids(actor)
        created = external_review.github_second(item["created_at"])
        return tuple((event, created, issue, who) for issue in issue_ids for who in actor_ids)
    if event in BASE_CHANGE_EVENTS:
        _numeric_id(item)  # 改投必须保留正整数事件 ID；不能用 node_id 替代。
    if event in ("line-commented", "commit-commented"):
        # 这两种时间线对象可以只提供一组评论，而事件自身无 ID。
        comments = item.get("comments")
        if comments is not None:
            if not isinstance(comments, list):
                raise ValueError("时间线评论组无效")
            nested = tuple((event, identifier) for comment in comments for identifier in _github_object_ids(comment))
            if nested and item.get("id") is None and item.get("node_id") is None:
                return nested
            return (*_github_object_ids(item), *nested)
    return _github_object_ids(item)  # 评论、审查等只读事件可用任一合法身份；有两种就验证两种。


def human_gated(files: list[str]) -> dict[str, list[str]]:
    """命中人工确认两类的文件，按类别列出；空表示不需要人工确认。"""
    hits: dict[str, list[str]] = {}
    for name in files:
        for category, pattern in HUMAN_GATED.items():
            if pattern.search(name):
                hits.setdefault(category, []).append(name)
    return hits


class GitHubPort(Protocol):
    """GitHub 端口（宿主 gh 凭据）。唯一的写操作是撤销原生 auto-merge。"""
    def open_pulls(self) -> OpenPullInventory: ...
    def committed_at(self, head: str) -> str: ...
    def pr(self, number: int) -> dict[str, Any]: ...
    def status_history(self, sha: str) -> list[dict]: ...
    def review_status(self, number: int, state: dict[str, Any], runs: list[dict],
                      publisher: tuple[int, str]) -> str | None: ...
    def checks(self, number: int, state: dict[str, Any], bindings: dict[str, int | None],
               review_runs: list[dict]) -> dict[str, str]: ...
    def required_checks(self) -> dict[str, int | None]: ...
    def allow_auto_merge(self) -> bool: ...
    def pr_files(self, number: int) -> list[dict[str, Any]]: ...
    def disable_auto_merge(self, number: int) -> None: ...


PublicationProof = tuple[tuple[str, int, str], tuple[int, str]]


class InspectedPull(NamedTuple):
    pr: dict[str, Any]
    entry: dict[str, Any]
    report: dict[str, Any]
    can_review: bool
    withdrawal: dict[str, Any]
    confirmed_publication: PublicationProof | None


def _publication_scope(base: str, head: str, publisher: tuple[int, str] | None) -> tuple[str, str, dict] | None:
    if publisher is None:
        return None
    app_id, slug = publisher
    return base, head, {"app_id": app_id, "creator": f"{slug}[bot]"}


def _publication_binding(row: dict) -> tuple[str, int, str] | None:
    publication = (row["outcome"] or {}).get("publication")
    if publication:
        return row["target"]["run_id"], publication["id"], publication["state"]
    return None


class GhCli:
    def __init__(self, repository: str = REPO, timeout: float = GH_TIMEOUT_SECONDS):
        self.repository, self.timeout = repository, timeout
        self._bots: dict[tuple[int, str], str | None] = {}
        self._committed: dict[str, str] = {}

    def committed_at(self, head: str) -> str:
        """head 提交的 committer 时间（ISO 8601）。同一 SHA 的提交不可变，按 SHA 缓存，每个新 head 只读一次接口。"""
        if head not in self._committed:
            self._committed[head] = json.loads(self._gh("api", f"repos/{self.repository}/git/commits/{head}"))[
                "committer"]["date"]
        return self._committed[head]

    def _gh(self, *args: str) -> str:
        try:
            return subprocess.run(["gh", *args], capture_output=True, text=True, check=True,
                                  env={**os.environ, "GH_HOST": GITHUB_HOST},
                                  timeout=self.timeout).stdout
        except subprocess.TimeoutExpired as error:  # 挂住的 gh 不能拖住 serve：按源读不到处理，整轮作废
            target = next((a for a in args if a.startswith("repos/")), " ".join(args[:2]))
            raise SourceUnreadable(f"github ({target.split('?')[0]}) timed out after {self.timeout:g}s", error) from None

    def _read_page(self, path: str, page: int) -> tuple[Any, str | None]:
        raw = self._gh("api", "-i", "--hostname", GITHUB_HOST, f"{path}&page={page}")
        headers, separator, body = raw.replace("\r\n", "\n").partition("\n\n")
        status, *fields = headers.splitlines() or [""]
        if not separator or not re.fullmatch(r"HTTP/\d+(?:\.\d+)? 200(?: .*)?", status):
            raise ValueError("GitHub 未取得完整的 HTTP 200 分页")
        links = [value.strip() for field in fields for name, _, value in [field.partition(":")]
                 if name.lower() == "link"]
        return json.loads(body), ", ".join(links) if links else None

    @property
    def repository_id(self) -> int | None:
        return REPOSITORY_ID if self.repository.lower() == REPOSITORY.lower() else None

    def _require_repository(self, repo: dict) -> None:
        expected = self.repository_id
        if (type(repo.get("id")) is not int or repo["id"] <= 0
                or (repo["id"] != expected if expected is not None
                    else str(repo.get("full_name", "")).lower() != self.repository.lower())):
            raise EvidenceInsufficient("GitHub 仓库身份与目标仓库不符")

    def _inventory(self, path: str, key: str | None = None, *, capped: bool = False,
                   identities: Callable[[dict], tuple[object, ...]] | None = None) -> list[dict]:
        """验页链、唯一身份、已声明总量；Actions 带查询条件时最多返回 1,000 条。"""
        resource, query = path.split("?", 1)
        endpoint = resource.removeprefix(f"repos/{self.repository}")
        params = {name: values[0] for name, values in parse_qs(query).items()}
        try:
            items: list[dict] = []
            counts = []
            for page in verified_pages(lambda p: self._read_page(path, p), self.repository, self.repository_id,
                                       endpoint, params):
                part = page if key is None else page[key]
                if not isinstance(part, list) or len(part) > 100 or not all(isinstance(item, dict) for item in part):
                    raise ValueError("分页不是有效对象列表")
                items.extend(part)
                if key is not None:
                    counts.append(page["total_count"])
            if any(type(count) is not int or count != len(items) for count in counts):
                raise ValueError("计数与分页不符")
            if capped and len(items) >= 1000:
                raise ValueError("触及 Actions 查询上限")
            ids = [identifier for item in items for identifier in (
                identities(item) if identities is not None else (_numeric_id(item),))]
            if len(set(ids)) != len(ids):
                raise ValueError("身份重复，分页不完整")
            return items
        except SourceUnreadable:
            raise
        except (subprocess.CalledProcessError, AttributeError, KeyError, TypeError, ValueError) as error:
            raise EvidenceInsufficient(f"读不全 GitHub 分页：{resource}（{type(error).__name__}）") from error

    def open_pulls(self) -> OpenPullInventory:
        path = f"repos/{self.repository}/pulls?{urlencode(OPEN_PULL_PARAMS)}"
        try:
            return stable_open_pulls(lambda page: self._read_page(path, page), self.repository, self.repository_id)
        except OpenPullsUnverified as error:
            raise SourceUnreadable("github open pulls", error) from error

    def pr(self, number: int) -> dict[str, Any]:
        data = json.loads(self._gh("api", f"repos/{self.repository}/pulls/{number}"))
        self._require_repository(data["base"]["repo"])
        repository_id = data["base"]["repo"]["id"]
        if (data["number"] != number or data["base"]["ref"] != "main" or data["head"]["repo"]["id"] != repository_id
                or data["state"] != "open" or data["draft"] is not False):
            raise EvidenceInsufficient("PR 不再是同仓、开放且非 draft 的 main 目标")
        head, base = data["head"]["sha"], data["base"]["sha"]
        if not all(re.fullmatch(r"[0-9a-f]{40}", sha or "") for sha in (head, base)):
            raise EvidenceInsufficient("PR 缺完整 base/head SHA")
        return {"head": head, "base": base, "head_ref": data["head"]["ref"], "changed_files": data["changed_files"],
                "mergeable_state": data["mergeable_state"], "auto_merge": data.get("auto_merge", True) is not None,
                "repository_id": repository_id, "pr_id": data["id"], "created_at": data["created_at"]}

    def _bot(self, publisher: tuple[int, str]) -> str | None:
        if publisher not in self._bots:
            app_id, slug = publisher
            self._bots[publisher] = (f"{slug}[bot]"
                                     if json.loads(self._gh("api", f"apps/{slug}")).get("id") == app_id else None)
        return self._bots[publisher]

    def review_status(self, number: int, state: dict[str, Any], runs: list[dict],
                      publisher: tuple[int, str]) -> str | None:
        return self._review_check(number, state, self.status_history(state["head"]), runs, publisher)

    def status_history(self, sha: str) -> list[dict]:
        endpoint = f"/commits/{external_review.parse_sha(sha)}/statuses"
        path = f"repos/{self.repository}{endpoint}?{urlencode(external_review.STATUS_PAGE_PARAMS)}"
        try:
            return external_review.stable_status_pages(lambda page: self._read_page(path, page),
                                                       self.repository, self.repository_id, endpoint)
        except (subprocess.CalledProcessError, AttributeError, KeyError, TypeError, ValueError, IdentityError) as error:
            raise EvidenceInsufficient(f"读不全 GitHub 分页：{endpoint}（{type(error).__name__}）") from error

    def reuse_readback(self, sha: str) -> tuple[int, str, list[dict]] | None:
        """仅用于排序的只读快照；实际沿用由 App 子进程重新核对。"""
        publisher = configured_publisher()
        if publisher is None or (bot := self._bot(publisher)) is None:
            return None
        try:
            return publisher[0], bot, self.status_history(sha)
        except EvidenceInsufficient:
            return None

    def _review_check(self, number: int, state: dict[str, Any], statuses: list[dict],
                      review_runs: list[dict], publisher: tuple[int, str] = REVIEW_PUBLISHER) -> str | None:
        pr_binding = {"pr_number": number, "repository_id": state["repository_id"]}
        registered_rows = [row for row in review_runs if all(row["target"].get(k) == v for k, v in pr_binding.items())]
        try:
            order = external_review.registration_order([row["target"] for row in registered_rows],
                                                       allow_reserved_gaps=True)  # 调度器已核持久账本。
        except external_review.NeedsReconcile:
            return "superseded"
        frozen = {**pr_binding, "head_sha": state["head"]}
        rows = [row for row in registered_rows if row["target"].get("head_sha") == state["head"]]
        newest = max(rows, key=lambda row: order[row["target"]["run_id"]], default=None)
        publications = {
            row["outcome"]["publication"]["id"]: row for row in rows
            if (row["outcome"] or {}).get("publication") and row["outcome"].get("verdict") != "STALE"
        }
        try:
            item = latest_review_status(statuses)
        except (KeyError, ValueError) as error:
            raise EvidenceInsufficient(str(error)) from error
        if item is None:
            return "superseded" if publications else None
        row = publications.get(item["id"])
        if row is None:
            if newest is not None:
                target, outcome = newest["target"], newest["outcome"] or {}
                if (target["base_sha"] == state["base"] and not outcome.get("publication")
                        and (bot := self._bot(publisher))):
                    prefix = f"run={target['run_id']} b={target['base_sha'][:12]} h={state['head'][:12]}"
                    expected = {"pending": f"{prefix} pending"}
                    verdict = outcome.get("verdict")
                    final_state = {"PASS": "success", "BLOCK": "failure", "FAILED": "error"}.get(str(verdict))
                    if final_state is not None and outcome.get("state") == final_state:
                        description = f"{prefix} {final_state}"
                        source = (outcome.get("reused_from") or {}).get("run_id")
                        if source is not None:
                            description += f" reuse={source} p={target['patch_id'][7:19]}"
                        expected[final_state] = description
                    if any(review_status_matches(item, app_id=publisher[0], bot=bot, sha=state["head"],
                                                 state=kind, description=desc)
                           for kind, desc in expected.items()):
                        return "pending"  # 允许受绑定的续跑自行认回，磁盘终态仍未发布。
            return "superseded" if publications else "pending"
        registered, outcome = row["target"], row["outcome"]
        publication = outcome["publication"]
        match = REVIEW_STATUS.fullmatch(item.get("description") or "")
        base = registered.get("base_sha") or ""
        run_id = registered.get("run_id")
        identity = {**frozen, "base_sha": base, "run_id": run_id}
        reused = outcome.get("reused_from") or {}
        bot = self._bot(publisher)
        if (not bot or not review_status_matches(item, app_id=publisher[0], bot=bot, sha=state["head"],
                                                 state=publication["state"],
                                                 description=publication["description"])
                or not match or (match[1], match[2], match[3], match[4]) != (run_id, base[:12], state["head"][:12], item["state"])
                or outcome.get("run_id") != run_id
                or any((outcome.get("target") or {}).get(k) != v for k, v in identity.items())
                or publication.get("sha") != state["head"] or reused.get("run_id") != match[5]
                or (match[5] is not None and (registered.get("patch_id") or "")[7:19] != match[6])):
            return "superseded"
        if row is not newest:
            # 旧轮可见只证明新轮还需续发，不能覆盖新轮已落盘的发布收据。
            return "superseded" if newest is not None and _publication_binding(newest) else "pending"
        if base != state["base"]:
            return "pending"  # 另由 decide 根据旧 base 的副作用判定是否对账。
        if item["state"] in ("failure", "error"):
            return "failure"
        if item["state"] == "success" and outcome.get("verdict") == "PASS":
            if reused and not row.get("baseline_reuse"):
                try:
                    if not reuse_status_is_later(outcome["registration_evidence"]["original_status_updated_at"], item):
                        return "superseded"
                except (KeyError, ValueError):
                    return "superseded"
            return "success"
        return "superseded"

    def _target_history(self, number: int, state: dict[str, Any]) -> None:
        """按同仓 head ref 查全部 PR（包括已关闭）；现算的 run.pull_requests 不能证明历史目标。"""
        repo, ref = self.repository, state["head_ref"]
        owner = repo.split("/")[0]
        prefix = f"repos/{repo}"
        pulls = self._inventory(f"{prefix}/pulls?head={owner}:{quote(ref, safe='')}&state=all&per_page=100")
        targets = [pr for pr in pulls if pr["number"] == number]
        if (len(targets) != 1 or targets[0]["id"] != state["pr_id"]
                or targets[0]["state"] != "open" or targets[0]["draft"] is not False
                or (targets[0]["base"]["sha"], targets[0]["head"]["sha"]) != (state["base"], state["head"])):
            raise EvidenceInsufficient("同源 PR 分页缺目标 PR，或其 base/head 已漂移")
        repository_id = state["repository_id"]
        for pr in pulls:
            if (pr["base"]["ref"] != "main" or pr["base"]["repo"]["id"] != repository_id
                    or pr["head"]["repo"]["id"] != repository_id or pr["head"]["ref"] != ref):
                raise EvidenceInsufficient(f"同源 PR #{pr['number']} 未始终指向本仓 main")
            events = self._inventory(f"{prefix}/issues/{pr['number']}/timeline?per_page=100", identities=_timeline_ids)
            if any(event["event"] in BASE_CHANGE_EVENTS for event in events):
                raise EvidenceInsufficient(f"同源 PR #{pr['number']} 有改投目标的历史事件")

    def _run_target(self, number: int, state: dict[str, Any], workflow: str, run: dict) -> bool:
        if run["event"] != "pull_request" or run["path"] != workflow:
            return False
        repository_id = state["repository_id"]
        if run["repository"]["id"] != repository_id or run["head_sha"] != state["head"]:
            raise EvidenceInsufficient("GitHub Actions run 的仓库或 head 不符")
        head_repo = run.get("head_repository") or {}
        if ((head_repo.get("id") is not None and head_repo["id"] != repository_id)
                or (run.get("head_branch") is not None and run["head_branch"] != state["head_ref"])):
            return False  # SHA 可跨分支共享；已证无关的 run 不要求其查询时 PR 关联仍在。
        prs = run["pull_requests"]
        if not prs:
            raise EvidenceInsufficient("GitHub Actions run 缺服务端 PR 关联")
        if not any(pr["id"] == state["pr_id"] or pr["number"] == number for pr in prs):
            return False
        pr = prs[0]
        if (len(prs) != 1 or (pr["id"], pr["number"]) != (state["pr_id"], number)
                or pr["base"]["ref"] != "main" or pr["base"]["sha"] != state["base"]
                or pr["head"]["sha"] != state["head"] or pr["head"]["ref"] != state["head_ref"]
                or run["head_branch"] != state["head_ref"] or run["head_repository"]["id"] != repository_id
                or any(pr[end]["repo"]["id"] != repository_id for end in ("base", "head"))):
            raise EvidenceInsufficient("GitHub Actions run 的 PR、目标或 head 不唯一或不符")
        if _github_second(run["created_at"]) < _github_second(state["created_at"]):
            raise EvidenceInsufficient("GitHub Actions run 早于当前 PR")
        return True

    def _actions_check(self, number: int, state: dict[str, Any], name: str) -> str:
        prefix = f"repos/{self.repository}"
        workflow = WORKFLOWS[name]
        runs = self._inventory(
            f"{prefix}/actions/workflows/{workflow.rsplit('/', 1)[-1]}/runs"
            f"?event=pull_request&head_sha={state['head']}&per_page=100", "workflow_runs", capped=True)
        applicable = [run for run in runs if self._run_target(number, state, workflow, run)]
        if not applicable or any(run["status"] != "completed" for run in applicable):
            return "pending"
        # 重跑不生成新 run；较大的 Check Run ID 不能把较早创建的 run 变成最新 run。
        latest = max(applicable, key=lambda run: (_github_second(run["created_at"]), run["id"]))
        run_id = latest["id"]
        run = json.loads(self._gh("api", f"{prefix}/actions/runs/{run_id}"))
        if (not self._run_target(number, state, workflow, run)
                or any(run[k] != latest[k] for k in ("id", "workflow_id", "check_suite_id", "created_at"))):
            raise EvidenceInsufficient("GitHub Actions run 原件与库存不符")
        attempt = run["run_attempt"]
        if type(attempt) is not int or attempt <= 0:
            raise EvidenceInsufficient("GitHub Actions run 缺有效 attempt")
        if run["status"] != "completed" or attempt != latest["run_attempt"]:
            return "pending"
        if run["conclusion"] != "success" or latest["conclusion"] != "success":
            return "failure"
        jobs = self._inventory(f"{prefix}/actions/runs/{run_id}/attempts/{attempt}/jobs?per_page=100", "jobs")
        matches = [job for job in jobs if job["name"] == name]
        if len(matches) != 1:
            raise EvidenceInsufficient(f"{name} 缺唯一的适用作业")
        job = matches[0]
        link = re.fullmatch(rf"https://api\.github\.com/{re.escape(prefix)}/check-runs/([1-9][0-9]*)",
                            job.get("check_run_url") or "", re.IGNORECASE)
        if (link is None or job["run_id"] != run_id or job["run_attempt"] != attempt
                or job["head_sha"] != state["head"]):
            raise EvidenceInsufficient("GitHub Actions job 与选定 run、attempt 或 head 不符")
        check_id = int(link[1])
        check = json.loads(self._gh("api", f"{prefix}/check-runs/{check_id}"))
        if (check["id"] != check_id or check["name"] != name or check["head_sha"] != state["head"]
                or check["check_suite"]["id"] != run["check_suite_id"]
                or (check.get("app") or {}).get("id") != ACTIONS_APP_ID):
            raise EvidenceInsufficient("GitHub Actions job 与绑定 App 的 Check Run 不符")
        if job["status"] != "completed" or check["status"] != "completed":
            return "pending"
        if job["conclusion"] != "success" or check["conclusion"] != "success":
            return "failure"
        return "success"

    def checks(self, number: int, state: dict[str, Any], bindings: dict[str, int | None],
               review_runs: list[dict]) -> dict[str, str]:
        """只读诊断。Actions 的查询时关联不证明触发身份，结果不能用于签发或合入。"""
        result: dict[str, str] = {}
        if bindings.get("deepagents/review") == REVIEW_APP_ID:
            review = self.review_status(number, state, review_runs, REVIEW_PUBLISHER)
            if review is not None:
                result["deepagents/review"] = review
        if result.get("deepagents/review") == "superseded" or state.get("mergeable_state") == "behind":
            return result  # 覆盖先交对账；旧 base 不查 Actions。
        actions = [name for name in WORKFLOWS if bindings.get(name) == ACTIONS_APP_ID]
        if actions:
            self._target_history(number, state)
        for name in actions:
            result[name] = self._actions_check(number, state, name)
        return result

    def required_checks(self) -> dict[str, int | None]:
        """strict 与 enforce_admins 同开时读取必检；未绑 App 的已配置检查保留键，值为 None。"""
        rules = json.loads(self._gh("api", f"repos/{self.repository}/branches/main/protection"))
        checks = rules.get("required_status_checks") or {}
        if checks.get("strict") is not True or (rules.get("enforce_admins") or {}).get("enabled") is not True:
            return {}
        bindings: dict[str, int | None] = {}
        for check in checks.get("checks", []):
            name, app = check["context"], check.get("app_id")
            bound = app if type(app) is int and app > 0 else None
            bindings[name] = bound if bindings.get(name, bound) == bound else None
        for context in checks.get("contexts", []):
            bindings.setdefault(context, None)
        return bindings

    def allow_auto_merge(self) -> bool:
        """仓库设置：是否允许挂 GitHub 原生 auto-merge。只认明确的 false；字段缺失或不是布尔值都按开着算。"""
        repo = json.loads(self._gh("api", f"repos/{self.repository}"))
        self._require_repository(repo)
        return repo.get("allow_auto_merge") is not False

    def pr_files(self, number: int) -> list[dict[str, Any]]:
        return self._inventory(f"repos/{self.repository}/pulls/{number}/files?per_page=100",
                               identities=lambda item: (item["filename"],))

    def disable_auto_merge(self, number: int) -> None:
        self._gh("pr", "merge", str(number), "-R", f"{GITHUB_HOST}/{self.repository}", "--disable-auto")


def run_review_command(number: int, attempt: int, head: str, private_key: Path,
                       resume: ResumeRun | None = None, *, base: str | None = None) -> list[str]:
    command = [sys.executable, "-m", "pilot1742.review_sweep", "run-review", "--pr", str(number),
               "--attempt", str(attempt), "--expect-head", head, "--private-key", str(private_key)]
    if resume is not None:
        command += _resume_args(resume)
        if resume.controller_code_head is not None:
            command += ["--registered-controller", resume.controller_code_head]
    elif base is not None:
        command += ["--expect-base", base]
    return command


def _resume_args(resume: ResumeRun) -> list[str]:
    return ["--expect-base", resume.base_sha, "--expect-run-id", resume.run_id] + (
        ["--publish-only"] if resume.publish_only else [])


def _run_state_path(folder: Path, run_id: str, suffix: str) -> Path:
    if not isinstance(run_id, str) or not re.fullmatch(r"[0-9a-f]{8}(?:-[0-9a-f]{4}){3}-[0-9a-f]{12}", run_id):
        raise ValueError("续跑须使用规范的 run UUID")
    if folder.resolve() != folder.absolute():
        raise IdentityError("续跑状态目录不能经过符号链接")
    return folder / f"{run_id}.{suffix}"


def _resume_marker(folder: Path, run_id: str) -> Path:
    return _run_state_path(folder, run_id, "resumes")


def _reconcile_record(number: int, head: str, attempt: int, resume: ResumeRun) -> dict:
    return {"run_id": resume.run_id, "pr": number, "base": resume.base_sha, "head": head,
            "attempt": attempt, "controller_code_head": resume.controller_code_head, "reason": "needs-reconcile"}


def _withdraw_known_mounts(github: GitHubPort, mounts: Mapping[int, str | None]) -> list[dict[str, Any]]:
    """清单不全时只撤已观察到的候选；单个失败不阻止其余尝试。"""
    actions: list[dict[str, Any]] = []
    for number, head in sorted(mounts.items()):
        entry = {"pr": number, "action": "native-auto-merge-withdrawal", "auto_merge_withdrawn": True}
        if head is not None:
            entry["head"] = head
        try:
            github.disable_auto_merge(number)
        except Exception as error:
            entry.update(auto_merge_withdrawn=False, withdraw_error=str(error))
        actions.append(entry)
    return actions


_REVIEWER = re.compile(r"pilot1742\.(review_sweep run-review|external_review review-pr) --pr (\d+) ")


def reviewer_processes(rows: Rows) -> int:
    """活着（非僵尸）的审查进程数：并发上限按进程数算，同一 PR 的多个 attempt/head 各占一个名额（kimi 审 aa117154）。"""
    return sum(1 for _, _, stat, command in rows if not stat.startswith("Z") and _REVIEWER.search(command + " "))


def reviewing(rows: Rows) -> set[int]:
    """正在审查的 PR 号：活着（非僵尸）的 run-review 或 review-pr 进程，含操作员手动起的 review-pr。"""
    return {int(m.group(2)) for _, _, stat, command in rows if not stat.startswith("Z")
            for m in [_REVIEWER.search(command + " ")] if m}


class Sweep:
    def __init__(self, github: GitHubPort, lane: ExternalReview, spawn: Spawn, *,
                 state_root: Path = STATE_ROOT, max_running: int = 2, rows: Callable[[], Rows] = _ps_rows,
                 sync: Sync | None = None, auto_merge: bool = False, max_age: timedelta = timedelta(hours=24),
                 now: Callable[[], datetime] = lambda: datetime.now(timezone.utc),
                 publisher: Callable[[], tuple[int, str] | None] = configured_publisher):
        self.github, self.lane, self.spawn, self.rows, self.sync = github, lane, spawn, rows, sync
        self.publisher = publisher
        self.folder = state_root / "sweep"
        self._sync_failed = False
        self._backoff: dict[str, Any] | None = None
        self.max_running, self.auto_merge, self.max_age, self.now = max_running, auto_merge, max_age, now

    def open_pulls(self) -> OpenPullInventory:
        return self.github.open_pulls()

    def _eligible(self, pr: dict[str, Any]) -> str | None:
        if pr.get("draft"):
            return "draft"
        if (pr["head"].get("repo") or {}).get("id") != pr["base"]["repo"]["id"]:
            return "foreign-head"
        updated = pr.get("updated_at")
        if updated is not None and datetime.fromisoformat(updated.replace("Z", "+00:00")) < self.now() - self.max_age:
            return "stale-pr"
        return None

    def launch_order(self, pulls: list[dict[str, Any]], busy: set[int],
                     actions: list[dict[str, Any]]) -> list[dict[str, Any]]:
        """审查派发的先后（并发上限内谁先拿到名额）。只改先后，不改每个 PR 派不派、怎么审。
        1. 当前 head 能沿用同 patch_id/policy/contract 的已发布 PASS 的（ExternalReview.would_reuse，约 1 分钟、不调模型）；
        2. 其余按 head 提交的 committer 时间从新到旧；
        3. head 提交早于 STALE_PUSH（48 小时）或时间读不到的排最后，组内同样从新到旧。
        同组同时间按 PR 号升序。不进活动窗的 PR 本轮跳过，不读接口，排在末尾；已在审的 PR 不探沿用。
        排在后面的不会被饿死：前面的 PR 已完成、在退避或要操作员处理时都不占名额，名额空着就轮到它。"""
        def key(pr: dict[str, Any]) -> tuple[int, float, int]:
            number = pr["number"]
            try:
                if self._eligible(pr):
                    return 3, 0.0, number
                pushed = datetime.fromisoformat(self.github.committed_at(pr["head"]["sha"]).replace("Z", "+00:00"))
            except SourceUnreadable as error:
                error.pr_number = number
                raise
            except Exception:
                return 2, 0.0, number
            try:
                if number not in busy and self.lane.would_reuse({
                        "repository_id": pr["base"]["repo"]["id"], "pr_number": number,
                        "base_repository_id": pr["base"]["repo"]["id"], "base_ref": pr["base"]["ref"],
                        "base_sha": pr["base"]["sha"], "head_repository_id": pr["head"]["repo"]["id"],
                        "head_ref": pr["head"]["ref"], "head_sha": pr["head"]["sha"]}):
                    return 0, -pushed.timestamp(), number
            except SourceUnreadable as error:
                actions.append({"pr": number, "head": pr["head"]["sha"], "action": "reuse-priority-unavailable",
                                "reason": str(error)})
            except Exception:  # 本地沿用证据只决定优先级；不能被当成远端挂载证据。
                pass
            return (2 if pushed < self.now() - STALE_PUSH else 1), -pushed.timestamp(), number
        return sorted(pulls, key=key)

    def rate_limit_backoff(self) -> dict[str, Any] | None:
        """限流退避是否生效：按 outcome.json 的写入时间取最近 RATE_LIMIT_RUNS 个已完结且真派过模型的 run（有逐位结论、
        不是 STALE；沿用 run 不调模型，不算），都有 reviewer 回执记 failure_code=rate_limited、且最后一个完结不足
        RATE_LIMIT_BACKOFF_SECONDS 时返回日志行，否则 None。读不了的 run 跳过。"""
        found: list[tuple[float, str, bool]] = []
        stamped: list[tuple[float, Path]] = []
        for path in (self.lane.state_root / "runs").glob("*/outcome.json"):
            try:
                stamped.append((path.stat().st_mtime, path))
            except OSError:
                continue
        for mtime, path in sorted(stamped, reverse=True):
            try:
                target_path = path.with_name("target.json")
                target = _read(target_path)
                if external_review.ReviewTarget(**target).key != path.parent.name:
                    continue
                # 只统计实际派过模型的本地汇总；沿用标记不触发原 head 的远端复验。
                outcome = self.lane._status_row(target_path, target, direct_only=True)["outcome"]
                if not outcome or outcome.get("verdict") not in ("PASS", "BLOCK", "FAILED") or not outcome.get("reviews"):
                    continue
                limited = False
                for receipt in path.parent.glob("*/receipt.json"):
                    try:
                        limited = limited or json.loads(receipt.read_text()).get("failure_code") == "rate_limited"
                    except (OSError, ValueError, AttributeError):
                        continue
            except (OSError, ValueError, AttributeError, KeyError, TypeError, IdentityError, SourceUnreadable):
                continue
            found.append((mtime, str(outcome.get("run_id")), limited))
            if len(found) == RATE_LIMIT_RUNS:
                break
        if len(found) < RATE_LIMIT_RUNS or not all(limited for _, _, limited in found):
            return None
        until = found[0][0] + RATE_LIMIT_BACKOFF_SECONDS
        if self.now().timestamp() >= until:
            return None
        return {"action": "rate-limit-backoff", "runs": [run for _, run, _ in found],
                "until": datetime.fromtimestamp(until, timezone.utc).isoformat()}

    def _has_commits(self, *shas: str) -> bool:
        try:
            for sha in shas:
                _git(self.lane.source, "cat-file", "-e", f"{sha}^{{commit}}")
        except subprocess.CalledProcessError:
            return False
        return True

    def _sync_commits(self, number: int, base: str, head: str) -> tuple[str, dict | None] | None:
        if self.sync is None:
            return "needs-source-sync", None
        source = f"git fetch {REPO} main pull/{number}/head"
        if self._sync_failed:
            return "source-unreadable", {"unreadable": source, "reason": "本轮 fetch 已失败过，下轮再试"}
        try:
            self.sync(number, base, head)
        except Exception as error:  # 读不到对象就不派发，避免本轮超时逐个累加。
            self._sync_failed = True
            detail = getattr(error, "stderr", b"") or b""
            detail = detail.decode(errors="replace") if isinstance(detail, bytes) else str(detail)
            return "source-unreadable", {"unreadable": source,
                                         "reason": f"{type(error).__name__}: {detail.strip()[:200] or error}"}
        return None if self._has_commits(base, head) else ("needs-source-sync", None)

    def _refresh_after_sync(self, number: int, base: str, head: str) -> tuple[str, dict | None] | None:
        try:
            pr = self.github.pr(number)
        except Exception as error:
            raise SourceUnreadable(f"PR #{number} 对象同步后复读", error) from error
        # 坐标即使已变，看到的挂载也要由父轮撤销，并阻止本轮剩余派发。
        if pr.get("auto_merge") is not False:
            return "native-auto-merge-observed", {"now": pr["head"]}
        if pr["head"] != head:
            return "head-moved", {"now": pr["head"]}
        if pr["base"] != base:
            return "base-moved", None
        return None

    def _launch(self, number: int, head: str, attempt: int, *, base: str, resume: ResumeRun | None = None) -> int:
        self.folder.mkdir(parents=True, exist_ok=True, mode=0o700)
        return self.spawn(number, attempt, head, self.folder / "logs" / f"p{number}-{head[:12]}-a{attempt}.log",
                          resume, base)

    def _resume_once(self, number: int, head: str, target: dict, action: str) -> tuple[str, dict | None]:
        attempt = target["attempt"]
        resume = ResumeRun(target["base_sha"], target["run_id"], action == "publish", target["controller_code_head"])
        try:
            rejected = _read(_run_state_path(self.folder, resume.run_id, "reconcile.json"))
        except FileNotFoundError:
            pass
        else:
            if rejected == _reconcile_record(number, head, attempt, resume):
                return "needs-reconcile", {"run_id": resume.run_id}
        if _resume_marker(self.folder, resume.run_id).exists() and not (
                resume.publish_only and self.lane.retry_success_postcheck(external_review.ReviewTarget(**target))):
            return ("needs-reconcile" if action == "publish" else "needs-operator"), None
        dispatch = _run_state_path(self.folder, resume.run_id, "dispatched.json")
        try:
            retry_at = _read(dispatch)["retry_at"]
        except FileNotFoundError:
            pass
        else:
            if self.now().timestamp() < retry_at:
                return "resume-dispatch-backoff", {"run_id": resume.run_id,
                    "until": datetime.fromtimestamp(retry_at, timezone.utc).isoformat()}
        self.folder.mkdir(parents=True, exist_ok=True, mode=0o700)
        # 派发先登记冷却，覆盖子进程认领前异常退出和被杀；这不是 .resumes 的执行认领。
        _save(dispatch, {"retry_at": self.now().timestamp() + LAUNCH_BACKOFF_SECONDS})
        return f"resume-{action}", {"pid": self._launch(number, head, attempt, base=resume.base_sha, resume=resume),
                                    "attempt": attempt}

    def decide(self, pr: dict[str, Any], busy: set[int], running: int, *,
               confirmed_publication: PublicationProof | None = None,
               _synced: bool = False) -> tuple[str, dict | None]:
        number, head, base = pr["number"], pr["head"]["sha"], pr["base"]["sha"]
        if number in busy:
            return "running", None
        publisher = self.publisher()
        try:
            registered, order = self.lane.registration_status(
                number, persist_reconcile=True, publication_scope=_publication_scope(base, head, publisher))
        except external_review.ReviewEvidenceUnavailable as error:
            return "needs-source-sync", {"reason": str(error)}
        except external_review.NeedsReconcile as error:
            return "needs-reconcile", {"reason": str(error)}

        def newest_registration(rows: list[dict]) -> dict | None:
            return max(rows, key=lambda row: order[row["target"]["run_id"]], default=None)

        matching = [row for row in registered if row["target"].get("head_sha") == head]
        runs = [row for row in matching if row["target"]["run_id"] in order]
        current = [r for r in runs if r["target"].get("base_sha") == base]
        row = newest_registration(current)
        latest = newest = newest_registration(runs)
        while newest is not None and newest is not row:
            run_id = newest["target"]["run_id"]
            if newest.get("run_locked"):
                break
            if newest.get("evidence_unavailable"):
                return "needs-source-sync", {"run_id": run_id, "reason": newest["evidence_unavailable"]}
            # 旧 base 的无副作用 STALE 不占当前 base 的派审水位；不得遮掉更早但仍未决的轮次。
            if _run_state_path(self.folder, run_id, "reconcile.json").exists():
                break
            try:
                if newest.get("needs_reconcile"):
                    break
                clear = (self.lane.stale_without_publication(newest, self.github.status_history)
                         if newest["outcome"] is not None else
                         self.lane.seal_interrupted_before_pending(newest["target"], base, self.github.status_history))
                if not clear:
                    break
            except (EvidenceInsufficient, SourceUnreadable, IdentityError, EffectPending,
                    OSError, ValueError, KeyError, TypeError):
                # 历史不全也不能判定该轮无副作用；只阻断这个 PR，不占派发名额。
                break
            runs.remove(newest)
            newest = newest_registration(runs)
        if newest is not row:
            return "needs-reconcile", {"run_id": newest["target"]["run_id"]} if newest else None
        if row is not None and row.get("evidence_unavailable"):
            if (not _synced and self.sync is not None and row.get("missing_current_commits") is True
                    and not self.lane.publication_needs_reconcile(row["target"])):
                if running >= self.max_running:
                    return "queued", None
                failure = self._sync_commits(number, base, head)
                if failure is not None:
                    return failure
                refreshed = self._refresh_after_sync(number, base, head)
                if refreshed is not None:
                    return refreshed
                return self.decide(pr, busy, running, confirmed_publication=confirmed_publication, _synced=True)
            return "needs-source-sync", {"run_id": row["target"]["run_id"], "reason": row["evidence_unavailable"]}
        if row is not None and (row.get("needs_reconcile") or self.lane.publication_needs_reconcile(row["target"])):
            return "needs-reconcile", {"run_id": row["target"]["run_id"]}
        if row is not None and (latest is not row or (row["outcome"] or {}).get("verdict") == "STALE"):
            row = None  # 不复活已被取代的登记；须为当前 base 新建最高水位的 attempt。
        if (row is None or not (row["outcome"] or {}).get("publication")) and any(
                "registration_seq" not in old["target"] and old["target"]["run_id"] in order for old in registered):
            return "needs-reconcile", {"reason": "PR 有未封存的旧登记；须先运行 seal-legacy，禁止新登记"}
        if row is not None and (row["outcome"] or {}).get("publication"):
            # registration_status 已对独立水位校验全部提交；远端回读不能弥补缺失的新登记。
            if (confirmed_publication is not None and publisher is not None
                    and (_publication_binding(row), publisher) == confirmed_publication):
                return "done", None
            return "needs-reconcile", {"run_id": row["target"]["run_id"],
                                      "reason": "最新登记轮的发布收据未经本轮远端对账"}
        if running >= self.max_running:
            return "queued", None
        if row is not None and row["outcome"]:
            return self._resume_once(number, head, row["target"], "publish")
        if self._backoff is not None:  # 限流退避：不派新审查（含续跑审查），本轮汇总一行日志
            return "review-backoff", None
        if not self._has_commits(base, head):
            if _synced:
                return "needs-source-sync", None
            failure = self._sync_commits(number, base, head)
            if failure is not None:
                return failure
            refreshed = self._refresh_after_sync(number, base, head)
            if refreshed is not None:
                return refreshed
        if row is not None:  # 中断：最新有效 run 只续跑一次
            return self._resume_once(number, head, row["target"], "review")
        attempt = max((r["target"]["attempt"] for r in matching if r["target"].get("base_sha") == base), default=0) + 1
        # 子进程在登记前就退出（读 PR 失败、App 身份未就绪、controller 不干净）时同一 attempt 会原样再派；
        # 退避一段时间，免得每轮都派一个必死的子进程。
        marker = self.folder / f"p{number}-{head}-{base}-a{attempt}.launched"
        if marker.exists() and time.time() - marker.stat().st_mtime < LAUNCH_BACKOFF_SECONDS:
            return "launch-backoff", None
        self.folder.mkdir(parents=True, exist_ok=True, mode=0o700)
        marker.write_text(str(time.time()))
        return "launch", {"pid": self._launch(number, head, attempt, base=base), "attempt": attempt}

    def tick(self) -> list[dict[str, Any]]:
        actions: list[dict[str, Any]] = []
        if self.auto_merge:
            actions.append({"action": "auto-merge-disabled-pre-cutover",
                            "reason": "切换前停用自动合入与追平；#2131 R09 冻结、排空、发布互斥及触发时 PR 归属上线后，合入只走统一入口"})
        first_setting_error: SourceUnreadable | None = None
        try:
            native = self._native_enabled(actions)
        except SourceUnreadable as error:
            native, first_setting_error = True, error
        try:
            inventory = self.open_pulls()
            all_pulls = sorted(inventory.pulls, key=lambda pr: pr["number"])
            listed_mounts = inventory.observed_mounts
        except Exception as error:
            failure = error if isinstance(error, SourceUnreadable) else SourceUnreadable("github open pulls", error)
            failure.actions = actions + _withdraw_known_mounts(self.github, failure.observed_mounts)
            if failure is error:
                raise
            raise failure from error
        remaining = {pr["number"]: pr for pr in all_pulls}
        self._sync_failed = False
        affected: int | None = None
        withdrawals: dict[int, dict[str, Any]] = {}
        inspected: list[InspectedPull] = []
        # 即使撤销返回成功，也要等下一轮的完整清单确认全仓无残留。
        repo_blocked = bool(listed_mounts)
        # 清单后来不再包含该 PR，也不能抹去这一轮已经见到的挂载。
        actions.extend(_withdraw_known_mounts(self.github, {n: head for n, head in listed_mounts.items()
                                                            if n not in remaining}))

        def withdrawal_reports() -> list[dict[str, Any]]:
            return [{"pr": pr["number"], "head": pr["head"]["sha"], "action": "native-auto-merge-withdrawal",
                     **withdrawals[pr["number"]]} for pr in all_pulls if pr["number"] in withdrawals]

        def inspection_reports() -> list[dict[str, Any]]:
            return [{**item.entry, **item.report, **item.withdrawal} for item in inspected
                    if item.report["action"] != "review-inspected" or item.withdrawal]

        def withdraw(number: int, native_auto_merge_armed: bool) -> dict[str, Any]:
            nonlocal repo_blocked
            result = self._withdraw(number, native_auto_merge_armed)
            if result.get("auto_merge_withdrawn") is False:
                repo_blocked = True
            return result

        try:
            if first_setting_error is not None:
                raise first_setting_error
            # 先处理全仓挂载（包括 draft、外仓及非 main PR）；缺字段不等于未挂载。
            for pr in sorted(all_pulls, key=lambda pr: "auto_merge" not in pr):
                if pr["number"] in listed_mounts:
                    number = pr["number"]
                    withdrawals[number] = withdraw(number, True)

            if native:
                return actions + withdrawal_reports()
            pulls = [pr for pr in all_pulls if pr["base"]["ref"] == "main"]
            remaining = {pr["number"]: pr for pr in pulls}
            try:
                rows = self.rows()
            except Exception as error:
                raise SourceUnreadable("host process table", error) from error
            busy, running = reviewing(rows), reviewer_processes(rows)
            self._backoff = self.rate_limit_backoff()
            held: list[int] = []
            publisher = self.publisher()
            bindings = self._diagnostic_bindings(actions, publisher) if self.auto_merge else None
            for pr in self.launch_order(pulls, busy, actions):
                number, head = pr["number"], pr["head"]["sha"]
                entry = {"pr": number, "head": head}
                affected = number
                native_auto_merge_armed = number in withdrawals
                observed_mount = False

                def mark_mount_unknown_or_present(number: int) -> None:
                    nonlocal observed_mount, repo_blocked
                    observed_mount = repo_blocked = True
                    if withdrawals.get(number, {}).get("auto_merge_withdrawn") is True:
                        del withdrawals[number]

                def observe(state: dict[str, Any], number: int = number) -> None:
                    if state.get("auto_merge") is not False:
                        mark_mount_unknown_or_present(number)
                    try:
                        external_review.parse_sha(state["head"])
                    except (KeyError, ValueError) as error:
                        raise SourceUnreadable("github PR head", error) from error

                def read_mount_state(number: int = number) -> dict[str, Any]:
                    try:
                        state = self.github.pr(number)
                        observe(state)
                        return state
                    except Exception:
                        # 失败的更新读数不能用初读或已成功的撤销倒证；本轮须停派，继续尽力撤销。
                        mark_mount_unknown_or_present(number)
                        raise

                try:
                    skip = self._eligible(pr)
                    if skip:
                        report: dict[str, Any] = {"action": skip}
                    else:
                        state = read_mount_state()
                        report = self._inspect(pr, state, bindings, publisher, read_mount_state)
                except SourceUnreadable:
                    raise
                except Exception as error:
                    kind = "evidence-insufficient" if isinstance(error, EvidenceInsufficient) else "error"
                    report = {"action": kind, "reason": str(error)}
                native_auto_merge_armed = native_auto_merge_armed or observed_mount
                can_review = report.pop("can_review", report["action"] in (
                    "check-report", "review-inspected", "needs-human-confirm"))
                confirmed_publication = report.pop("confirmed_publication", None)
                prior = withdrawals.pop(number, None)
                if prior is not None and prior.get("auto_merge_withdrawn") is False:
                    withdrawal = prior
                elif prior is not None and not observed_mount:
                    withdrawal = prior
                else:
                    withdrawal = withdraw(number, native_auto_merge_armed)
                if report.get("human_gated"):
                    report["native_auto_merge_armed"] = native_auto_merge_armed
                inspected.append(InspectedPull(pr, entry, report, can_review and not native_auto_merge_armed, withdrawal,
                                               confirmed_publication))
                remaining.pop(number)
        except SourceUnreadable as error:
            actions.extend(inspection_reports())
            actions.extend(withdrawal_reports())
            actions.extend(error.actions)
            # 初读未挂载不排除超时后的挂载；本轮已尝试的结果单列，不重复请求。
            self._fail_closed({n: pr for n, pr in remaining.items() if n not in withdrawals},
                              actions, error.pr_number or affected)
            error.actions = actions
            raise
        # 最终设置未确认关闭时，所有本轮 main PR 都可能在检查窗口重新挂载，包括已成功撤过的。
        def final_withdrawals() -> list[dict[str, Any]]:
            mounts = {pr["number"]: open_pull_head(pr) for pr in pulls}
            return inspection_reports() + withdrawal_reports() + _withdraw_known_mounts(self.github, mounts)

        try:
            native = self._native_enabled(actions)
        except SourceUnreadable as error:
            error.actions = actions + final_withdrawals()
            raise
        if native:
            return actions + final_withdrawals()
        actions.extend(withdrawal_reports())  # 非 main PR 只撤销，不进入诊断或派审。
        # 完成所有 PR 的检查及撤销后才派审／续发；撤过挂载的 PR 要等下一轮确认。
        for pr, entry, report, can_review, withdrawal, confirmed_publication in inspected:
            number = entry["pr"]
            try:
                if can_review and repo_blocked:
                    actions.append({**entry, "action": "native-auto-merge-repo-blocked"})
                elif can_review and withdrawal.get("auto_merge_withdrawn") is not False:
                    try:
                        action, details = self.decide(pr, busy, running, confirmed_publication=confirmed_publication)
                    except SourceUnreadable:
                        raise
                    except Exception as error:
                        action, details = "error", {"reason": f"{type(error).__name__}: {error}"}
                    if action == "native-auto-merge-observed":
                        repo_blocked = True
                        mount = withdraw(number, True)
                        actions.append({**entry, "action": "native-auto-merge-withdrawal", **mount})
                    if action == "review-backoff":
                        held.append(number)
                    running += action in ("launch", "resume-review", "resume-publish")
                    actions.append({**entry, "action": action, **(details or {})})
                if report["action"] != "review-inspected" or withdrawal:
                    actions.append({**entry, **report, **withdrawal})
            except SourceUnreadable as error:
                self._fail_closed({number: pr}, actions, number)
                error.actions = actions
                raise
        if self._backoff is not None:
            actions.append({**self._backoff, "held": held})
        return actions

    def _native_enabled(self, actions: list[dict[str, Any]]) -> bool:
        try:
            native = self.github.allow_auto_merge() is not False
            reason = "仓库允许原生 auto-merge 或设置未知"
        except SourceUnreadable as error:
            actions.append({"action": "native-auto-merge-enabled", "reason": str(error)})
            raise
        except Exception as error:
            native, reason = True, f"读取仓库设置 allow_auto_merge 失败：{type(error).__name__}: {error}"
        if native:
            actions.append({"action": "native-auto-merge-enabled", "reason": reason})
        return native

    def _diagnostic_bindings(self, actions: list[dict[str, Any]],
                             publisher: tuple[int, str] | None) -> dict[str, int | None] | None:
        try:
            bindings, unsafe = self._merge_bindings(publisher)
        except Exception as error:
            actions.append({"action": "evidence-insufficient", "scope": "diagnostic-only",
                            "reason": f"读取 main 必需检查失败：{error}"})
            return None
        if unsafe:
            actions.append({"action": "merge-protection-mismatch", "reason": unsafe})
        return bindings

    def _review_binding_unsafe(self, bound: int | None, publisher: tuple[int, str] | None) -> str | None:
        """必需检查 deepagents/review 须绑定审查专用 App（IDENTITY_CONFIG 配的那个），且它不是执行器 App。
        绑定执行器 App 时，其交付自写的 success 就能冒充正式双审。"""
        reviewer = publisher[0] if publisher else None
        if bound == EXECUTOR_APP_ID:
            return f"必需检查 deepagents/review 绑定执行器 App {bound}：执行器交付时自写的 success 会被当成正式审查，不合入"
        if reviewer == EXECUTOR_APP_ID:
            return f"正式审查使用执行器 App {reviewer} 回退身份，只可对账；合入门要求专用审查 App {REVIEW_APP_ID}"
        if bound != REVIEW_APP_ID or bound != reviewer:
            return (f"必需检查 deepagents/review 绑定 App {bound}，与审查身份文件配的审查 App {reviewer} 不符"
                    "（或身份文件缺失、读不了），不合入")
        return None

    def _merge_bindings(self, publisher: tuple[int, str] | None) -> tuple[dict[str, int | None], str | None]:
        required = self.github.required_checks()
        missing = GATE - required.keys()
        unsafe = self._review_binding_unsafe(required.get("deepagents/review"), publisher)
        if unsafe:
            required.pop("deepagents/review", None)
        if missing:
            return required, f"main 须 strict、enforce_admins 且必检齐全；缺 {sorted(missing)}"
        if unsafe is None and any(required[name] != ACTIONS_APP_ID for name in WORKFLOWS):
            unsafe = "ci-ok 与 DevSkim 均须绑定 GitHub Actions App 15368"
        return required, unsafe

    def complete_files(self, number: int, state: dict[str, Any]) -> list[str]:
        """该 head 的完整改动路径（含改名前路径）；读不全时用本地精确 diff，仍不行就证据不足。"""
        try:
            entries = self.github.pr_files(number)
        except SourceUnreadable:
            raise
        except Exception as error:
            raise EvidenceInsufficient(f"读取文件清单失败：{type(error).__name__}: {error}") from None
        names = {e["filename"] for e in entries}
        if len(entries) < FILES_CAP and len(names) == state["changed_files"]:
            return sorted(names | {e["previous_filename"] for e in entries if e.get("previous_filename")})
        try:  # 截断或数目不符：本地精确 diff（--no-renames 同时列出改名两端）
            merge_base = _git(self.lane.source, "merge-base", state["base"], state["head"]).decode().strip()
            raw = _git(self.lane.source, "diff", "--name-only", "-z", "--no-renames", merge_base, state["head"])
        except subprocess.CalledProcessError:
            raise EvidenceInsufficient(f"文件清单不全（接口 {len(entries)} 条，changed_files={state['changed_files']}），"
                                       "本地也缺对象") from None
        return sorted(p for p in raw.decode().split("\0") if p)

    def _inspect(self, pr: dict[str, Any], state: dict[str, Any],
                 bindings: dict[str, int | None] | None, publisher: tuple[int, str] | None,
                 read_mount_state: Callable[[], dict[str, Any]]) -> dict[str, Any]:
        """核当前身份、人工确认类别与正式发布。诊断不产生合入或追平计划。"""
        number, head, base = pr["number"], pr["head"]["sha"], pr["base"]["sha"]
        if state["head"] != head:
            return {"action": "head-moved", "now": state["head"]}
        if state["base"] != base:
            return {"action": "base-moved"}
        try:
            rows, order = self.lane.registration_status(number, publication_scope=_publication_scope(base, head, publisher))
        except external_review.ReviewEvidenceUnavailable as error:
            return {"action": "needs-source-sync", "reason": str(error)}
        except external_review.NeedsReconcile as error:
            return {"action": "needs-reconcile", "reason": str(error)}
        runs = [row for row in rows if row["target"]["run_id"] in order]
        # 对账按实际发布者，独立于保护绑定和文件分类。
        head_runs = [row for row in runs if row["target"].get("head_sha") == head]
        newest = max(head_runs, key=lambda row: order[row["target"]["run_id"]], default=None)
        if (newest is not None and newest["target"].get("base_sha") == base
                and (newest.get("needs_reconcile") or newest.get("evidence_unavailable"))):
            again = read_mount_state()
            if again["head"] != head:
                return {"action": "head-moved", "classified": head, "now": again["head"]}
            if again["base"] != base:
                return {"action": "base-moved"}
            # 仍由执行决策区分暂缺证据与确证矛盾；不让旧轮发布遮蔽本轮。
            return {"action": "review-inspected"}
        # 这里认回有收据的正式发布；旧 base STALE 即使没有收据，也由 decide 另核完整状态历史。
        published = any(_publication_binding(row) and row["outcome"].get("verdict") != "STALE" for row in head_runs)
        if published and publisher is None:
            raise EvidenceInsufficient("无法识别正式审查的发布身份")
        try:
            review = self.github.review_status(number, state, runs, publisher) if published and publisher else None
        except SourceUnreadable:
            raise
        except Exception as error:
            raise EvidenceInsufficient(f"读取 {head[:12]} 的正式发布失败：{error}") from error
        reconcile = {"action": "needs-reconcile", "review": "superseded", "queue_head": False,
                     "reason": "正式状态已被取代，须核对后为当前 PR/base/head 重新审查"}
        local_binding = _publication_binding(newest) if newest is not None else None
        proof = {"confirmed_publication": (local_binding, publisher) if local_binding is not None
                 and publisher is not None and review in ("success", "failure") else None}
        try:
            files = self.complete_files(number, state) if self.auto_merge else []
        except SourceUnreadable as error:
            if review == "superseded":
                error.actions.append({"pr": number, "head": head, **reconcile, "file_evidence_error": str(error)})
            raise
        except Exception as error:
            if review == "superseded":
                return {**reconcile, "file_evidence_error": str(error)}
            return {"action": "evidence-insufficient", "reason": str(error),
                    "can_review": isinstance(error, EvidenceInsufficient), **proof}
        try:
            again = read_mount_state()
        except SourceUnreadable:
            raise
        except Exception as error:
            raise EvidenceInsufficient(f"复核 head 失败：{error}") from error
        if again["head"] != head:
            return {"action": "head-moved", "classified": head, "now": again["head"]}
        if again["base"] != base:
            return {"action": "base-moved"}
        if self.auto_merge and again["changed_files"] != state["changed_files"]:
            raise EvidenceInsufficient("复核时改动文件数变化")
        gated = human_gated(files)
        if review == "superseded":
            return reconcile
        if gated:
            return {"action": "needs-human-confirm", "gated": gated, "human_gated": True, **proof}
        if bindings is not None:
            try:
                # 已对账的结果只有来自专用 App 且保护绑定正确时才可出现在三门诊断。
                diagnostic = {k: v for k, v in bindings.items() if k != "deepagents/review" or not published}
                checks = self.github.checks(number, again, diagnostic, runs)
                if (published and review is not None and "deepagents/review" in bindings
                        and not (newest or {}).get("baseline_reuse")):
                    checks["deepagents/review"] = review
            except Exception as error:
                return {"action": "evidence-insufficient", "reason": f"读取 {head[:12]} 的检查失败：{error}",
                        "can_review": True, **proof}
            return {"action": "check-report", "checks": {name: checks.get(name) for name in MERGE_CHECKS},
                    "mergeable_state": again["mergeable_state"], "scope": "diagnostic-only", **proof}
        return {"action": "review-inspected", **proof}

    def _withdraw(self, number: int, native_auto_merge_armed: bool) -> dict[str, Any]:
        if not native_auto_merge_armed:
            return {}
        try:
            self.github.disable_auto_merge(number)
        except Exception as error:
            return {"auto_merge_withdrawn": False, "withdraw_error": f"{type(error).__name__}: {error}"}
        return {"auto_merge_withdrawn": True}

    def _fail_closed(self, remaining: dict[int, dict[str, Any]], actions: list[dict[str, Any]],
                     affected: int | None) -> None:
        for number in sorted(remaining, key=lambda n: (
                n != affected, remaining[n].get("auto_merge", True) is None, "auto_merge" not in remaining[n], n)):
            pr = remaining[number]
            entry = {"pr": number, "head": pr["head"]["sha"], "action": "fail-closed-withdraw"}
            actions.append({**entry, **self._withdraw(number, True)})


def report(actions: list[dict[str, Any]], prefix: str = "") -> None:
    """每个动作一行 JSON；无动作的状态不写，但同条的撤销结果必须留存。"""
    for action in actions:
        if action.get("action") not in QUIET or "auto_merge_withdrawn" in action:
            print(prefix + json.dumps(action, ensure_ascii=False), flush=True)


class ServeRound:
    """executor serve 每轮调用一次的钩子：至多跑一轮 sweep，距上一轮不足 interval 秒就跳过（GitHub 核心限额，
    见 MIN_LOOP_SECONDS）。上一轮的时间记在状态目录的文件上，launchd 重启 serve 也不会加密轮次。每个动作一行日志，
    前缀 `review-sweep `；输入源读不到或整轮出错时记一行写明原因，不抛出，serve 循环照常继续。"""

    def __init__(self, sweep: Sweep, *, interval: float = MIN_LOOP_SECONDS, clock: Callable[[], float] = time.time):
        self.sweep, self.interval, self.clock = sweep, interval, clock
        self.stamp = sweep.folder / "serve-round.last"

    def __call__(self) -> list[dict[str, Any]] | None:
        """返回本轮动作；本轮不到时间或失败返回 None。"""
        try:
            last = float(self.stamp.read_text())
        except (OSError, ValueError):
            last = None
        now = self.clock()
        if last is not None and 0 <= now - last < self.interval:
            return None
        try:
            self.sweep.folder.mkdir(parents=True, exist_ok=True, mode=0o700)
            self.stamp.write_text(repr(now))  # 先记时间：本轮失败也按间隔重试，不每轮重打接口
            actions = self.sweep.tick()
        except SourceUnreadable as error:
            report([*error.actions, {"action": "round-skipped", "unreadable": error.source, "reason": str(error)}],
                   "review-sweep ")
            return None
        except Exception as error:
            report([{"action": "tick-error", "reason": f"{type(error).__name__}: {error}"}], "review-sweep ")
            return None
        report(actions, "review-sweep ")
        return actions


FETCH_CREDENTIAL = ("-c", "credential.helper=", "-c", "credential.helper=!gh auth git-credential")


def fetch_command(source: Path, url: str, number: int) -> list[str]:
    # 先清空再只挂 gh 自己的凭据助手：与 sweep 其余 GitHub 读写同一份宿主 gh 登录。仓库私有时也能取；
    # 本进程不读、不打印 token（由 gh 直接交给 git），也不引入新的密钥。
    return ["git", "-c", "core.hooksPath=/dev/null", *FETCH_CREDENTIAL, "-C", str(source), "fetch", "--no-tags",
            "--quiet", url, "main", f"pull/{number}/head"]


def fetch_environment() -> dict[str, str]:
    """external_review 的 git 环境（关全局/系统配置、不弹终端提示），外加 gh 找到自己登录状态所需的 HOME 与 GH_CONFIG_DIR。"""
    env = git_environment()
    env.update({k: os.environ[k] for k in ("HOME", "GH_CONFIG_DIR") if k in os.environ})
    return env


def fetcher(source: Path, url: str = f"https://github.com/{REPO}.git") -> Sync:
    """sweep 的 sync：把 main 与 PR head 取进宿主对象库，只写 FETCH_HEAD，不动 HEAD、分支与工作区（controller
    身份不变）。认证走宿主 gh 的凭据助手（见 fetch_command）；失败由 decide 记 source-unreadable。"""
    def sync(number: int, base: str, head: str) -> None:
        subprocess.run(fetch_command(source, url, number), env=fetch_environment(), check=True, capture_output=True,
                       timeout=FETCH_TIMEOUT_SECONDS)
    return sync


def serve_round(private_key: Path, *, auto_merge: bool = False, max_running: int = 1) -> ServeRound:
    """executor serve 用的钩子。max_running 默认 1：HOST 上同时在跑的审查不超过它，操作员手动起的 review-pr 也算
    （reviewing）。同一 PR 有活进程就不再派（decide 的 running）；各审查子进程照常各自过空间与额度准入。
    风险：两道准入都按单个 run 算，不是总量。空间准入只看本 run 的快照，不给同时在跑、还没铺开快照的 run 预留；
    额度准入只统计已结束 run 的回执。上限 N 时最多 N 个 run（每个 2 个模型）同时铺快照、同时耗额度，
    可能集体超占外盘或超出每日上限。调高 N 前先查外盘剩余空间（df -h /Volumes/AgentStorage）。"""
    github = GhCli()
    lane = ExternalReview(None, reuse_readback=github.reuse_readback)
    return ServeRound(Sweep(github, lane, spawner(private_key), max_running=max_running, auto_merge=auto_merge,
                            sync=fetcher(lane.source)))


def spawner(private_key: Path) -> Spawn:
    def spawn(number: int, attempt: int, head: str, log: Path, resume: ResumeRun | None, base: str) -> int:
        log.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
        with open(log, "ab", opener=lambda p, f: os.open(p, f, 0o600)) as out:
            return subprocess.Popen(run_review_command(number, attempt, head, private_key, resume, base=base),
                                    stdin=subprocess.DEVNULL,
                                    stdout=out, stderr=out, start_new_session=True,
                                    cwd=Path(__file__).resolve().parents[1]).pid
    return spawn


def _registered_resume_target(folder: Path, number: int, head: str, attempt: int, resume: ResumeRun) -> dict:
    key = external_review._run_key(REPOSITORY_ID, number, resume.base_sha, head, external_review.POLICY, attempt)
    registered = _read(folder.parent / "runs" / key / "target.json")
    target = external_review.ReviewTarget(**registered)
    if (target.key != key or target.run_id != resume.run_id
            or (resume.controller_code_head is not None and target.controller_code_head != resume.controller_code_head)):
        raise IdentityError("登记原件与续跑绑定不符")
    return registered


def _durable_resume_reconcile(folder: Path, number: int, head: str, attempt: int, resume: ResumeRun) -> bool:
    try:
        refusal = _run_state_path(folder, resume.run_id, "reconcile.json")
        if refusal.exists() and _read(refusal) == _reconcile_record(number, head, attempt, resume):
            return True
        lane = ExternalReview(None, state_root=folder.parent)
        return lane.publication_needs_reconcile(_registered_resume_target(folder, number, head, attempt, resume))
    except (IdentityError, OSError, ValueError, KeyError, TypeError):
        return False


def run_review(argv: list[str], github: GitHubPort | None = None) -> int:
    """子进程入口：复核冻结坐标和原生 auto-merge，未确认安全时不登记也不续发。"""
    parser = argparse.ArgumentParser(prog="pilot1742.review_sweep run-review")
    parser.add_argument("--pr", required=True, type=int)
    parser.add_argument("--attempt", required=True, type=int)
    parser.add_argument("--expect-head", required=True)
    parser.add_argument("--private-key", required=True, type=Path)
    parser.add_argument("--expect-base", required=True, help="调度时核对的完整 base SHA")
    parser.add_argument("--expect-run-id", help="续跑绑定的既有 run UUID")
    parser.add_argument("--registered-controller", help="调度器登记的原 controller SHA，用于绑定确定性拒绝记录")
    parser.add_argument("--publish-only", action="store_true", help="只补发绑定 run 的完工结论")
    args = parser.parse_args(argv)
    if args.publish_only and not args.expect_run_id:
        parser.error("续跑须同时绑定 --expect-base 与 --expect-run-id")
    if args.registered_controller is not None and not args.expect_run_id:
        parser.error("--registered-controller 只用于绑定 run 的续跑")
    try:
        external_review.parse_sha(args.expect_base)
        if args.expect_run_id is not None:
            folder = STATE_ROOT / "sweep"
            marker = _resume_marker(folder, args.expect_run_id)
            external_review.parse_sha(args.expect_head)
            if args.registered_controller is not None:
                external_review.parse_sha(args.registered_controller)
    except (IdentityError, ValueError) as error:
        parser.error(str(error))
    github = github or GhCli()
    mounts: dict[int, str | None] = {args.pr: None}
    try:
        native = github.allow_auto_merge() is not False
        inventory = github.open_pulls()
        listed_mounts = inventory.observed_mounts
        mounts.update(listed_mounts)  # 下一次读取详情可能失败；不能丢掉已见的撤销候选。
        state = github.pr(args.pr)
        mounts[args.pr] = state["head"]
        if (state["head"] != args.expect_head and state.get("auto_merge") is False
                and not listed_mounts and not native):
            print(json.dumps({"pr": args.pr, "action": "head-moved-not-reviewed", "expected": args.expect_head}))
            return 3
        require_listed_target(inventory.pulls, args.pr, state["head"])
        if native or listed_mounts or state.get("auto_merge") is not False or github.allow_auto_merge() is not False:
            raise EvidenceInsufficient("仓库设置或全仓开放 PR 的原生 auto_merge 未确认关闭")
        again = github.pr(args.pr)
        if again["head"] != args.expect_head or again.get("auto_merge") is not False:
            raise EvidenceInsufficient("复核时目标 PR 的 head 或原生 auto_merge 已漂移")
    except Exception as error:
        if isinstance(error, (SourceUnreadable, OpenPullsUnverified)):
            mounts.update(error.observed_mounts)
        # PASS 收据不动，下次通过安全准入后可以用同一 attempt 续发。
        report([{"pr": args.pr, "action": "native-auto-merge-not-reviewed", "reason": str(error)}])
        report(_withdraw_known_mounts(github, mounts))
        return 3
    command = ["review-pr", "--pr", str(args.pr), "--attempt", str(args.attempt),
               "--expect-head", args.expect_head, "--private-key", str(args.private_key), "--require-non-draft"]
    if args.expect_run_id is None:
        return external_review.main([*command, "--expect-base", args.expect_base, "--create-only"])

    resume = ResumeRun(args.expect_base, args.expect_run_id, args.publish_only, args.registered_controller)
    already_claimed = marker.exists()
    if already_claimed:
        retry_postcheck = False
        try:
            if resume.publish_only:
                registered = _registered_resume_target(folder, args.pr, args.expect_head, args.attempt, resume)
                retry_postcheck = ExternalReview(None, state_root=folder.parent).retry_success_postcheck(
                    external_review.ReviewTarget(**registered))
        except (OSError, ValueError, KeyError, TypeError, IdentityError):
            pass
        if not retry_postcheck:
            print(json.dumps({"action": "needs-reconcile", "reason": "该 attempt 已消费一次性续跑机会"},
                             ensure_ascii=False))
            return external_review.RECONCILE_EXIT

    def claim_resume() -> None:
        nonlocal already_claimed
        if already_claimed:
            raise external_review.NeedsReconcile("已消费的一次性续跑只准重验，禁止再次发送")
        folder.mkdir(parents=True, exist_ok=True, mode=0o700)
        try:
            # 正式入口在 run 锁内即将发送或运行模型才认领；实际执行中断不释放。
            fd = os.open(marker, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600)
        except FileExistsError:
            already_claimed = True
            raise external_review.NeedsReconcile("该 attempt 已消费一次性续跑机会") from None
        with os.fdopen(fd, "w") as stream:
            stream.write(f"{args.expect_run_id}\n")
            stream.flush()
            os.fsync(stream.fileno())
        external_review._fsync_dir(folder)
        external_review._fsync_dir(folder.parent)  # 首次创建 sweep 目录也须持久。

    def record_binding_refusal() -> None:
        if not already_claimed and resume.controller_code_head is not None:
            path = _run_state_path(folder, resume.run_id, "reconcile.json")
            _save(path, _reconcile_record(args.pr, args.expect_head, args.attempt, resume))

    result = external_review.main(command + _resume_args(resume), claim_resume=claim_resume,
                                  on_binding_reconcile=record_binding_refusal)
    if result == 0 or (result == external_review.RECONCILE_EXIT
                       and _durable_resume_reconcile(folder, args.pr, args.expect_head, args.attempt, resume)):
        # 只有完成或已有持久阻断才清冷却；暂态取证失败不让队首立即重派。
        _run_state_path(folder, resume.run_id, "dispatched.json").unlink(missing_ok=True)
    return result


def main(argv: list[str] | None = None) -> int:
    argv = list(sys.argv[1:] if argv is None else argv)
    if argv[:1] == ["run-review"]:
        return run_review(argv[1:])
    parser = argparse.ArgumentParser(prog="pilot1742.review_sweep")
    parser.add_argument("--private-key", required=True, type=Path, help="只原样交给审查子进程")
    parser.add_argument("--max-running", type=int, default=2)
    parser.add_argument("--loop", type=float, default=0,
                        help=f"0 只跑一轮；循环时间隔至少 {MIN_LOOP_SECONDS:g} 秒（每轮每个 PR 约 4 次读接口，受 GitHub 核心限额约束）")
    parser.add_argument("--auto-merge", action="store_true",
                        help="旧参数，仅开启只读检查与分类诊断；不合入、不追平")
    args = parser.parse_args(argv)
    if not math.isfinite(args.loop) or not (args.loop == 0 or args.loop >= MIN_LOOP_SECONDS):  # 挡住负数、nan、inf
        parser.error(f"--loop 须为 0 或至少 {MIN_LOOP_SECONDS:g} 秒")
    github = GhCli()
    sweep = Sweep(github, ExternalReview(None, reuse_readback=github.reuse_readback), spawner(args.private_key),
                  max_running=args.max_running,
                  auto_merge=args.auto_merge)
    while True:
        try:
            report(sweep.tick())
        except SourceUnreadable as error:  # 与 ServeRound 一致：本轮已做的动作照常写日志
            report([*error.actions, {"action": "round-skipped", "unreadable": error.source, "reason": str(error)}])
        except Exception:  # 整轮失败（例如列 PR 失败）：记下，下轮重试，不退出
            print(json.dumps({"action": "tick-error", "reason": traceback.format_exc(limit=3)}, ensure_ascii=False),
                  flush=True)
        if args.loop <= 0:
            return 0
        time.sleep(args.loop)


if __name__ == "__main__":
    raise SystemExit(main())
