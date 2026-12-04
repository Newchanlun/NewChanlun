"""#1742 正式审查的自动触发与（可选）合入。常驻入口是 executor serve 的每轮钩子（ServeRound，
`serve --review-sweep [--review-sweep-auto-merge]`）；本模块的 main 只供手动单跑。

每轮 tick 列出指向 main 的开放 PR（max_age 内有活动、非草稿、同仓），逐个隔离处理，单个 PR 的异常不影响其他 PR，
主循环遇到异常也不退出。整轮的输入源（GitHub 开放 PR 列表、本机进程表）读不到时抛 SourceUnreadable，写明是哪个源。

审查（按 head 判定，不按 base；main 前进不会把已审完的同一 head 拉回 pending）：
- 这个 PR 已有审查进程在跑：等待（同一 PR 同时只跑一个，与 head 无关，免得重复派发）；
- 只看本 head 在当前审查契约下最新登记的 run：已发布终态（非 STALE 且有 publication）则完成；
- 最新 run 有结论但没发布（outcome 已存、publication 缺失）：同一 attempt 续跑一次走受管对账与发布，再不成交操作员；
- 最新 run 有登记、无结论、进程已不在（中断）：base 未变则同一 attempt 续跑一次，再不成交操作员；
- 其余（没有当前契约 run、最新 run 为 STALE，或未完成且 base 已变）：派发下一个 attempt，编号不复用旧契约占用的 attempt；
  子进程登记前就退出的同一 attempt 退避 10 分钟再派。
派发先后（launch_order，并发上限内谁先拿名额）：能沿用已发布 PASS 的 head 先，其余按 head 提交的 committer 时间从新到旧，
head 提交早于 48 小时的垫底；只改先后，不改派不派。合入、追平与兜底撤销仍按 PR 号。
限流退避：最近 2 个已完结的审查 run 都有 reviewer 以 failure_code=rate_limited 失败时，30 分钟内不派新审查
（launch、resume-review），每轮记一行 rate-limit-backoff；发布续跑、追平、合入与撤原生 auto-merge 照常。
派发绑定决策时的 head 和 base；续跑另绑定已登记的 run ID。冻结登记时再次核对，不符就不审。
启用合入时，strict 下落后的 PR 通常先追平、再审新 head；有未发布终态则保留原 head。
发起前确认宿主对象库能读取 base、head、共同祖先及冻结补丁所需对象；派发审查前还检查完整快照，续发尚未发布的沿用结论前
还检查历史重验所需对象。缺对象时调用 owner 注入的 sync(number, base, head)，未注入或同步后仍不全则报
needs-source-sync，不占用续跑机会。

合入（--auto-merge，用宿主 gh 凭据；本模块不构造 App 身份，审查身份归 external_review）：不预先挂 auto-merge。
只有同时满足下列条件才合入，用 REST PUT /pulls/{n}/merge 并带 sha=<该 head>，由 GitHub 服务端拒绝 head 不符（409）：
- main 的分支保护 strict 开着，且必需检查同时含 deepagents/review 与 ci-ok，两者都绑定了来源 app（没绑定的谁都能发同名 success）；
- deepagents/review 绑定的是 IDENTITY_CONFIG 配的审查专用 App，且不是执行器 App 5486877（执行器交付时自写
  deepagents/review=success；绑定它时 draft 一标 ready，同一轮刚派出的正式审查还没发 pending 就会被合入）；
  不满足或身份文件缺失、读不了时记 auto-merge-unsafe，本轮不合入；
- 该精确 head 上 deepagents/review、ci-ok、DevSkim 都是 success，且 GitHub 判定可合入（clean/unstable）；
- 本地无在途审查，且该 head 在当前审查契约下最新登记的 run 已发布 PASS；本地发布记录的 ID、head 和绑定描述必须与远端状态一致；
- 该 head 的完整改动清单可判定且不触及人工确认两类（HUMAN_GATED：实盘下单或资金、密钥或凭证）。
两类的出处：用户裁定留痕 https://github.com/Newchanlun/NewChanlun/issues/1742#issuecomment-6719202631
唯一的自动合入路径是本模块带 sha 的 REST 合入：仓库设置 allow_auto_merge 已关（GET /repos/{owner}/{repo} 的
allow_auto_merge=false，2026-11-09 由主控关闭），GitHub 原生 auto-merge 根本挂不上，所以有写权限的人也不能在两轮之间给
触及两类的 PR 挂原生 auto-merge、等检查转绿由 GitHub 自己合入。sweep 每轮读这个设置：为 true 或读不到时本轮一律不合入、
不追平，记 native-auto-merge-enabled，并为已挂或状态不明的 PR 安排撤销，即使它只在等审查或 CI。
合入在代码里默认关；只给 --review-sweep 时只派审。#1915 合入后（main 的合入不设人工批准），部署模板加了
--review-sweep-auto-merge；关掉的方法见 EXECUTOR.md「附带正式审查」。
完整清单：files 接口最多 3000 个且需与 changed_files 相符；否则用本地精确 diff；两者都拿不到报 evidence-insufficient
（下轮重试），不合入，也不升级成人工确认。
触及两类的报 needs-human-confirm，不合入、不追平；这类 PR 上若挂着 GitHub 原生 auto-merge 会撤掉。
证据不全一律按失败关闭（fail closed）：该 PR 的状态、文件清单或检查读不到，main 的必需检查读不到，或处理中出任何异常，
都不合入、不追平，并撤掉它的原生 auto-merge（状态读不到、不知道挂没挂时也撤）——否则一个读失败的敏感 PR
会靠原生 auto-merge 在检查转绿后绕过 HUMAN_GATED。
合入阶段分两段：先把所有 PR 的证据读完、定好动作，再按序执行写（合入、追平、撤 auto-merge）。
合入或追平前非阻塞地先取 PR 锁，再取发布者共用的 head 状态锁；任一锁被占用便跳过该 PR。
持双锁读远端之前和发出写请求之前，均复核控制器及已登记的独立监督进程。ps 读取限时 PS_TIMEOUT_SECONDS。
每个 gh 调用都有 GH_TIMEOUT_SECONDS 上限；超时按输入源读不到处理（SourceUnreadable），整轮作废、下轮重试，
读阶段遇到第一个超时就中止。写前复核超时时，先尽力撤当前 PR 的原生 auto-merge，再由 fail_closed 处理其余未确认的 PR。
写前重读合入门超时还会作废所有活动 PR 的计划分类与挂载快照。任一撤销超时便停下。补对象的 fetch 另有自己的上限。
检查结论绑定发布来源：必需检查只认 main 分支保护为它绑定的 app_id（status 按该 App 的 bot 账号、check run 按
app.id），DevSkim 不是必需检查，只认 GitHub Actions（GATED_APP_IDS）；同名但出自别的 App 的结论一律不算。
分支保护须 strict 与 enforce_admins 都开、两项必需检查都绑定了 app，否则本轮不合入、不追平。
文件清单接口不按 SHA 取，所以读完清单后再读一次 PR。head、目标分支、仓库 ID 或初读的 base SHA 漂移时，
不采用该清单；关闭或转草稿同样处理。持双锁写入前再读实时 PR，目标和可合入状态均须符合计划；合入还须匹配 PASS 的冻结目标。
写操作里合入带 sha、追平带 expected_head_sha，由 GitHub 服务端拒绝 head 不符；撤 auto-merge 的接口不收 SHA，
它只会让 PR 更难合入，任何 head 上撤都安全。
补对象的 fetch 失败（网络、超时、无权限）记 source-unreadable 并写明读不到的源，这个 PR 本轮不派审、不算通过，
也不占队首。读阶段超时发生在任何写之前，本轮一个 PR 也不合入、
不追平；随后对每个本轮没能确认不触及两类、又挂着（或不知道挂没挂）原生 auto-merge 的 PR 尽力撤掉（fail_closed），
撤销本身也超时就停下、下轮再撤。写本身超时记 write-unknown，余下的写不做。本轮中止前已做的动作随异常带出，照常写日志。补对象的 fetch 另有 FETCH_TIMEOUT_SECONDS，
一轮里失败一次后其余 PR 不再 fetch。
追平只给队首（CI 节流：同一时刻只让一个 PR 占一整轮 CI）。队首是按 PR 号排第一个仍可能合入的 PR；冲突（dirty）、本 head
当前契约的终态待对账或无效、绑定 App 的有效审查状态为 failure 或 error、审查卡在要操作员处理的状态（STUCK_REVIEW）、不落后却有合入检查失败、或不落后且三项检查全绿
却仍不可合入（mergeable_state 停在 blocked/unknown 等，例如 main 另有未满足的保护规则）的 PR 不占队首。远端检查全绿
但当前审查契约未通过，且没有在途或排队的新审时，也让出队首。队首落后、且本地没有它的在途审查（活进程或本轮刚派出）
时追平，用 expected_head_sha 绑定 head（服务端 422 拒绝不符）；队首不落后（在等审查或 CI）时，其他落后的 PR 一律不追平。
是否在途以本地进程为准。main 前进时终态可改记 STALE，GitHub 可能停在 pending；本地已发送终态但未完成对账另行阻止追平。
"""
from __future__ import annotations

import argparse
import json
import math
import os
import re
import stat
import subprocess
import sys
import time
import traceback
from collections.abc import Callable
from datetime import datetime, timedelta, timezone
from functools import partial
from itertools import pairwise
from pathlib import Path
from typing import Any, Literal, Protocol

from . import external_review as _external_review
from .domain import parse_run_id
from .external_review import (
    CONTEXT,
    DEFAULT_IDENTITY,
    GIT_CHECK_TIMEOUT_SECONDS,
    IDENTITY_CONFIG,
    MODELS,
    STATE_ROOT,
    EffectPending,
    ExternalReview,
    ReviewTarget,
    _git,
    _positive,
    _read_worker_record,
    _valid_target_contract,
    git_environment,
    head_status,
    parse_positive_int,
)
from .github_app import IdentityError
from .review_round import normalize_graded_round
from .run import supervisor_alive
from .workunit import REPO

Rows = list[tuple[int, int, str, str]]
Spawn = Callable[[int, int, str, Path, str, str | None], int]
Sync = Callable[[int, str, str], None]
GATE = frozenset({"deepagents/review", "ci-ok"})
LAUNCH_BACKOFF_SECONDS = 600
# 限流退避：最近 RATE_LIMIT_RUNS 个已完结的审查 run 都有 reviewer 以 failure_code=rate_limited 失败时，自最后一个完结起
# RATE_LIMIT_BACKOFF_SECONDS 内不派新审查（不派 launch、不续跑 resume-review）；发布续跑、合入、撤 auto-merge 照常。
RATE_LIMIT_RUNS = 2
RATE_LIMIT_BACKOFF_SECONDS = 1800
MIN_LOOP_SECONDS = 180
# 派发先后：head 提交早于这么久的 PR 排在最后（只在没有更新的 PR 等着时才轮到）。
STALE_PUSH = timedelta(hours=48)
MERGE_CHECKS = ("deepagents/review", "ci-ok", "DevSkim")
FILES_CAP = 3000
FETCH_TIMEOUT_SECONDS = 120
# 不在分支保护里、但合入前也要看的检查：只认这里登记的来源 App（DevSkim 由 GitHub Actions 跑）。
GATED_APP_IDS = {"DevSkim": 15368}
# 发 commit status 的 App 在接口里只露出 bot 账号，不露 app_id：按已知 slug 求 bot 账号，并用 GET /apps/{slug}
# 现场核对 id；不在表里的 App 发的 status 一律不算（失败关闭）。
APP_SLUGS = {5486877: "newchanlun-deepagents-1742", 5664795: "newchanlun-review-gate", 15368: "github-actions"}
GH_TIMEOUT_SECONDS = 60
PS_TIMEOUT_SECONDS = 15.0
# 执行器 App：交付时在冻结 head 上自写 deepagents/review=success（作者侧独审，不是正式非作者双审）。
EXECUTOR_APP_ID = DEFAULT_IDENTITY["app_id"]


def configured_review_app(config: Path = IDENTITY_CONFIG) -> int | None:
    """审查专用 App 的 app_id（external_review.IDENTITY_CONFIG，非秘密 JSON）。文件不存在时审查沿用执行器 App，
    读不了或字段不对时不知道是谁：都返回 None，合入按不安全处理。"""
    try:
        app_id = json.loads(config.read_text(encoding="utf-8")).get("app_id")
    except (OSError, ValueError, AttributeError):
        return None
    return app_id if type(app_id) is int and app_id > 0 else None

# 人工确认只剩两类：实盘下单或资金、密钥或凭证。出处：用户 2026-11-07、2026-11-08 的裁定，原话留痕在
#   https://github.com/Newchanlun/NewChanlun/issues/1742#issuecomment-6719202631
# CI 与分支保护配置（workflows、actions、DevSkim 门脚本、基线与误报清单）不再交人工确认。已接受的风险：改 CI 的 PR
# 在自己的合并 ref 上运行自己定义的 ci-ok 与 DevSkim，必需检查的 app 绑定挡不住它把这两项改成恒成功或放宽扫描准入，
# 所以对这类 PR 只剩精确 head 上的双模型非作者独审（deepagents/review）。审查提示词（external_review.PROMPT）是通用
# 审阅提示，没有专门要求拦截放宽必需检查或 DevSkim 基线的改动；原来按内容判基线放宽的检测随 CI 类一起删掉，没有替代。
# 这是接受的风险，不是已实现的缓解：要补，须改审查提示词（会改变 REVIEW_CONTRACT，旧结论不能沿用），不在本模块。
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
STUCK_REVIEW = frozenset({"needs-operator", "needs-reconcile", "needs-source-sync", "source-unreadable", "error"})
# 没有动作的状态，不写日志。review-backoff 由本轮一行 rate-limit-backoff 汇总，不逐个 PR 记。
QUIET = frozenset({"done", "draft", "stale-pr", "review-backoff"})


class EvidenceInsufficient(RuntimeError):
    """证据不足：清单、检查或必需检查读不全。不合入、不追平、撤掉原生 auto-merge，不升级成人工确认；下轮重试。"""


class SourceUnreadable(RuntimeError):
    """整轮的输入源读不到。本轮不派审、不追平、不合入，下轮重试；source 写明是哪个源。"""

    def __init__(self, source: str, error: BaseException):
        super().__init__(f"{source}: {type(error).__name__}: {error}")
        self.source = source
        self.actions: list[dict[str, Any]] = []  # 本轮中止前已经做过的动作，照常写日志
        self.withdrawal_timed_out = False


def human_gated(files: list[str]) -> dict[str, list[str]]:
    """命中人工确认两类的文件，按类别列出；空表示不需要人工确认。"""
    hits: dict[str, list[str]] = {}
    for name in files:
        for category, pattern in HUMAN_GATED.items():
            if pattern.search(name):
                hits.setdefault(category, []).append(name)
    return hits


class GitHubPort(Protocol):
    """读写 GitHub 的端口（宿主 gh 凭据）。写操作只在 --auto-merge 时调用。"""
    def open_pulls(self) -> list[dict[str, Any]]: ...
    def committed_at(self, head: str) -> str: ...
    def pr(self, number: int) -> dict[str, Any]: ...
    def checks(self, head: str, bindings: dict[str, int]) -> dict[str, str]: ...
    def review_status(self, head: str, app_id: int) -> dict[str, Any] | None: ...
    def required_checks(self) -> dict[str, int]: ...
    def allow_auto_merge(self) -> bool: ...
    def pr_files(self, number: int) -> list[dict[str, Any]]: ...
    def merge(self, number: int, head: str) -> None: ...
    def update_branch(self, number: int, head: str) -> None: ...
    def disable_auto_merge(self, number: int) -> None: ...


def _parse_iso_timestamp(value: Any) -> datetime | None:
    if not isinstance(value, str) or "T" not in value:
        return None
    try:
        parsed = datetime.fromisoformat(value.replace("Z", "+00:00"))
        return parsed.astimezone(timezone.utc) if parsed.tzinfo is not None else None
    except (ValueError, OverflowError):
        return None


class GhCli:
    def __init__(self, repository: str = REPO, timeout: float = GH_TIMEOUT_SECONDS):
        self.repository, self.timeout = repository, timeout
        self._bots: dict[int, str | None] = {}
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
                                  timeout=self.timeout).stdout
        except subprocess.TimeoutExpired as error:  # 挂住的 gh 不能拖住 serve：按源读不到处理，整轮作废
            target = next((a for a in args if a.startswith("repos/")), " ".join(args[:2]))
            raise SourceUnreadable(f"github ({target.split('?')[0]}) timed out after {self.timeout:g}s", error) from None

    def _json_lines(self, *args: str) -> list[Any]:
        return [json.loads(line) for line in self._gh(*args).splitlines() if line.strip()]

    def open_pulls(self) -> list[dict[str, Any]]:
        pulls = self._json_lines("api", "--paginate", f"repos/{self.repository}/pulls?state=open&base=main&per_page=100",
                                 "--jq", ".[] | @json")
        return list({pr["number"]: pr for pr in pulls}.values())  # 翻页期间变化可能重复，按号码去重

    def pr(self, number: int) -> dict[str, Any]:
        data = json.loads(self._gh("api", f"repos/{self.repository}/pulls/{number}"))
        base, head = data["base"], data["head"]
        return {"head": head["sha"], "base": base["sha"], "base_ref": base["ref"],
                "base_repo_id": (base.get("repo") or {}).get("id"), "head_repo_id": (head.get("repo") or {}).get("id"),
                "state": data.get("state"), "draft": data.get("draft"), "changed_files": data["changed_files"],
                "mergeable_state": data["mergeable_state"],
                "auto_merge": None if "auto_merge" not in data else data["auto_merge"] is not None}

    def _bot(self, app_id: int) -> str | None:
        """App 发 commit status 时用的 bot 账号；slug 不在表里或 GET /apps/{slug} 的 id 对不上时返回 None。"""
        if app_id not in self._bots:
            slug = APP_SLUGS.get(app_id)
            self._bots[app_id] = (f"{slug}[bot]" if slug is not None
                                  and json.loads(self._gh("api", f"apps/{slug}")).get("id") == app_id else None)
        return self._bots[app_id]

    def _bound_check_runs(self, head: str, bindings: dict[str, int]) -> dict[str, dict[str, Any]]:
        runs = self._json_lines("api", "--paginate", f"repos/{self.repository}/commits/{head}/check-runs?per_page=100",
                                "--jq", ".check_runs[] | @json")
        groups: dict[str, list[dict[str, Any]]] = {}
        for run in runs:
            name = run["name"]
            if name in bindings and (run.get("app") or {}).get("id") == bindings[name]:
                groups.setdefault(name, []).append(run)

        latest = {}
        for name, group in groups.items():
            with_started: list[tuple[datetime, dict[str, Any]]] = []
            without_started: list[dict[str, Any]] = []
            for run in group:
                if (started := _parse_iso_timestamp(run.get("started_at"))) is None:
                    without_started.append(run)
                else:
                    with_started.append((started, run))
            newest = max(with_started, key=lambda item: (item[0], item[1]["id"]), default=None)
            best_started = newest[1] if newest is not None else None
            best_unstarted = max(without_started, key=lambda r: r["id"], default=None)
            # 无法按开始时间排除的在途检查，以及更新 ID 的记录，都不能被旧完成记录覆盖。
            if best_unstarted is not None and (
                    best_started is None or best_unstarted["status"] != "completed"
                    or best_unstarted["id"] > best_started["id"]):
                latest[name] = best_unstarted
            elif best_started is not None:
                latest[name] = best_started
        return latest

    @staticmethod
    def _check_run_state(run: dict[str, Any]) -> str:
        if run["status"] != "completed":
            return "pending"
        return "success" if run["conclusion"] in ("success", "skipped", "neutral") else "failure"

    def checks(self, head: str, bindings: dict[str, int]) -> dict[str, str]:
        """该 head 上每个受绑定检查名的最新结论（success / failure / pending），只认 bindings 给出的来源 App；
        同名但出自别的 App 的 status 或 check run 不算，没有绑定 App 的结论就当没有。"""
        result: dict[str, str] = {}
        statuses = self._json_lines("api", "--paginate", f"repos/{self.repository}/commits/{head}/statuses?per_page=100",
                                    "--jq", ".[] | @json")
        for item in statuses:  # 列表接口新的在前：每个名字只取绑定 App 发的最新一条
            name = item["context"]
            if (name in bindings and name not in result and (bot := self._bot(bindings[name])) is not None
                    and (item.get("creator") or {}).get("login") == bot):
                result[name] = {"success": "success", "pending": "pending"}.get(item["state"], "failure")
        for name, run in self._bound_check_runs(head, bindings).items():
            states = (result.get(name), self._check_run_state(run))
            result[name] = next(state for state in ("failure", "pending", "success") if state in states)
        return result

    def review_status(self, head: str, app_id: int) -> dict[str, Any] | None:
        """失败优先于在途，任一未绿都拦截；双绿时保留带 run 绑定描述的 commit status。"""
        bot = self._bot(app_id)
        if bot is None:
            raise EvidenceInsufficient(f"无法核实审查 App {app_id} 的 Bot 身份，不能确认 {head[:12]} 的审查状态")
        status = None
        statuses = self._json_lines("api", "--paginate", f"repos/{self.repository}/commits/{head}/statuses?per_page=100",
                                    "--jq", ".[] | @json")
        for item in statuses:
            if (item.get("context") == CONTEXT and isinstance(creator := item.get("creator"), dict)
                    and creator.get("login") == bot and creator.get("type") == "Bot" and item.get("sha", head) == head):
                status = {"id": item.get("id"), "sha": head, "state": item.get("state"),
                          "description": item.get("description")}
                break
        run = self._bound_check_runs(head, {CONTEXT: app_id}).get(CONTEXT)
        if run is not None:
            run_state = self._check_run_state(run)
            status_failed = status is not None and status.get("state") not in ("success", "pending")
            if status is None or (run_state != "success" and not status_failed):
                return {"id": run["id"], "sha": head, "state": run_state, "description": "", "source": "check_run"}
        return status

    def required_checks(self) -> dict[str, int]:
        """main 上可信的必需检查及其绑定的来源 app_id。strict（要求 PR 先与 base 追平）或 enforce_admins 关着就
        一个都不算：前者会拿旧 base 上的结论合入，后者让管理员身份（宿主 gh 可能就是）绕过保护。没绑定来源 app
        的检查，任何有 statuses:write 的人都能发一条同名 success，也不算。"""
        rules = json.loads(self._gh("api", f"repos/{self.repository}/branches/main/protection"))
        checks = rules.get("required_status_checks") or {}
        if checks.get("strict") is not True or (rules.get("enforce_admins") or {}).get("enabled") is not True:
            return {}
        return {c["context"]: c["app_id"] for c in checks.get("checks", [])
                if type(c.get("app_id")) is int and c["app_id"] > 0}  # bool 是 int 的子类，排除

    def allow_auto_merge(self) -> bool:
        """仓库设置：是否允许挂 GitHub 原生 auto-merge。只认明确的 false；字段缺失或不是布尔值都按开着算。"""
        value = json.loads(self._gh("api", f"repos/{self.repository}")).get("allow_auto_merge")
        return value is not False

    def pr_files(self, number: int) -> list[dict[str, Any]]:
        return self._json_lines("api", "--paginate", f"repos/{self.repository}/pulls/{number}/files?per_page=100",
                                "--jq", ".[] | {filename, previous_filename, status, changes} | @json")

    def merge(self, number: int, head: str) -> None:
        # REST 文档：sha 是「PR head 必须与之匹配才允许合入」，不符返回 409。
        self._gh("api", "-X", "PUT", f"repos/{self.repository}/pulls/{number}/merge",
                 "-f", f"sha={head}", "-f", "merge_method=merge")

    def update_branch(self, number: int, head: str) -> None:
        # REST 文档：expected_head_sha 与 PR head 不符返回 422。
        self._gh("api", "-X", "PUT", f"repos/{self.repository}/pulls/{number}/update-branch",
                 "-f", f"expected_head_sha={head}")

    def disable_auto_merge(self, number: int) -> None:
        self._gh("pr", "merge", str(number), "-R", self.repository, "--disable-auto")


def _expected_review_args(head: str, base: str | None, run_id: str | None) -> list[str]:
    args = ["--expect-head", head]
    if base is not None:
        args.extend(("--expect-base", base))
    if run_id is not None:
        args.extend(("--expect-run-id", run_id))
    return args


def run_review_command(number: int, attempt: int, head: str, private_key: Path, *,
                       base: str | None = None, run_id: str | None = None) -> list[str]:
    return [sys.executable, "-m", "pilot1742.review_sweep", "run-review", "--pr", str(number),
            "--attempt", str(attempt), *_expected_review_args(head, base, run_id), "--private-key", str(private_key)]


_REVIEWER_COMMANDS = {
    ("pilot1742.external_review", "review-pr"),
    ("pilot1742.external_review", "migrate-stale"),
    ("pilot1742.review_sweep", "run-review"),
}


def _sweep_ps_rows() -> Rows:
    out = subprocess.run(["ps", "-axww", "-o", "pid=,pgid=,stat=,command="],
                         check=True, capture_output=True, text=True, timeout=PS_TIMEOUT_SECONDS).stdout
    rows = []
    for line in out.splitlines():
        parts = line.split(None, 3)
        if len(parts) == 4:
            rows.append((int(parts[0]), int(parts[1]), parts[2], parts[3]))
    return rows


def _reviewer_pr_numbers(command: str) -> set[int]:
    """从展平的审查子命令收集全部 PR 号候选；参数校验由 CLI 负责。"""
    tokens = command.split()
    for index, (module_token, subcommand) in enumerate(pairwise(tokens)):
        attached = re.fullmatch(r"-[A-Za-z]*m(pilot1742\..+)", module_token, re.ASCII)
        module = attached[1] if attached else module_token
        if (module, subcommand) in _REVIEWER_COMMANDS:
            start = index + 2
            break
    else:
        return set()
    # ps 已丢失参数边界。路径可包含引号、-- 或伪选项，逐词扫描才能保留真正的 --pr。
    numbers: set[int] = set()
    for i in range(start, len(tokens)):
        token = tokens[i]
        if token == "--pr" and i + 1 < len(tokens):
            value = tokens[i + 1]
        elif token.startswith("--pr="):
            value = token[5:]
        else:
            continue
        try:
            numbers.add(parse_positive_int(value))
        except ValueError:
            continue
    return numbers


def reviewer_processes(rows: Rows) -> int:
    """活着（非僵尸）的审查进程数：并发上限按进程数算，同一 PR 的多个 attempt/head 各占一个名额（kimi 审 aa117154）。"""
    return sum(1 for _, _, stat, command in rows
               if not stat.startswith("Z") and _reviewer_pr_numbers(command))


def reviewing(rows: Rows) -> set[int]:
    """从活着（非僵尸）的 run-review、review-pr 和 migrate-stale 进程识别在途 PR。"""
    return {number for _, _, stat, command in rows if not stat.startswith("Z")
            for number in _reviewer_pr_numbers(command)}


def _outcome_details_conflict(folder: Path, target: ReviewTarget, outcome: dict, checkout_root: Path) -> bool:
    """中途 STALE 可以追平，但已有的裁决和明细必须自洽。"""
    reused = "reused_from" in outcome
    if reused and _external_review._reuse_dispatch_conflict(outcome, folder, target, checkout_root) is not None:
        return True
    verdict = outcome.get("verdict")
    if verdict not in ("PASS", "BLOCK", "FAILED", "STALE"):
        return True
    effective = verdict
    if "stale_from_verdict" in outcome:
        effective = outcome["stale_from_verdict"]
        if verdict != "STALE" or effective not in ("PASS", "BLOCK", "FAILED"):
            return True
    elif verdict == "STALE":
        effective = None
    state = outcome.get("state")
    state_verdict = _external_review._TERMINAL_VERDICTS.get(state) if isinstance(state, str) else None
    if "state" in outcome and (state_verdict is None or (effective is not None and effective != state_verdict)):
        return True
    check_verdict = effective or state_verdict
    graded = outcome.get("graded_round")
    if graded is None:
        current = _external_review._graded_contract(target)
        return ((check_verdict in ("PASS", "BLOCK") and (current or "graded_round" in outcome))
                or (reused and (current or check_verdict not in (None, "PASS"))))
    if check_verdict not in ("PASS", "BLOCK"):
        return True
    if reused:
        return check_verdict != "PASS" or not _valid_graded_pass_outcome(outcome, folder, target, checkout_root)[0]
    try:
        normalized = normalize_graded_round(graded, check_verdict)
    except ValueError:
        return True
    expected_state = "success" if check_verdict == "PASS" else "failure"
    return not _external_review._saved_round_matches(outcome, check_verdict, expected_state, normalized)


def _run_disposition(folder: Path, target: ReviewTarget, outcome: dict | None,
                     checkout_root: Path) -> Literal["retry", "published", "claimable", "unpublished", "conflict"]:
    """判定最新 run 的本地证据是否允许续跑、重审或跳过。"""
    sent = _external_review._sent_terminal_states(folder)
    if outcome is None:
        return "conflict" if sent else "retry"
    if (not _external_review._matches_registered_outcome(folder, target, outcome)
            or _outcome_details_conflict(folder, target, outcome, checkout_root)):
        return "conflict"
    published = "publication" in outcome
    verdict = outcome["verdict"]
    if verdict == "STALE" and not published and not sent:
        return "retry"
    effective_verdict = outcome.get("stale_from_verdict") if verdict == "STALE" else verdict
    state = outcome.get("state")
    if (not isinstance(state, str) or state not in _external_review._TERMINAL_VERDICTS
            or _external_review._TERMINAL_VERDICTS[state] != effective_verdict
            or any(sent_state != state for sent_state in sent)):
        return "conflict"
    reuse = outcome.get("reused_from")
    description = _external_review._status_description(target, state, reuse["run_id"] if reuse is not None else None)
    journal = _external_review._load_journal_record(folder, f"status-{state}")
    journal_id = (_external_review._publication_id(target, journal.get("result"), state, description)
                  if journal is not None and journal["state"] == "done" else None)
    if published:
        publication_id = _external_review._publication_id(target, outcome["publication"], state, description)
        if publication_id is None or (journal is not None and journal_id != publication_id):
            return "conflict"
        return "claimable" if verdict == "STALE" else "published"
    if journal is not None and journal["state"] != "reconciled_not_applied" and journal_id is None:
        return "conflict"
    if journal_id is not None:
        return "claimable"
    return "conflict" if verdict == "STALE" else "unpublished"


def _has_published_failure(folder: Path, target: ReviewTarget, outcome: dict | None, checkout_root: Path) -> bool:
    """已发送的失败或需要人工对账的裁决阻止追平。"""
    sent = _external_review._sent_terminal_states(folder)
    if "failure" in sent or "error" in sent:
        return True
    if outcome is None:
        return bool(sent)
    if not isinstance(outcome, dict) or not _external_review._matches_registered_outcome(folder, target, outcome):
        return True
    if not sent and "publication" not in outcome:
        return _outcome_details_conflict(folder, target, outcome, checkout_root)
    verdict = outcome.get("verdict")
    effective_verdict = outcome.get("stale_from_verdict") if verdict == "STALE" else verdict
    if effective_verdict != "PASS" or outcome.get("state") != "success":
        return True
    reused_from: str | None = None
    if _external_review._graded_contract(target) or "graded_round" in outcome:
        valid, reused_from = _valid_graded_pass_outcome(outcome, folder, target, checkout_root)
        if not valid:
            return True
    elif "reused_from" in outcome:
        reused = outcome["reused_from"]
        if (_external_review._reuse_dispatch_conflict(outcome, folder, target, checkout_root) is not None
                or not isinstance(reused, dict) or not isinstance(source_id := reused.get("run_id"), str)):
            return True
        reused_from = parse_run_id(source_id)
    description = _external_review._status_description(target, "success", reused_from)
    publication = outcome.get("publication")
    if "publication" in outcome and _external_review._success_publication_id(target, publication, description) is None:
        return True
    success_journal = _external_review._load_journal_record(folder, "status-success")
    if success_journal is None:
        if "success" in sent:
            return True
    elif success_journal["state"] == "pending":
        return True
    elif success_journal["state"] == "done":
        recorded = success_journal.get("result")
        if _external_review._success_publication_id(target, recorded, description) is None or (
                publication is not None
                and not _external_review._matching_success_publication(target, publication, recorded, reused_from)):
            return True
    elif success_journal["state"] == "reconciled_not_applied" and publication is not None:
        return True
    return False


def _valid_graded_pass_outcome(outcome: dict[str, Any], folder: Path, target: ReviewTarget,
                               checkout_root: Path) -> tuple[bool, str | None]:
    """追平和合入共用相同的分级 PASS 证据门。"""
    try:
        graded_round = normalize_graded_round(outcome.get("graded_round"), "PASS")
        if "reused_from" in outcome:
            reused = outcome["reused_from"]
            if (_external_review._reuse_dispatch_conflict(outcome, folder, target, checkout_root) is not None
                    or graded_round["verified"] != {}
                    or not isinstance(reused, dict) or not isinstance(source_id := reused.get("run_id"), str)):
                return False, None
            return True, parse_run_id(source_id)
        return _external_review._saved_round_matches(outcome, "PASS", "success", graded_round), None
    except (OSError, ValueError, KeyError, TypeError, AttributeError, RuntimeError):
        return False, None


def _source_receipt_matches_pass(slot: str, record: dict, review_row: dict, admission: dict) -> bool:
    if (record.get("status") != "completed" or type(record.get("exit_code")) is not int
            or record["exit_code"] != 0 or record.get("turn_completed") is not True
            or record.get("model") != slot or review_row.get("verdict") != "PASS"
            or record.get("session_id") != review_row.get("session_id")
            or record.get("container_id") != review_row.get("container_id")
            or record.get("image_id") != admission.get("image_id")
            or record.get("isolation_contract") != admission.get("isolation_contract")):
        return False
    # result 是发现者自己的输出，PASS 的状态与 validate_review 一样为 completed。
    if (not isinstance(result := record.get("result"), dict) or result.get("status") != "completed"
            or not isinstance(summary := result.get("summary"), str) or summary.splitlines()[:1] != ["VERDICT: PASS"]
            or summary != review_row.get("reason") or not isinstance(findings := result.get("findings"), list)
            or not all(isinstance(finding, str) for finding in findings) or findings != review_row.get("findings")):
        return False
    try:
        return not _external_review.important_candidates(_external_review.parse_finder_findings(slot, "PASS", findings))
    except _external_review.PolicyProtocolError:
        return False


def _has_observed_auto_merge(pr: dict[str, Any], state: dict[str, Any] | None) -> bool:
    return isinstance(pr.get("auto_merge"), dict) or (state is not None and state.get("auto_merge") is not False)


class Sweep:
    def __init__(self, github: GitHubPort, lane: ExternalReview, spawn: Spawn, *,
                 state_root: Path = STATE_ROOT, max_running: int = 2, rows: Callable[[], Rows] = _sweep_ps_rows,
                 sync: Sync | None = None, auto_merge: bool = False, max_age: timedelta = timedelta(hours=24),
                 now: Callable[[], datetime] = lambda: datetime.now(timezone.utc),
                 review_app: Callable[[], int | None] = configured_review_app):
        self.github, self.lane, self.spawn, self.rows, self.sync = github, lane, spawn, rows, sync
        self.review_app = review_app
        self.folder = state_root / "sweep"
        self._sync_failed = False
        self._backoff: dict[str, Any] | None = None
        self.max_running, self.auto_merge, self.max_age, self.now = max_running, auto_merge, max_age, now

    def open_pulls(self) -> list[dict[str, Any]]:
        return self.github.open_pulls()

    def _read_rows(self) -> Rows:
        try:
            return self.rows()
        except SourceUnreadable:
            raise
        except Exception as error:
            raise SourceUnreadable("host process table", error) from error

    def _eligible(self, pr: dict[str, Any]) -> str | None:
        if pr.get("draft"):
            return "draft"
        if (pr["head"].get("repo") or {}).get("id") != pr["base"]["repo"]["id"]:
            return "foreign-head"
        updated = pr.get("updated_at")
        if updated is not None and datetime.fromisoformat(updated.replace("Z", "+00:00")) < self.now() - self.max_age:
            return "stale-pr"
        return None

    def launch_order(self, pulls: list[dict[str, Any]], busy: set[int], *,
                     rows: Rows | None = None) -> list[dict[str, Any]]:
        """审查派发的先后（并发上限内谁先拿到名额）。只改先后，不改每个 PR 派不派、怎么审。
        1. 当前 head 有希望沿用同 patch_id/policy/contract 的已发布 PASS 的（仅筛查，不重验工蜂证据）；
        2. 其余按 head 提交的 committer 时间从新到旧；
        3. head 提交早于 STALE_PUSH（48 小时）或时间读不到的排最后，组内同样从新到旧。
        同组同时间按 PR 号升序。不进活动窗的 PR 本轮跳过，不读接口，排在末尾；已在审的 PR 不探沿用。
        排在后面的不会被饿死：前面的 PR 已完成、在等追平、在退避或要操作员处理时都不占名额，名额空着就轮到它。"""
        rows = self._read_rows() if rows is None else rows

        def key(pr: dict[str, Any]) -> tuple[int, float, int]:
            number = pr["number"]
            if self._eligible(pr):
                return 3, 0.0, number
            try:
                pushed = datetime.fromisoformat(self.github.committed_at(pr["head"]["sha"]).replace("Z", "+00:00"))
            except SourceUnreadable:  # gh 超时：与其他读接口一样整轮作废
                raise
            except Exception:  # 时间读不到只影响先后：按最旧一组排，照样会轮到
                return 2, 0.0, number
            if number not in busy and self.lane.would_reuse({
                    "repository_id": pr["base"]["repo"]["id"], "pr_number": number,
                    "base_repository_id": pr["base"]["repo"]["id"], "base_ref": pr["base"]["ref"],
                    "base_sha": pr["base"]["sha"], "head_repository_id": pr["head"]["repo"]["id"],
                    "head_ref": pr["head"]["ref"], "head_sha": pr["head"]["sha"]}, rows=rows):
                return 0, -pushed.timestamp(), number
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
                info = path.lstat()
            except OSError:
                continue
            if stat.S_ISREG(info.st_mode):
                stamped.append((info.st_mtime, path))
        for mtime, path in sorted(stamped, reverse=True):
            outcome = _read_worker_record(path)
            if (outcome is None or outcome.get("verdict") not in ("PASS", "BLOCK", "FAILED")
                    or not outcome.get("reviews")):
                continue
            limited = any(receipt.get("failure_code") == "rate_limited"
                          for receipt_path in path.parent.glob("*/receipt.json")
                          if (receipt := _read_worker_record(receipt_path)) is not None)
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

    def _resumes(self, target: ReviewTarget) -> Path:
        return self.folder / (f"p{target.pr_number}-{target.head_sha}-{target.base_sha}"
                              f"-a{target.attempt}-{parse_run_id(target.run_id)}.resumes")

    def _resume_consumed(self, target: ReviewTarget) -> bool:
        marker = self._resumes(target)
        if not os.path.lexists(marker):
            return False
        try:
            record = _external_review._read(marker)
        except (OSError, ValueError, IdentityError, RuntimeError):
            return True
        if not _external_review._resume_record_matches(record, target):
            return True
        sync = self.lane._read_source_sync_needed(target)
        return sync is None or sync["at_ns"] < record["at_ns"]

    def _has_commits(self, *shas: str) -> bool:
        try:
            for sha in shas:
                _git(self.lane.source, "cat-file", "-e", f"{sha}^{{commit}}", timeout=GIT_CHECK_TIMEOUT_SECONDS)
        except subprocess.CalledProcessError:
            return False
        return True

    def _has_source_objects(self, base: str, head: str, *, full_snapshot: bool = False) -> bool:
        if not self._has_commits(base, head):
            return False
        source = self.lane.source
        try:
            ancestors = _git(source, "merge-base", "--all", base, head,
                             timeout=GIT_CHECK_TIMEOUT_SECONDS).decode().splitlines()
            if not ancestors:
                return False
            if len(ancestors) == 1:
                _external_review._patch_identity_and_check_blobs(
                    source, ancestors[0], head, timeout=GIT_CHECK_TIMEOUT_SECONDS)
                if full_snapshot:
                    _external_review._check_snapshot_objects(
                        source, base, ancestors[0], head, timeout=GIT_CHECK_TIMEOUT_SECONDS)
        except (subprocess.CalledProcessError, _external_review._SourceObjectsMissing):
            return False
        return True  # 共同祖先不唯一由冻结入口判定，fetch 不能解决歧义。

    def _has_reuse_publish_objects(self, entries: list[tuple[Path, ReviewTarget]], folder: Path,
                                   target: ReviewTarget, outcome: dict) -> bool:
        if any(old.head_sha == target.head_sha and (old_folder != folder or old.run_id != target.run_id)
               for old_folder, old in entries):
            return True  # 同 head 另有登记时，子进程不读历史补丁，直接拒绝沿用。
        reused = outcome.get("reused_from")
        source_id = reused.get("run_id") if isinstance(reused, dict) else None
        source = self.lane.source
        try:
            for old_folder, old in entries:
                if old_folder == folder:
                    continue
                base, head = old.merge_base_sha, old.head_sha
                if not self._has_commits(base, head):
                    return False
                computed = _external_review.patch_identity(source, base, head, timeout=GIT_CHECK_TIMEOUT_SECONDS)
                if old.run_id == source_id or computed == target.patch_id:
                    _external_review._patch_identity_and_check_blobs(source, base, head, timeout=GIT_CHECK_TIMEOUT_SECONDS)
        except (subprocess.CalledProcessError, _external_review._SourceObjectsMissing):
            return False
        return True

    def _ensure_commits(self, number: int, base: str, head: str, *,
                        full_snapshot: bool = False,
                        additional_objects: Callable[[], bool] | None = None) -> tuple[str, dict | None] | None:
        def has_objects() -> bool:
            return (self._has_source_objects(base, head, full_snapshot=full_snapshot)
                    and (additional_objects is None or additional_objects()))

        try:
            if has_objects():
                return None
            if self.sync is None:
                return "needs-source-sync", None
            source = f"git fetch {REPO} main pull/{number}/head"
            if self._sync_failed:  # 一轮里 fetch 失败过就不再试，免得超时逐个累加
                return "source-unreadable", {"unreadable": source, "reason": "本轮 fetch 已失败过，下轮再试"}
            try:
                self.sync(number, base, head)
            except Exception as error:
                self._sync_failed = True
                detail = getattr(error, "stderr", b"") or b""
                detail = detail.decode(errors="replace") if isinstance(detail, bytes) else str(detail)
                return "source-unreadable", {"unreadable": source,
                                             "reason": f"{type(error).__name__}: {detail.strip()[:200] or error}"}
            return None if has_objects() else ("needs-source-sync", None)
        except subprocess.TimeoutExpired:
            return "source-unreadable", {"unreadable": "本地 Git 对象", "reason": "Git 对象检查超时"}

    def _launch(self, number: int, head: str, attempt: int, base: str, run_id: str | None = None) -> int:
        self.folder.mkdir(parents=True, exist_ok=True, mode=0o700)
        return self.spawn(number, attempt, head, self.folder / "logs" / f"p{number}-{head[:12]}-a{attempt}.log",
                          base, run_id)

    def _resume_once(self, target: ReviewTarget, action: str) -> tuple[str, dict | None]:
        if self._resume_consumed(target):
            return ("needs-reconcile" if action == "publish" else "needs-operator"), None
        previous = self.lane._read_source_sync_needed(target)
        started_ns = max(time.time_ns(), previous["at_ns"] + 1 if previous is not None else 0)
        self.lane._clear_source_sync_needed(target.run_id)
        _external_review._save(self._resumes(target), {**_external_review._resume_binding(target),
                                                       "at_ns": started_ns})
        return f"resume-{action}", {"pid": self._launch(target.pr_number, target.head_sha, target.attempt,
                                                       target.base_sha, target.run_id),
                                    "attempt": target.attempt}

    def _unpublished_needs_reconcile(self, target: ReviewTarget, base: str | None) -> bool:
        return (base is not None and target.base_sha != base) or self._resume_consumed(target)

    def decide(self, pr: dict[str, Any], busy: set[int], running: int, behind: bool, *,
               base: str | None = None) -> tuple[str, dict | None]:
        number, head = pr["number"], pr["head"]["sha"]
        if base is None:
            base = pr["base"]["sha"]
        if number in busy:
            return "running", None
        pr_entries = self._registered_pr_runs(number)
        all_targets = [(folder, target) for folder, target in pr_entries if target.head_sha == head]
        try:
            latest = self._latest_current_run(all_targets)
        except EffectPending:
            return "needs-reconcile", None
        latest_target = None
        outcome = None
        if latest is not None:
            folder, latest_target, outcome = latest
            try:
                disposition = _run_disposition(folder, latest_target, outcome, self.lane.checkout_root)
            except (EffectPending, OSError, ValueError, RuntimeError):
                disposition = "conflict"
            if disposition == "conflict":
                return "needs-reconcile", None
            if disposition == "published" and latest_target.base_sha == base:
                return "done", None
            if disposition == "unpublished" or (disposition == "claimable" and latest_target.base_sha == base):
                # 对账不占进程槽；只有同 base、还可续跑的发布才排队。
                if self._unpublished_needs_reconcile(latest_target, base):
                    return "needs-reconcile", None
                if running >= self.max_running:
                    return "queued", None
                # 认领已发终态只冻结当前补丁；未发的沿用结论还要重验历史来源。
                reuse_objects = (partial(self._has_reuse_publish_objects, pr_entries, folder, latest_target, outcome)
                                 if disposition == "unpublished" and outcome is not None and "reused_from" in outcome
                                 else None)
                if (source_problem := self._ensure_commits(number, base, head, additional_objects=reuse_objects)) is not None:
                    return source_problem
                return self._resume_once(latest_target, "publish")
        if running >= self.max_running:
            return "queued", None
        if behind:  # 先追平再审：不审一个合入前必然被替换的 head
            return "behind-awaiting-update", None
        if self._backoff is not None:  # 限流退避：不派新审查（含续跑审查），本轮汇总一行日志
            return "review-backoff", None
        if (source_problem := self._ensure_commits(number, base, head, full_snapshot=True)) is not None:
            return source_problem
        if latest_target is not None and outcome is None and latest_target.base_sha == base:
            return self._resume_once(latest_target, "review")
        attempt = max((target.attempt for _, target in all_targets if target.base_sha == base), default=0) + 1
        # 子进程在登记前就退出（读 PR 失败、App 身份未就绪、controller 不干净）时同一 attempt 会原样再派；
        # 退避一段时间，免得每轮都派一个必死的子进程。
        marker = self.folder / f"p{number}-{head}-{base}-a{attempt}.launched"
        if marker.exists() and time.time() - marker.stat().st_mtime < LAUNCH_BACKOFF_SECONDS:
            return "launch-backoff", None
        self.folder.mkdir(parents=True, exist_ok=True, mode=0o700)
        marker.write_text(str(time.time()))
        return "launch", {"pid": self._launch(number, head, attempt, base), "attempt": attempt}

    def tick(self) -> list[dict[str, Any]]:
        rows = self._read_rows()  # 不知道谁在审就不能派审。
        busy = reviewing(rows)  # 单 PR 去重：已在审的 PR 不再派
        running = reviewer_processes(rows)  # 并发上限：按进程数，不按 PR 数
        # 追平只看本地真实在途（活进程或本轮刚派出），不信 GitHub 上的 pending：审查进行中 main 前进时终态判 Stale，
        # GitHub 上该 head 会一直停在 pending；若以它为准，decide 等追平、合入等审查，两边互等。中断后残留的
        # 无结论 run 审的是旧 base，追平后自然作废，也不挡追平。
        reviewing_now = set(busy)
        try:
            pulls = sorted(self.open_pulls(), key=lambda pr: pr["number"])
        except Exception as error:
            raise SourceUnreadable("github open pulls", error) from error
        self._sync_failed = False
        self._backoff = self.rate_limit_backoff()
        actions: list[dict[str, Any]] = []
        states: dict[int, dict[str, Any]] = {}
        unreadable: set[int] = set()
        review_actions: dict[int, str] = {}
        clean: set[int] = set()       # 本轮已确认不触及两类的 PR
        withdrawn: set[int] = set()   # 本轮已撤掉原生 auto-merge 的 PR
        try:
            for pr in self.launch_order(pulls, busy, rows=rows):  # 合入、追平、兜底撤销仍按 PR 号
                entry: dict[str, Any] = {"pr": pr["number"], "head": pr["head"]["sha"]}
                try:
                    skip = self._eligible(pr)
                    if skip:  # 闲置超过活动窗的 PR 整个跳过：不读接口、不追平（不在闲置分支上压合并提交、触发整套 CI）
                        actions.append({**entry, "action": skip})
                        continue
                    behind = False
                    base = None
                    if self.auto_merge:
                        try:
                            state = states[pr["number"]] = self.github.pr(pr["number"])
                        except SourceUnreadable:
                            raise
                        except Exception:  # 状态读不到：不派审，合入阶段按失败关闭处理（撤原生 auto-merge）
                            unreadable.add(pr["number"])
                            raise
                        behind = state["mergeable_state"] == "behind"
                        base = state["base"]
                    action, record = self.decide(pr, busy, running, behind, base=base)
                    started = action in ("launch", "resume-review", "resume-publish")
                    running += started
                    if started:
                        reviewing_now.add(pr["number"])
                    actions.append({**entry, "action": action, **(record or {})})
                except SourceUnreadable:  # gh 超时：整轮作废
                    raise
                except Exception as error:  # 单个 PR 隔离：记下，继续处理其他 PR
                    action = "error"
                    actions.append({**entry, "action": action, "reason": f"{type(error).__name__}: {error}"})
                review_actions[pr["number"]] = action
            if self._backoff is not None:
                actions.append({**self._backoff,
                                "held": [n for n, a in review_actions.items() if a == "review-backoff"]})
            if self.auto_merge:
                self.merge_actions(pulls, states, reviewing_now, review_actions, unreadable,
                                   rows=rows, out=actions, clean=clean, withdrawn=withdrawn)
        except SourceUnreadable as error:
            # 超时（或整轮输入源读不到）：本轮不再合入、不再追平；凡不能确认不触及两类的 PR 都撤原生 auto-merge，
            # 否则它会在检查转绿后由 GitHub 自己合入、绕过 HUMAN_GATED。已做的动作随异常带出，照常写日志。
            if self.auto_merge and not error.withdrawal_timed_out:
                actions += self.fail_closed(pulls, states, clean, withdrawn)
            error.actions = actions
            raise
        return actions

    def _review_binding_unsafe(self, bound: int) -> str | None:
        """必需检查 deepagents/review 须绑定审查专用 App（IDENTITY_CONFIG 配的那个），且它不是执行器 App。
        绑定执行器 App 时，执行器交付时自写的 success 就能满足必需检查：draft 一标 ready，sweep 可能在同一轮
        刚派出正式审查、还没发 pending 时就合入。"""
        try:
            reviewer = self.review_app()
        except Exception:  # 读不了审查身份：不知道绑定对不对，按不安全处理
            reviewer = None
        if bound == EXECUTOR_APP_ID:
            return f"必需检查 deepagents/review 绑定执行器 App {bound}：执行器交付时自写的 success 会被当成正式审查，不合入"
        if reviewer is None or bound != reviewer:
            return (f"必需检查 deepagents/review 绑定 App {bound}，与审查身份文件配的审查 App {reviewer} 不符"
                    "（或身份文件缺失、读不了），不合入")
        return None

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
            merge_base = _git(self.lane.source, "merge-base", state["base"], state["head"],
                              timeout=GIT_CHECK_TIMEOUT_SECONDS).decode().strip()
            raw = _git(self.lane.source, "diff-tree", "-r", "--name-only", "-z", "--no-renames",
                       merge_base, state["head"], timeout=GIT_CHECK_TIMEOUT_SECONDS)
        except subprocess.TimeoutExpired:
            raise EvidenceInsufficient("文件清单不全，本地 Git 检查超时") from None
        except subprocess.CalledProcessError:
            raise EvidenceInsufficient(f"文件清单不全（接口 {len(entries)} 条，changed_files={state['changed_files']}），"
                                       "本地也缺对象") from None
        return sorted(p for p in raw.decode().split("\0") if p)

    def _registered_pr_runs(self, number: int) -> list[tuple[Path, ReviewTarget]]:
        self.lane._check_run_registrations(number)
        runs = self.lane.state_root / "runs"
        entries = []
        for path in sorted(runs.glob(f"r*-p{number}-*/target.json")):
            target = _external_review._target_from_record(_external_review._read(path))
            if target is None:
                raise ValueError("run 登记与目录不符或登记字段无效")
            if type(target.registered_at_ns) is not int or target.registered_at_ns <= 0:
                raise ValueError("run 登记时间必须是正整数")
            if (target.repository_id != _external_review.REPOSITORY_ID or target.pr_number != number
                    or not _valid_target_contract(target)
                    or path.parent != runs / target.key):
                raise ValueError("run 登记与目录不符或登记字段无效")
            entries.append((path.parent, target))
        return entries

    def _registered_head_runs(self, number: int, head: str) -> list[tuple[Path, ReviewTarget]]:
        return [(folder, target) for folder, target in self._registered_pr_runs(number) if target.head_sha == head]

    def _supervisor_activity(self, number: int, head: str, rows: Rows, *,
                             for_queue: bool = False) -> Literal["none", "live", "blocked"]:
        """区分已退出、仍在运行和证据受损的独立监督进程。"""
        try:
            pr_entries = self._registered_pr_runs(number)
            entries = [(folder, target) for folder, target in pr_entries if target.head_sha == head]
            latest = self._latest_current_run(entries)
        except (EffectPending, OSError, ValueError, KeyError, TypeError, AttributeError, RuntimeError):
            return "blocked"
        latest_folder, latest_target, latest_outcome = latest if latest is not None else (None, None, None)
        source_folder = None
        if latest_outcome is not None and "reused_from" in latest_outcome:
            reused_from = latest_outcome["reused_from"]
            source_id = reused_from.get("run_id") if isinstance(reused_from, dict) else None
            if not isinstance(source_id, str) or not source_id:
                return "blocked"
            try:
                parse_run_id(source_id)
            except ValueError:
                return "blocked"
            sources = [entry for entry in pr_entries if entry[1].run_id == source_id]
            if len(sources) != 1 or sources[0][1].head_sha == head:
                return "blocked"
            source_folder, _ = sources[0]
            entries.extend(sources)
        # 有在途监督的沿用结果不能占队首；普通在途审查仍按原规则排队。
        live: Literal["live", "blocked"] = "blocked" if for_queue and source_folder is not None else "live"
        blocked = False
        live_pids = {pid for pid, _, state, _ in rows if not state.startswith("Z")}
        for folder, target in entries:
            # 进程表上的本 run 监督仍在运行，槽位即使已丢失也不能写。
            folder_prefix = f" --output-dir {folder}/"
            if any(not state.startswith("Z") and folder_prefix in f" {command}" for _, _, state, command in rows):
                return live
            try:
                if any(path.is_symlink() for path in folder.iterdir() if path.name != "effects"):
                    blocked = True
            except (OSError, RuntimeError):
                blocked = True
                continue
            finalized = False
            is_source = folder == source_folder
            outcome_invalid = is_source  # 沿用来源必须有可核对的裁决。
            expected_dispatched: set[str] = set()
            source_reviews: dict[str, dict] = {}
            source_admission: dict = {}
            outcome_path = folder / "outcome.json"
            if os.path.lexists(outcome_path):
                try:
                    outcome = _external_review._read(outcome_path)
                    if is_source:
                        valid = (latest_target is not None and latest_outcome is not None
                                 and self.lane._matches_direct_reuse_source(folder, target, outcome, latest_target)
                                 and _run_disposition(folder, target, outcome, self.lane.checkout_root) == "published"
                                 and _external_review._has_valid_reuse_source_journal(folder, target, outcome)
                                 and _external_review._reused_from_matches_source(
                                     latest_outcome.get("reused_from"), target, outcome,
                                     controller_code_head=latest_target.controller_code_head)
                                 and (not _external_review._graded_contract(latest_target)
                                      or latest_outcome.get("graded_round") == _external_review._reuse_graded_round(outcome))
                                 and isinstance(digests := outcome.get("worker_digests"), dict)
                                 and set(digests) == set(MODELS)
                                 and self.lane._worker_digests(folder, set(MODELS)) == digests)
                        if valid and latest_outcome is not None:
                            source_reviews = {row["model"]: row for row in outcome["reviews"]}
                            source_admission = latest_outcome["reused_from"]["admission"]
                    else:
                        valid = _external_review._matches_registered_outcome(folder, target, outcome)
                    if valid:
                        outcome_invalid = False
                        expected_dispatched = _external_review._expected_dispatched_slots(outcome)
                        if is_source:
                            expected_dispatched.update(MODELS)
                        verdict = outcome.get("verdict")
                        effective_verdict = outcome.get("stale_from_verdict") if verdict == "STALE" else verdict
                        finalized = effective_verdict in ("PASS", "BLOCK", "FAILED")
                    else:
                        outcome_invalid = True
                except (EffectPending, OSError, ValueError, RuntimeError):
                    outcome_invalid = True
            # 已被取代的裁决不再作门，但其派发身份、监督和回执仍须逐个核查。
            blocked |= outcome_invalid and (folder == latest_folder or is_source)
            try:
                slots = dict.fromkeys([*self.lane._reviewers(folder), _external_review._verifier_slot(),
                                       *expected_dispatched])
            except (OSError, RuntimeError):
                blocked = True
                continue
            for slot in slots:
                if Path(slot).name != slot or slot == "..":
                    blocked = True
                    continue
                worker = folder / slot
                if supervisor_alive(worker, rows):
                    return live
                if worker.is_symlink():
                    blocked = True
                    continue
                if slot not in expected_dispatched and not _external_review._worker_dispatched(worker):
                    continue
                pids, _ = _external_review._recorded_supervisor_pids(
                    worker, target, _read_worker_record(worker / "launch.json"),
                )
                if pids is None:
                    blocked = True
                    continue
                receipt_present = os.path.lexists(worker / "receipt.json")
                record = _external_review._read_terminal_receipt(
                    worker, target, require_dispatch_binding=True, rows=rows)
                if (receipt_present or not pids) and record is None:
                    blocked = True
                    continue
                observed_exit = not outcome_invalid and _external_review._host_observed_exit(record)
                # 已结案且回执完整时，旧 PID 单独出现不等于监督仍在运行。
                if (record is None or not finalized) and not observed_exit and live_pids.intersection(pids):
                    return live
                if is_source and (slot not in source_reviews or record is None
                                  or not _source_receipt_matches_pass(slot, record, source_reviews[slot], source_admission)):
                    blocked = True
        return "blocked" if blocked else "none"

    def _pr_review_active(self, number: int, head: str, rows: Rows) -> bool:
        return number in reviewing(rows) or self._supervisor_activity(number, head, rows) != "none"

    @staticmethod
    def _latest_current_run(entries: list[tuple[Path, ReviewTarget]]) -> tuple[Path, ReviewTarget, dict | None] | None:
        current = [entry for entry in entries if _external_review._graded_contract(entry[1])]
        if not current:
            return None
        folder, target = max(current, key=lambda entry: entry[1].registered_at_ns)
        if sum(t.registered_at_ns == target.registered_at_ns for _, t in current) != 1:
            raise ValueError("同 head 存在并列最新登记时间的 run，无法确定最新审查")
        path = folder / "outcome.json"
        try:
            outcome = _external_review._read(path) if os.path.lexists(path) else None
        except (OSError, ValueError, RuntimeError) as error:
            raise EffectPending("最新 run 裁决不可读，须人工对账") from error
        return folder, target, outcome

    def _current_contract_passed(self, number: int, head: str, remote_status: dict[str, Any] | None, *,
                                 live: dict[str, Any] | None = None) -> bool:
        """最新登记的当前契约 run 必须有与远端一致的已发布 PASS；未完结或证据不可读时不回退。"""
        try:
            latest = self._latest_current_run(self._registered_head_runs(number, head))
            if latest is None:
                return False
            folder, target, outcome = latest
            if live is not None and (target.base_ref != live["base_ref"] or target.base_sha != live["base"]
                                     or target.base_repository_id != live["base_repo_id"]
                                     or target.head_repository_id != live["head_repo_id"]):
                return False
            if (_run_disposition(folder, target, outcome, self.lane.checkout_root) != "published"
                    or outcome is None or outcome.get("verdict") != "PASS" or outcome.get("state") != "success"):
                return False
            valid, reused_from = _valid_graded_pass_outcome(outcome, folder, target, self.lane.checkout_root)
            if not valid:
                return False
            pub = outcome.get("publication")
            if not (isinstance(remote_status, dict) and remote_status.get("source") != "check_run"
                    and _external_review._matching_success_publication(target, pub, remote_status, reused_from)):
                return False
            return _external_review._matches_registered_outcome(folder, target, outcome)
        except (EffectPending, OSError, ValueError, KeyError, TypeError, AttributeError, RuntimeError):
            return False

    def _read_pr(self, number: int) -> dict[str, Any]:
        try:
            return self.github.pr(number)
        except SourceUnreadable:
            raise
        except Exception as error:
            raise EvidenceInsufficient(f"复核 head 和 PR 目标失败：{type(error).__name__}: {error}") from None

    @staticmethod
    def _matches_pr_target(pr: dict[str, Any], state: dict[str, Any], base: str) -> bool:
        repo_id = pr["base"]["repo"]["id"]
        return (state.get("head") == pr["head"]["sha"] and state.get("base") == base
                and state.get("base_ref") == pr["base"]["ref"] == "main"
                and state.get("base_repo_id") == repo_id and state.get("head_repo_id") == repo_id
                and state.get("draft") is False)

    def _read_review_status(self, head: str, app_id: int) -> dict[str, Any] | None:
        try:
            return self.github.review_status(head, app_id)
        except (SourceUnreadable, EvidenceInsufficient):
            raise
        except Exception as error:
            raise EvidenceInsufficient(f"读取 {head[:12]} 的审查状态失败：{type(error).__name__}: {error}") from None

    def _read_checks(self, head: str, bindings: dict[str, int]) -> dict[str, str]:
        try:
            return self.github.checks(head, bindings)
        except SourceUnreadable:
            raise
        except Exception as error:
            raise EvidenceInsufficient(f"读取 {head[:12]} 的检查失败：{type(error).__name__}: {error}") from None

    def _can_update_branch(self, number: int, head: str, remote_status: dict[str, Any] | None, *,
                           base: str | None = None) -> bool:
        if remote_status is not None:
            state = remote_status.get("state")
            if state in ("failure", "error") or (state == "pending" and remote_status.get("source") == "check_run"):
                return False
        return self._local_current_run_clear(number, head, base=base, for_update=True)

    def _local_current_run_clear(self, number: int, head: str, *, base: str | None = None,
                                 for_update: bool = False) -> bool:
        """队首与追平均不能跳过当前契约最新 run 的终态或待对账证据。"""
        try:
            latest = self._latest_current_run(self._registered_head_runs(number, head))
            if latest is None:
                return True
            folder, target, outcome = latest
            disposition = _run_disposition(folder, target, outcome, self.lane.checkout_root)
            if disposition == "conflict":
                return False
            if disposition == "unpublished":
                return (not for_update and not self._unpublished_needs_reconcile(target, base)
                        and outcome is not None and outcome.get("verdict") == "PASS")
            if disposition == "claimable" and target.base_sha == base and (for_update or self._resume_consumed(target)):
                return False
            return not _has_published_failure(folder, target, outcome, self.lane.checkout_root)
        except (EffectPending, OSError, ValueError, KeyError, TypeError, AttributeError, RuntimeError):
            return False

    def _plan_one(self, pr: dict[str, Any], state: dict[str, Any], gate_ok: bool, head_free: bool,
                  reviewing_now: bool = False, review_action: str | None = None,
                  bindings: dict[str, int] | None = None, *,
                  supervisor_blocked: bool = False) -> tuple[dict[str, Any], bool, str | None]:
        """只读、不写：返回（动作，是否占队首，要做的写：merge / update / disable / None）。
        只有 head_free（前面没有 PR 占队首）且本 PR 仍可能合入时才可能追平。"""
        number, head = pr["number"], pr["head"]["sha"]
        base = state["base"]
        if not self._matches_pr_target(pr, state, base) or state.get("state") not in (None, "open"):
            return ({"action": "head-moved", "listed": head, "now": state.get("head")}, False,
                    "disable" if state.get("auto_merge") is not False else None)
        files = self.complete_files(number, state)  # 证据不足抛出，由 merge_actions 失败关闭
        # 文件清单接口不按 SHA 取；读完后复核 head 和目标绑定，才采用这份清单。
        again = self._read_pr(number)
        if again.get("auto_merge") is not False:
            state["auto_merge"] = True
        if not self._matches_pr_target(pr, again, base) or again.get("state") not in (None, "open"):
            return ({"action": "head-moved", "classified": head, "now": again.get("head")}, False,
                    "disable" if state.get("auto_merge") is not False else None)
        gated = human_gated(files)
        if gated:
            return ({"action": "needs-human-confirm", "gated": gated}, False,
                    "disable" if state.get("auto_merge") is not False else None)
        checks = self._read_checks(head, bindings or {})
        review = checks.get(CONTEXT)
        app_id = (bindings or {}).get(CONTEXT)
        if state["mergeable_state"] == "behind":
            if not gate_ok:
                return {"action": "behind-waiting", "review": review, "reviewing": reviewing_now,
                        "queue_head": False, "gate": "ci-ok 未设为必需检查"}, False, None
            # 即使 checks 没列出审查状态，也须确认绑定 App 没发过阻止追平的状态。
            if supervisor_blocked or review == "failure" or app_id is None:
                can_update = False
            else:
                remote = self._read_review_status(head, app_id)
                can_update = self._can_update_branch(number, head, remote, base=base)
            candidate = can_update and review_action not in STUCK_REVIEW
            is_head = candidate and head_free
            if is_head and not reviewing_now:  # 本地有在途审查时不追平
                return {"action": "update-branch"}, True, "update"
            return {"action": "behind-waiting", "review": review, "reviewing": reviewing_now,
                    "queue_head": is_head}, candidate, None
        # 不落后时也须对账精确发布回执，不能拿同名检查代替绑定的审查状态。
        all_green = all(checks.get(name) == "success" for name in MERGE_CHECKS)
        candidate = (not supervisor_blocked and state["mergeable_state"] != "dirty" and review_action not in STUCK_REVIEW
                     and not any(checks.get(name) == "failure" for name in MERGE_CHECKS)
                     and (not all_green or state["mergeable_state"] in ("clean", "unstable"))
                     and self._local_current_run_clear(number, head, base=base))
        remote_status = None
        if candidate and app_id is not None:
            remote_status = self._read_review_status(head, app_id)
            if remote_status is not None and remote_status.get("state") in ("failure", "error"):
                candidate = False
        is_head = candidate and head_free
        merge_ready = gate_ok and state["mergeable_state"] in ("clean", "unstable") and all_green
        if (candidate and merge_ready and not reviewing_now and app_id is not None
                and self._current_contract_passed(number, head, remote_status, live=state)):
            return {"action": "merged"}, candidate, "merge"
        review_pending = reviewing_now or review_action in ("queued", "launch", "resume-review", "resume-publish", "running")
        if merge_ready and not review_pending:
            candidate = is_head = False
        review_note = "审查仍在进行" if reviewing_now else "当前审查契约未通过" if merge_ready else None
        return {"action": "waiting", "checks": {name: checks.get(name) for name in MERGE_CHECKS},
                "mergeable_state": state["mergeable_state"], "queue_head": is_head,
                **({"review_contract": review_note} if review_note is not None else {}),
                **({} if gate_ok else {"gate": "ci-ok 未设为必需检查"})}, candidate, None

    def _withdraw(self, number: int, armed: bool) -> dict[str, Any]:
        """已挂或挂载状态不明时撤原生 auto-merge。撤销超时则停止本轮写入，其他失败逐 PR 记录。"""
        if not armed:
            return {}
        try:
            self.github.disable_auto_merge(number)
        except SourceUnreadable as error:
            error.withdrawal_timed_out = True  # 撤销超时后，本轮不能再发任何写请求。
            raise
        except Exception as error:
            return {"auto_merge_withdrawn": False, "withdraw_error": f"{type(error).__name__}: {error}"}
        return {"auto_merge_withdrawn": True}

    def fail_closed(self, pulls: list[dict[str, Any]], states: dict[int, dict[str, Any]], clean: set[int],
                    withdrawn: set[int]) -> list[dict[str, Any]]:
        """超时后撤销活动 PR 的原生 auto-merge。已观测到门禁失守时，其他 PR 的旧分类和未挂载快照不再可信。
        撤销本身也超时就停止本轮写入，下轮重试。"""
        actions: list[dict[str, Any]] = []
        active = [pr for pr in pulls if not self._eligible(pr)]
        native = any(_has_observed_auto_merge(pr, states.get(pr["number"])) for pr in active)
        if native:
            clean.clear()
        for pr in active:
            number = pr["number"]
            if number in clean or number in withdrawn:
                continue
            state = states.get(number)
            armed = native or (
                state.get("auto_merge") is not False if state is not None else pr.get("auto_merge", True) is not None
            )
            if not armed:
                continue
            entry = {"pr": number, "head": pr["head"]["sha"], "action": "fail-closed-withdraw"}
            try:
                actions.append({**entry, **self._withdraw(number, True)})
            except SourceUnreadable as error:
                actions.append({**entry, "auto_merge_withdrawn": False, "withdraw_error": str(error)})
                actions.append({"action": "fail-closed-aborted", "reason": "撤销也超时，余下的下轮再撤"})
                break
        return actions

    def _withdraw_native_peers(self, pulls: list[dict[str, Any]], current: int,
                               states: dict[int, dict[str, Any]], withdrawn: set[int],
                               actions: list[dict[str, Any]]) -> None:
        """仓库设置失去保证后，重读同轮其他活动 PR，含已经撤销过的 PR。"""
        peers = [pr for pr in pulls if pr["number"] != current and not self._eligible(pr)]
        prior_withdrawn = set(withdrawn)
        for index, pr in enumerate(peers):
            number = pr["number"]
            try:
                fresh = self.github.pr(number)
            except SourceUnreadable:
                for pending in peers[index:]:  # 复读中止，尚未复核的 PR 都不能再信旧的 False。
                    pending_num = pending["number"]
                    withdrawn.discard(pending_num)
                    states.setdefault(pending_num, {})["auto_merge"] = True
                raise
            except Exception:
                armed = True
            else:
                armed = (fresh.get("auto_merge") is not False
                         or (number not in prior_withdrawn and _has_observed_auto_merge(pr, states.get(number, {}))))
            if not armed:
                continue
            states.setdefault(number, {})["auto_merge"] = True
            entry = {"pr": number, "head": pr["head"]["sha"], "action": "native-auto-merge-withdraw"}
            try:
                result = self._withdraw(number, True)
            except SourceUnreadable as error:
                actions.append({**entry, "auto_merge_withdrawn": False, "withdraw_error": str(error)})
                raise
            if result.get("auto_merge_withdrawn"):
                withdrawn.add(number)
            else:
                withdrawn.discard(number)
            actions.append({**entry, **result})

    def _read_merge_gate(self) -> tuple[bool, bool, dict[str, int], list[dict[str, Any]], bool]:
        """读取当前写入门、检查绑定、诊断，以及原生 auto-merge 是否开启或无法确认。"""
        actions: list[dict[str, Any]] = []
        evidence_ok = True
        required: dict[str, int] = {}
        try:
            required = self.github.required_checks()
            gate_ok = GATE <= set(required)
        except SourceUnreadable:
            raise
        except Exception as error:  # 不合入、不追平，但照常逐个 PR 判人工确认类并撤原生 auto-merge
            gate_ok = evidence_ok = False
            actions.append({"action": "evidence-insufficient", "reason": f"读取 main 必需检查失败：{error}"})
        # 合入看的每项检查都绑定来源 App：必需检查用分支保护的绑定，其余用 GATED_APP_IDS
        bindings: dict[str, int] = {}
        for name in MERGE_CHECKS:
            app = required.get(name, GATED_APP_IDS.get(name))
            if app is not None:
                bindings[name] = app
        try:
            native = self.github.allow_auto_merge()
        except SourceUnreadable:
            raise
        except Exception as error:
            native, why = True, f"读取仓库设置 allow_auto_merge 失败：{type(error).__name__}: {error}"
        else:
            why = "仓库设置 allow_auto_merge=true：原生 auto-merge 可在两轮之间被挂上，绕过人工确认两类"
        if native:  # 本轮不合入、不追平；撤原生 auto-merge 照常做
            gate_ok = evidence_ok = False
            actions.append({"action": "native-auto-merge-enabled", "reason": why})
        if evidence_ok and not gate_ok:
            actions.append({"action": "auto-merge-unsafe",
                            "reason": f"main 须 strict、enforce_admins 且必需检查含绑定来源 app 的 {sorted(GATE)}，不合入"})
        elif gate_ok:
            unsafe = self._review_binding_unsafe(required[CONTEXT])
            if unsafe:  # 执行器自写的 success 会满足必需检查，正式审查可能还没跑完就合入：本轮不合入
                gate_ok = False
                actions.append({"action": "auto-merge-unsafe", "reason": unsafe})
        return gate_ok, evidence_ok, bindings, actions, native

    def merge_actions(self, pulls: list[dict[str, Any]], states: dict[int, dict[str, Any]],
                      reviewing_now: set[int] | frozenset[int] = frozenset(),
                      review_actions: dict[int, str] | None = None,
                      unreadable: set[int] | frozenset[int] = frozenset(), *,
                      rows: Rows | None = None, out: list[dict[str, Any]] | None = None, clean: set[int] | None = None,
                      withdrawn: set[int] | None = None) -> list[dict[str, Any]]:
        """先为所有 PR 读取证据并计划动作，再按序执行。写前在双锁内复核合入门和审查状态。
        计划或复核读源超时则停止后续写。动作逐条追加到 out，保留超时前已执行的动作。"""
        actions = [] if out is None else out
        rows = self._read_rows() if rows is None else rows
        active_prs = reviewing(rows) | reviewing_now
        clean = set() if clean is None else clean
        withdrawn = set() if withdrawn is None else withdrawn
        review_actions = review_actions or {}

        def native_observation(number: int) -> dict[str, Any]:
            return {"action": "native-auto-merge-enabled", "reason":
                    f"发现 PR #{number} 原生 auto-merge 已挂载或状态不明"}

        pre_native_pr = next((pr for pr in pulls if not self._eligible(pr)
                              and _has_observed_auto_merge(pr, states.get(pr["number"]))), None)
        if pre_native_pr is not None:
            clean.clear()
        try:
            gate_ok, evidence_ok, bindings, gate_actions, native = self._read_merge_gate()
        except SourceUnreadable:
            if pre_native_pr is not None:
                actions.append(native_observation(pre_native_pr["number"]))
            raise
        actions.extend(gate_actions)
        plan_native_pr = None

        def observe_native(pr: dict[str, Any]) -> None:
            nonlocal native, gate_ok, evidence_ok, plan_native_pr
            number = pr["number"]
            if plan_native_pr is not None or not _has_observed_auto_merge(pr, states.get(number)):
                return
            if not native:
                actions.append(native_observation(number))
            native = True
            gate_ok = evidence_ok = False
            clean.clear()
            plan_native_pr = number

        if pre_native_pr is not None:
            observe_native(pre_native_pr)

        plan: list[tuple[dict[str, Any], dict[str, Any], str | None, bool]] = []
        head_free = True
        for pr in pulls:  # 与 tick 同序（PR 号升序）：队首是第一个仍可能合入的 PR
            number, head = pr["number"], pr["head"]["sha"]
            if number in unreadable:  # 状态读不到，不知道挂没挂原生 auto-merge：照撤
                if native:
                    states.setdefault(number, {})["auto_merge"] = True
                plan.append((pr, {"action": "evidence-insufficient", "reason": "读取 PR 状态失败"}, "disable", True))
                continue
            if number not in states:
                continue
            armed = _has_observed_auto_merge(pr, states[number])
            claimed = False
            write: str | None
            try:
                sup_state = self._supervisor_activity(number, head, rows, for_queue=True)
                result, claimed, write = self._plan_one(
                    pr, states[number], gate_ok, head_free and evidence_ok,
                    number in active_prs or sup_state == "live", review_actions.get(number), bindings,
                    supervisor_blocked=sup_state == "blocked")
                observe_native(pr)
                if not native and result["action"] not in ("head-moved", "needs-human-confirm"):
                    clean.add(number)
            except SourceUnreadable:
                observe_native(pr)
                if native:
                    clean.clear()
                    for other in pulls:
                        if not self._eligible(other):
                            states.setdefault(other["number"], {})["auto_merge"] = True
                raise
            except Exception as error:  # 单个 PR 隔离；不明即不合入，并撤原生 auto-merge（失败关闭）
                observe_native(pr)
                if native:
                    states[number]["auto_merge"] = True
                armed = armed or states[number].get("auto_merge") is not False
                kind = "evidence-insufficient" if isinstance(error, EvidenceInsufficient) else "error"
                reason = str(error) if kind == "evidence-insufficient" else f"{type(error).__name__}: {error}"
                result, write = {"action": kind, "reason": reason}, ("disable" if armed else None)
            armed = armed or states[number].get("auto_merge") is not False
            head_free = head_free and not claimed
            plan.append((pr, result, write, armed))
        native_recheck = False
        for pr, result, write, armed in plan:
            number, head = pr["number"], pr["head"]["sha"]
            entry = {"pr": number, "head": head}
            if native:  # 若计划中途失守，先改写已排好的写动作，不能进入合入或追平的双锁。
                if write in ("merge", "update"):
                    result["action"] = "waiting" if write == "merge" else "behind-waiting"
                if result["action"] in ("waiting", "behind-waiting"):
                    result.update(queue_head=False, gate="本轮未能确认 allow_auto_merge=false")
                if write in (None, "merge", "update"):
                    write = "disable" if armed else None
            write_started = False
            try:
                if write in ("merge", "update"):
                    waiting = "waiting" if write == "merge" else "behind-waiting"
                    operation = "合入" if write == "merge" else "追平"
                    if native_recheck:
                        actions.append({**entry, "action": waiting, "queue_head": False,
                                        "gate": "本轮未能确认 allow_auto_merge=false"})
                        continue
                    try:
                        with self.lane._pr_lock(number, blocking=False):
                            with head_status(self.lane.state_root / "status-locks", _external_review.REPOSITORY_ID, head):
                                result = {"action": waiting, "queue_head": False,
                                          "review_contract": f"{operation}前复核发现新审查或状态变更"}
                                if not self._pr_review_active(number, head, self._read_rows()):
                                    try:
                                        latest_ok, latest_evidence, latest_bindings, latest_actions, latest_native = (
                                            self._read_merge_gate()
                                        )
                                    except SourceUnreadable:
                                        # 门禁超时后，计划阶段的分类和未挂载快照均不再可信。
                                        clean.clear()
                                        for other in pulls:
                                            other_num = other["number"]
                                            if not self._eligible(other):
                                                withdrawn.discard(other_num)
                                                states.setdefault(other_num, {})["auto_merge"] = True
                                        raise
                                    if latest_native:
                                        native_recheck = True
                                        clean.clear()
                                        actions.extend(latest_actions)
                                        states[number]["auto_merge"] = True
                                    if not latest_evidence:
                                        armed = True  # 复核无法确认计划后是否挂上了原生 auto-merge。
                                        raise EvidenceInsufficient("；".join(action["reason"] for action in latest_actions))
                                    latest_app = latest_bindings.get(CONTEXT)
                                    if not latest_ok or latest_app is None:
                                        result["gate"] = (latest_actions[0]["reason"] if latest_actions
                                                          else "缺少审查 App 绑定")
                                    else:
                                        latest_checks = self._read_checks(head, latest_bindings)
                                        latest_remote = self._read_review_status(head, latest_app)
                                        try:
                                            live = self._read_pr(number)
                                        except EvidenceInsufficient:
                                            clean.discard(number)
                                            armed = states[number]["auto_merge"] = True
                                            raise
                                        if live.get("auto_merge") is not False:
                                            native_recheck = True
                                            clean.clear()
                                            armed = states[number]["auto_merge"] = True
                                            reason = f"{operation}前复核发现 PR #{number} 原生 auto-merge 已挂载或状态不明"
                                            actions.append({"action": "native-auto-merge-enabled", "reason": reason})
                                            raise EvidenceInsufficient(reason)
                                        allowed_mergeable = ("clean", "unstable") if write == "merge" else ("behind",)
                                        if (not self._matches_pr_target(pr, live, states[number]["base"])
                                                or live.get("state", "open") != "open"
                                                or live.get("mergeable_state") not in allowed_mergeable):
                                            clean.discard(number)
                                            raise EvidenceInsufficient(f"{operation}前 PR 目标或可合入状态已变化")
                                        if write == "merge":
                                            ready = (all(latest_checks.get(name) == "success" for name in MERGE_CHECKS)
                                                     and self._current_contract_passed(number, head, latest_remote,
                                                                                       live=live))
                                        else:
                                            ready = (latest_checks.get(CONTEXT) != "failure"
                                                     and self._can_update_branch(number, head, latest_remote,
                                                                                 base=live["base"]))
                                        if ready and not self._pr_review_active(number, head, self._read_rows()):
                                            write_started = True
                                            if write == "merge":
                                                self.github.merge(number, head)
                                                result = {"action": "merged"}
                                            else:
                                                self.github.update_branch(number, head)
                                                result = {"action": "update-branch"}
                    except EffectPending:
                        if write_started:
                            raise
                        result = {"action": waiting, "review_contract": "PR 登记锁或 head 状态锁正被占用"}
                elif write == "disable" and number not in withdrawn:
                    write_started = True
                    result = {**result, **self._withdraw(number, True)}
                    if result.get("auto_merge_withdrawn"):
                        withdrawn.add(number)
            except SourceUnreadable as error:
                # 复核读超时时还未发写请求；写请求超时则结果不明。两种情况都停止后续写。
                timeout = {"action": "write-unknown", "write": write} if write_started else {"action": "evidence-insufficient"}
                record = {**entry, **timeout, "reason": str(error)}
                if write != "disable":
                    clean.discard(number)
                    try:
                        record.update(self._withdraw(number, True))
                        if record.get("auto_merge_withdrawn"):
                            withdrawn.add(number)
                    except SourceUnreadable as withdraw_timeout:
                        error.withdrawal_timed_out = True
                        record.update(auto_merge_withdrawn=False, withdraw_error=str(withdraw_timeout))
                actions.append(record)
                raise
            except Exception as error:  # 写失败：不明即撤原生 auto-merge
                result = ({"action": "evidence-insufficient", "reason": str(error)} if isinstance(error, EvidenceInsufficient)
                          else {"action": "error", "reason": f"{type(error).__name__}: {error}"})
                if write != "disable":
                    try:
                        result.update(self._withdraw(number, armed))
                        if result.get("auto_merge_withdrawn"):
                            withdrawn.add(number)
                    except SourceUnreadable as timeout:  # 撤销也超时：这一行先记下再整轮作废
                        actions.append({**entry, **result, "auto_merge_withdrawn": False,
                                        "withdraw_error": str(timeout)})
                        raise
            actions.append({**entry, **result})
            if number == plan_native_pr or (native_recheck and write in ("merge", "update")):
                self._withdraw_native_peers(pulls, number, states, withdrawn, actions)
        return actions


def report(actions: list[dict[str, Any]], prefix: str = "") -> None:
    """每个动作一行 JSON；没有动作的状态（QUIET）不写。"""
    for action in actions:
        if action.get("action") not in QUIET:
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


def fetch_command(source: Path, url: str, number: int, *, refetch: bool = False) -> list[str]:
    # 先清空再只挂 gh 自己的凭据助手：与 sweep 其余 GitHub 读写同一份宿主 gh 登录。仓库私有时也能取；
    # 本进程不读、不打印 token（由 gh 直接交给 git），也不引入新的密钥。
    return ["git", "-c", "core.hooksPath=/dev/null", *FETCH_CREDENTIAL, "-C", str(source), "fetch",
            *(["--refetch"] if refetch else []), "--no-tags", "--quiet", url, "main", f"pull/{number}/head"]


def fetch_environment() -> dict[str, str]:
    """external_review 的 git 环境（关全局/系统配置、不弹终端提示），外加 gh 找到自己登录状态所需的 HOME 与 GH_CONFIG_DIR。"""
    env = git_environment()
    env.update({k: os.environ[k] for k in ("HOME", "GH_CONFIG_DIR") if k in os.environ})
    return env


def fetcher(source: Path, url: str = f"https://github.com/{REPO}.git") -> Sync:
    """sweep 的 sync：把 main 与 PR head 取进宿主对象库，只写 FETCH_HEAD，不动 HEAD、分支与工作区（controller
    身份不变）。提交已在本地则跳过协商补齐对象。认证走宿主 gh 凭据助手；失败由 decide 记 source-unreadable。"""
    def sync(number: int, base: str, head: str) -> None:
        refetch = True
        try:
            for sha in (base, head):
                _external_review._git(source, "cat-file", "-e", f"{sha}^{{commit}}",
                                      timeout=GIT_CHECK_TIMEOUT_SECONDS)
        except subprocess.CalledProcessError:
            refetch = False
        # 提交已在本地却仍缺对象时，协商式 fetch 会把它们当成完整历史。
        subprocess.run(fetch_command(source, url, number, refetch=refetch), env=fetch_environment(),
                       check=True, capture_output=True, timeout=FETCH_TIMEOUT_SECONDS)
    return sync


def serve_round(private_key: Path, *, auto_merge: bool = False, max_running: int = 1) -> ServeRound:
    """executor serve 用的钩子。max_running 默认 1：HOST 上同时在跑的审查不超过它，操作员手动起的 review-pr 也算
    （reviewing）。同一 PR 有活进程就不再派（decide 的 running）；各审查子进程照常各自过空间与额度准入。
    风险：两道准入都按单个 run 算，不是总量。空间准入只看本 run 的快照，不给同时在跑、还没铺开快照的 run 预留；
    额度准入只统计已结束 run 的回执。上限 N 时最多 N 个 run（每个 2 个模型）同时铺快照、同时耗额度，
    可能集体超占外盘或超出每日上限。调高 N 前先查外盘剩余空间（df -h /Volumes/AgentStorage）。"""
    lane = ExternalReview(None)
    return ServeRound(Sweep(GhCli(), lane, spawner(private_key), max_running=max_running, auto_merge=auto_merge,
                            sync=fetcher(lane.source)))


def spawner(private_key: Path) -> Spawn:
    def spawn(number: int, attempt: int, head: str, log: Path, base: str, run_id: str | None) -> int:
        log.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
        with open(log, "ab", opener=lambda p, f: os.open(p, f, 0o600)) as out:
            command = run_review_command(number, attempt, head, private_key, base=base, run_id=run_id)
            return subprocess.Popen(command, stdin=subprocess.DEVNULL,
                                    stdout=out, stderr=out, start_new_session=True,
                                    cwd=Path(__file__).resolve().parents[1]).pid
    return spawn


def run_review(argv: list[str], github: GitHubPort | None = None) -> int:
    """子进程先复核 head 和 base，再把冻结条件交给登记入口。"""
    parser = argparse.ArgumentParser(prog="pilot1742.review_sweep run-review")
    parser.add_argument("--pr", required=True, type=_positive)
    parser.add_argument("--attempt", required=True, type=_positive)
    parser.add_argument("--expect-head", required=True)
    parser.add_argument("--expect-base")
    parser.add_argument("--expect-run-id")
    parser.add_argument("--private-key", required=True, type=Path)
    args = parser.parse_args(argv)
    live = (github or GhCli()).pr(args.pr)
    if live["head"] != args.expect_head:
        print(json.dumps({"pr": args.pr, "action": "head-moved-not-reviewed", "expected": args.expect_head}))
        return 3
    if args.expect_base is not None and live["base"] != args.expect_base:
        print(json.dumps({"pr": args.pr, "action": "base-moved-not-reviewed", "expected": args.expect_base}))
        return 3
    from . import external_review
    return external_review.main(["review-pr", "--pr", str(args.pr), "--attempt", str(args.attempt),
                                 "--private-key", str(args.private_key),
                                 *_expected_review_args(args.expect_head, args.expect_base, args.expect_run_id)])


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
                        help="默认关。用宿主 gh 凭据追平队首与合入（须 ci-ok 为必需检查；人工确认两类除外）")
    args = parser.parse_args(argv)
    if not math.isfinite(args.loop) or not (args.loop == 0 or args.loop >= MIN_LOOP_SECONDS):  # 挡住负数、nan、inf
        parser.error(f"--loop 须为 0 或至少 {MIN_LOOP_SECONDS:g} 秒")
    sweep = Sweep(GhCli(), ExternalReview(None), spawner(args.private_key), max_running=args.max_running,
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
