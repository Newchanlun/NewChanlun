"""#1742 正式审查的自动触发与（可选）合入。常驻入口是 executor serve 的每轮钩子（ServeRound，
`serve --review-sweep [--review-sweep-auto-merge]`）；本模块的 main 只供手动单跑。

每轮 tick 列出指向 main 的开放 PR（max_age 内有活动、非草稿、同仓才派审/追平/合入；超出活动窗、草稿或跨仓的开放 PR
若挂着原生 auto-merge 仍照常撤销），逐个隔离处理，单个 PR 的异常不影响其他 PR，
主循环遇到异常也不退出。整轮的输入源（GitHub 开放 PR 列表、本机进程表）读不到时抛 SourceUnreadable，写明是哪个源。

审查（按冻结补丁判定：main 向无关分支前进导致 PR 落后时不重审旧 head，先追平再审新 head；若 main 推进至同 head 的新祖先使 merge-base 变化，则旧基线 PASS 不再放行，需按新基线重审）：
- 这个 PR 已有审查进程在跑：等待（同一 PR 同时只跑一个，与 head 无关，免得重复派发）；
- 本 head 上最新登记的 run 为当前合同已发布终态（且 PASS 的 merge-base 与当前 base..head 一致），或旧合同已发布非 PASS 终态：完成（旧合同已发布 PASS 或基线 merge-base 变更的 PASS 不放行，保留旧证据并为当前合同/基线派新 attempt）；
- 本 head 上有结论但没发布（outcome 已存、publication 缺失）：同一 attempt 续跑一次走受管对账与发布，再不成交操作员；
- 本 head 上有登记、无结论、进程已不在（中断）：同一 attempt 续跑一次，再不成交操作员；
- 其余（没有 run，或本 head 上只有 STALE）：派发下一个 attempt；子进程登记前就退出的同一 attempt 退避 10 分钟再派。
派发先后（launch_order，并发上限内谁先拿名额）：能沿用已发布 PASS 的 head 先，其余按 head 提交的 committer 时间从新到旧，
head 提交早于 48 小时的垫底；只改先后，不改派不派。合入、追平与兜底撤销仍按 PR 号。
限流退避：最近 2 个已完结的审查 run 都有 reviewer 以 failure_code=rate_limited 失败时，30 分钟内不派新审查
（launch、resume-review），每轮记一行 rate-limit-backoff；发布续跑、追平、合入与撤原生 auto-merge 照常。
派发的子进程绑定决策时的 head：先核对 PR 仍是这个 head，不是就不审（run-review --expect-head）。
启用合入时，strict 下落后的 PR 先追平、再审新 head（不审一个合入前必然被替换的 head）。
发起前 base、head 提交须已在宿主对象库（EXTERNAL-REVIEW.md：入口和 reviewer 都不 fetch）；缺失时调用 owner 注入的
sync(number, base, head)，未注入报 needs-source-sync。

合入（--auto-merge，用宿主 gh 凭据；本模块不构造 App 身份，审查身份归 external_review）：不预先挂 auto-merge。
只有同时满足下列条件才合入，用 REST PUT /pulls/{n}/merge 并带 sha=<该 head>，由 GitHub 服务端拒绝 head 不符（409）。
已接受的平台边界：GitHub REST PUT /pulls/{n}/merge（及 GraphQL mergePullRequest）仅支持服务端绑定 head SHA，
没有 expected_base 参数；第二阶段在完成检查复核之后、发出合入请求之前再次实时核对目标仓库/分支/base/head/开放非草稿态，
将改投窗口压缩至最后一次 HTTP 请求（与下方 CI 边界同属 GitHub 平台边界，不伪称原子绑定 base）：
- main 的分支保护 strict 开着，且必需检查同时含 deepagents/review/v3、ci-ok 与 DevSkim，三者都绑定了来源 app（ci-ok 与 DevSkim 须为 GitHub Actions 15368；没绑定的谁都能发同名 success）；
- deepagents/review/v3 绑定的是 IDENTITY_CONFIG 配的审查专用 App，且不是执行器 App 5486877（执行器交付时自写
  deepagents/review=success，不满足正式三审必需检查；绑定执行器 App 时将失去来源隔离）；
  不满足或身份文件缺失、读不了时记 auto-merge-unsafe，本轮不合入；
- 该精确 head 上 deepagents/review/v3、ci-ok、DevSkim 都是 success，且 GitHub 判定可合入（clean/unstable）；
- 该 head 的完整改动清单可判定且不触及人工确认两类（HUMAN_GATED：实盘下单或资金、密钥或凭证）。
两类的出处：用户裁定留痕 https://github.com/Newchanlun/NewChanlun/issues/1742#issuecomment-6719202631
唯一的自动合入路径是本模块带 sha 的 REST 合入：仓库设置 allow_auto_merge 已关（GET /repos/{owner}/{repo} 的
allow_auto_merge=false，2026-11-09 由主控关闭），GitHub 原生 auto-merge 根本挂不上，所以有写权限的人也不能在两轮之间给
触及两类的 PR 挂原生 auto-merge、等检查转绿由 GitHub 自己合入。sweep 无论是否开启 --auto-merge，每轮在派审前都先读
这个设置及各 PR 的 auto_merge 状态：仓库允许（或读不到）allow_auto_merge 时本轮一律不派审、不续发、不合入、不追平，记
native-auto-merge-enabled；对挂着（或未知是否挂着）原生 auto-merge 的 PR 同样暂不派审或续发（开启 --auto-merge 时先撤销），
凡本轮不会由 sweep 立即带 sha 合入、却观测到挂着（或未知是否挂着）原生 auto-merge 的开放 PR（含活动窗外、
draft、跨仓）均撤销其原生 auto-merge（不以正式审查是否通过为条件），防止绕过 DevSkim 或人工确认门禁。本机观测到仍有该 PR
的在途审查进程时同样不合入。
合入在代码里默认关；只给 --review-sweep 时只派审。#1915 合入后（main 的合入不设人工批准），部署模板加了
--review-sweep-auto-merge；关掉的方法见 EXECUTOR.md「附带正式审查」。
完整清单：files 接口最多 3000 个且需与 changed_files 相符；否则用本地精确 diff；两者都拿不到报 evidence-insufficient
（下轮重试），不合入，也不升级成人工确认。
触及两类的报 needs-human-confirm，不合入、不追平；这类 PR 上若挂着 GitHub 原生 auto-merge 会撤掉。
证据不全一律按失败关闭（fail closed）：该 PR 的状态、文件清单或检查读不到，main 的必需检查读不到，或处理中出任何异常，
都不合入、不追平，并撤掉它的原生 auto-merge（状态读不到、不知道挂没挂时也撤）——否则一个读失败的敏感 PR
会靠原生 auto-merge 在检查转绿后绕过 HUMAN_GATED。
合入阶段分两段：先把所有 PR 的证据读完、定好动作，再按序执行写（合入、追平、撤 auto-merge）。
每个 gh 调用都有 GH_TIMEOUT_SECONDS 上限；超时按输入源读不到处理（SourceUnreadable），整轮作废、下轮重试，
读阶段最多卡一个超时；之后 fail_closed 撤 auto-merge 时最多再卡一个，补对象的 fetch 另有自己的上限，
所以一轮的耗时有界，不会无限期拖住 executor serve 的派票循环。
检查结论绑定发布来源：三项必需检查（deepagents/review/v3、ci-ok、DevSkim）均只认 main 分支保护为它绑定的 app_id（status 按该
App 的 bot 账号、check run 按 app.id）；同名但出自别的 App 的结论一律不算。
分支保护须 strict 与 enforce_admins 都开、三项必需检查都绑定了预期来源 app，否则本轮不合入、不追平。
分类绑定到读到的那个 head SHA、base SHA 与目标分支 main：文件清单接口不按 SHA 取，所以读完清单后再读一次 PR，head、base、
base_ref=main、base_repo、state=open 与非 draft 未变才算数；开放 PR 列表、实时状态与复核三者有任何不一致都报 head-moved /
target-moved，不合入、不追平，并撤掉原生 auto-merge（新 head、新 base 或新目标没分类过）。写阶段在合入前持续持有单 PR 在途
排他锁、PR 锁与 (repo, head) 状态锁，并在发合入请求前再次实时读取 PR 确认 state=open、非 draft、base_ref=main、base_repo、
base、head 与 mergeable_state 未漂移；追平（update-branch）前同样实时复核目标与状态未漂移。
写操作里合入带 sha、追平带 expected_head_sha，由 GitHub 服务端拒绝 head 不符，且三项必需检查均由 main 分支保护服务端原子校验；
GitHub REST `PUT /pulls/{n}/merge`（及 GraphQL `mergePullRequest`）不提供服务端 `base` 断言参数，最后一次实时读取与写请求之间的
亚秒级窗口为 GitHub API 边界，其他需防误合的分支须由自身分支保护/规则集把关。撤 auto-merge 的接口不收 SHA，它只会让 PR 更难合入，任何 head 上撤都安全。
补对象的 fetch 失败（网络、超时、无权限）记 source-unreadable 并写明读不到的源，这个 PR 本轮不派审、不算通过，
也不占队首。读阶段超时发生在任何写之前，本轮一个 PR 也不合入、
不追平；随后对每个本轮未成功合入且未撤销、又挂着（或不知道挂没挂）原生 auto-merge 的开放 PR（含活动窗外、draft、跨仓）尽力撤掉（fail_closed），
撤销本身也超时就停下、下轮再撤。写本身超时记 write-unknown，余下的写不做。本轮中止前已做的动作随异常带出，照常写日志。补对象的 fetch 另有 FETCH_TIMEOUT_SECONDS，
一轮里失败一次后其余 PR 不再 fetch。
追平只给队首（CI 节流：同一时刻只让一个 PR 占一整轮 CI）。队首是按 PR 号排第一个仍可能合入的 PR；冲突（dirty）、本 head
已有失败的独审结论、审查卡在要操作员处理的状态（STUCK_REVIEW）、不落后却有合入检查失败、或不落后且三项检查全绿
却仍不可合入（mergeable_state 停在 blocked/unknown 等，例如 main 另有未满足的保护规则）的 PR 不占队首，免得一个卡住的
PR 挡住整列。队首落后、且本地没有它的在途审查（活进程或本轮刚派出）时追平，用 expected_head_sha 绑定 head（服务端 422
拒绝不符）；队首不落后（在等审查或 CI）时，其他落后的 PR 一律不追平。在途与否以本地为准，不看 GitHub 上的 pending：
审查进行中 main 前进时终态判 Stale，GitHub 上会一直停在 pending，以它为准会让追平与重审互等。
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
from collections.abc import Callable
from contextlib import ExitStack
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any, Protocol

from .external_review import (
    CONTEXT as REVIEW_CONTEXT,
)
from .external_review import (
    DEFAULT_IDENTITY,
    IDENTITY_CONFIG,
    POLICY,
    REVIEW_CONTRACT,
    STATE_ROOT,
    EffectPending,
    ExternalReview,
    _git,
    _positive,
    git_environment,
    latest_registered,
)
from .run import _ps_rows
from .workunit import REPO

Rows = list[tuple[int, int, str, str]]
Spawn = Callable[[int, int, str, Path], int]
Sync = Callable[[int, str, str], None]
GATE = frozenset({REVIEW_CONTEXT, "ci-ok", "DevSkim"})
LAUNCH_BACKOFF_SECONDS = 600
# 限流退避：最近 RATE_LIMIT_RUNS 个已完结的审查 run 都有 reviewer 以 failure_code=rate_limited 失败时，自最后一个完结起
# RATE_LIMIT_BACKOFF_SECONDS 内不派新审查（不派 launch、不续跑 resume-review）；发布续跑、合入、撤 auto-merge 照常。
RATE_LIMIT_RUNS = 2
RATE_LIMIT_BACKOFF_SECONDS = 1800
MIN_LOOP_SECONDS = 180
# 派发先后：head 提交早于这么久的 PR 排在最后（只在没有更新的 PR 等着时才轮到）。
STALE_PUSH = timedelta(hours=48)
MERGE_CHECKS = (REVIEW_CONTEXT, "ci-ok", "DevSkim")
FILES_CAP = 3000
FETCH_TIMEOUT_SECONDS = 120
GITHUB_ACTIONS_APP_ID = 15368
# 三项检查均在分支保护 GATE 内；当必需检查暂缺或读失败时仍按此表核对来源 App（DevSkim 由 GitHub Actions 跑）。
GATED_APP_IDS = {"DevSkim": GITHUB_ACTIONS_APP_ID}
# 发 commit status 的 App 在接口里只露出 bot 账号，不露 app_id：按已知 slug 求 bot 账号，并用 GET /apps/{slug}
# 现场核对 id；不在表里的 App 发的 status 一律不算（失败关闭）。
APP_SLUGS = {5486877: "newchanlun-deepagents-1742", 5664795: "newchanlun-review-gate", 15368: "github-actions"}
GH_TIMEOUT_SECONDS = 60
# 执行器 App：交付时在冻结 head 上自写 deepagents/review=success（作者侧交付状态，不是正式非作者三审）。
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
# 所以对这类 PR 只剩精确 head 上的三模型非作者独审（deepagents/review/v3）。审查提示词（external_review.PROMPT）是通用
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
    def review_description(self, head: str) -> str | None: ...
    def required_checks(self) -> dict[str, int]: ...
    def allow_auto_merge(self) -> bool: ...
    def pr_files(self, number: int) -> list[dict[str, Any]]: ...
    def merge(self, number: int, head: str) -> None: ...
    def update_branch(self, number: int, head: str) -> None: ...
    def disable_auto_merge(self, number: int) -> None: ...


class GhCli:
    def __init__(self, repository: str = REPO, timeout: float = GH_TIMEOUT_SECONDS):
        self.repository, self.timeout = repository, timeout
        self._bots: dict[int, str | None] = {}
        self._committed: dict[str, str] = {}
        self._review_descriptions: dict[str, str] = {}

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
        return {"head": data["head"]["sha"], "base": data["base"]["sha"],
                "base_ref": data["base"]["ref"],
                "base_repo": (data["base"].get("repo") or {}).get("full_name"),
                "state": data.get("state"),
                "draft": bool(data.get("draft")),
                "changed_files": data["changed_files"],
                "mergeable_state": data["mergeable_state"], "auto_merge": data["auto_merge"] is not None}

    def _bot(self, app_id: int) -> str | None:
        """App 发 commit status 时用的 bot 账号；slug 不在表里或 GET /apps/{slug} 的 id 对不上时返回 None。"""
        if app_id not in self._bots:
            slug = APP_SLUGS.get(app_id)
            self._bots[app_id] = (f"{slug}[bot]" if slug is not None
                                  and json.loads(self._gh("api", f"apps/{slug}")).get("id") == app_id else None)
        return self._bots[app_id]

    def checks(self, head: str, bindings: dict[str, int]) -> dict[str, str]:
        """该 head 上每个受绑定检查名的最新结论（success / failure / pending），只认 bindings 给出的来源 App；
        同名但出自别的 App 的 status 或 check run 不算，没有绑定 App 的结论就当没有。"""
        result: dict[str, str] = {}
        self._review_descriptions.pop(head, None)
        statuses = self._json_lines("api", "--paginate", f"repos/{self.repository}/commits/{head}/statuses?per_page=100",
                                    "--jq", ".[] | @json")
        for item in statuses:  # 列表接口新的在前：每个名字只取绑定 App 发的最新一条
            name = item["context"]
            if name in bindings and name not in result and \
                    (item.get("creator") or {}).get("login") == self._bot(bindings[name]):
                result[name] = {"success": "success", "pending": "pending"}.get(item["state"], "failure")
                if name == REVIEW_CONTEXT:
                    self._review_descriptions[head] = str(item.get("description") or "")
        runs = self._json_lines("api", "--paginate", f"repos/{self.repository}/commits/{head}/check-runs?per_page=100",
                                "--jq", ".check_runs[] | @json")
        for run in sorted(runs, key=lambda r: r["id"]):  # 按单调递增的 check_run id 排序，未开始/skipped（started_at=null）的新 run 不被旧绿灯覆盖
            if run["name"] not in bindings or (run.get("app") or {}).get("id") != bindings[run["name"]]:
                continue
            if run["name"] == REVIEW_CONTEXT:  # 正式审查只认 commit status，禁止 check run 覆盖
                continue
            ok_conclusions = ("success",) if run["name"] in ("DevSkim", "ci-ok") else ("success", "skipped", "neutral")
            result[run["name"]] = ("pending" if run["status"] != "completed" else
                                   "success" if run["conclusion"] in ok_conclusions else "failure")
        return result

    def review_description(self, head: str) -> str | None:
        return self._review_descriptions.get(head)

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
        """仓库设置：是否允许挂 GitHub 原生 auto-merge。先读 REST；低权限凭据的 REST 响应不含该字段时，
        改用只读 GraphQL repository.autoMergeAllowed 复核（含 nameWithOwner 身份校验）。只认明确的 false；
        字段缺失、非布尔值或查询返回错误都按开着算。"""
        repo = json.loads(self._gh("api", f"repos/{self.repository}"))
        if "allow_auto_merge" in repo:
            return repo.get("allow_auto_merge") is not False
        owner, name = self.repository.split("/", 1)
        query = (
            "query($owner: String!, $name: String!) { "
            "repository(owner: $owner, name: $name) { nameWithOwner autoMergeAllowed } }"
        )
        payload = json.loads(self._gh(
            "api", "graphql",
            "-f", f"query={query}",
            "-f", f"owner={owner}",
            "-f", f"name={name}",
        ))
        if not isinstance(payload, dict) or payload.get("errors"):
            return True
        gql_repo = (payload.get("data") or {}).get("repository")
        if not isinstance(gql_repo, dict) or gql_repo.get("nameWithOwner") != self.repository:
            return True
        return gql_repo.get("autoMergeAllowed") is not False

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


def _is_definite_client_rejection(error: BaseException) -> bool:
    """仅当 GitHub 明确返回 4xx 客户端拒绝（如 422 expected_head_sha 不符、403/404/409）时，
    才能确认 update-branch 未被受理；5xx、断连或未知异常均按结果未知处理。"""
    if not isinstance(error, subprocess.CalledProcessError):
        return False
    raw = error.stderr
    text = raw.decode(errors="replace") if isinstance(raw, bytes) else str(raw or "")
    return re.search(r"\bHTTP 4\d\d\b", text) is not None


def run_review_command(number: int, attempt: int, head: str, private_key: Path) -> list[str]:
    return [sys.executable, "-m", "pilot1742.review_sweep", "run-review", "--pr", str(number),
            "--attempt", str(attempt), "--expect-head", head, "--private-key", str(private_key)]


class _SilentParser(argparse.ArgumentParser):
    def error(self, message: str):
        raise ValueError(message)


def _make_review_pr_parser(subcommand: str) -> argparse.ArgumentParser:
    parser = _SilentParser(prog=subcommand, add_help=False, exit_on_error=False)
    parser.add_argument("--pr", required=True, type=_positive)
    parser.add_argument("--attempt", type=_positive, default=1)
    parser.add_argument("--private-key")
    if subcommand in ("run-review", "review-pr"):
        parser.add_argument("--expect-head")
    return parser


_REVIEW_CLI_PARSERS = {
    "review-pr": _make_review_pr_parser("review-pr"),
    "migrate-stale": _make_review_pr_parser("migrate-stale"),
    "run-review": _make_review_pr_parser("run-review"),
}


def _review_pr_number(command: str) -> int | None:
    """识别活着的 run-review / review-pr / migrate-stale 命令行并返回目标 PR 号；ps 输出不含 shell 引号转义，
    按空白切词后复用与审查 CLI 相同的 argparse 语义（支持任意选项顺序、--pr=<号>、正号整数、重复参数取末值及 -mpilot1742.*）。"""
    tokens = command.split()
    sub: tuple[str, int] | None = None
    for idx, tok in enumerate(tokens):
        if tok in ("pilot1742.review_sweep", "-mpilot1742.review_sweep") and idx + 1 < len(tokens) and tokens[idx + 1] == "run-review":
            sub = ("run-review", idx + 2)
            break
        if (tok in ("pilot1742.external_review", "-mpilot1742.external_review")
                and idx + 1 < len(tokens) and tokens[idx + 1] in ("review-pr", "migrate-stale")):
            sub = (tokens[idx + 1], idx + 2)
            break
    if sub is None:
        return None
    subcommand, start = sub
    try:
        parsed, _ = _REVIEW_CLI_PARSERS[subcommand].parse_known_args(tokens[start:])
    except (ValueError, argparse.ArgumentError, SystemExit):
        return None
    return parsed.pr if isinstance(parsed.pr, int) and parsed.pr > 0 else None


def reviewer_processes(rows: Rows) -> int:
    """活着（非僵尸）的审查进程数：并发上限按进程数算，同一 PR 的多个 attempt/head 各占一个名额（kimi 审 aa117154）。"""
    return sum(1 for _, _, stat, command in rows if not stat.startswith("Z") and _review_pr_number(command) is not None)


def reviewing(rows: Rows) -> set[int]:
    """正在审查的 PR 号：活着（非僵尸）的 run-review 或 review-pr 进程，含操作员手动起的 review-pr。"""
    return {number for _, _, stat, command in rows if not stat.startswith("Z")
            for number in [_review_pr_number(command)] if number is not None}


class Sweep:
    def __init__(self, github: GitHubPort, lane: ExternalReview, spawn: Spawn, *,
                 state_root: Path = STATE_ROOT, max_running: int = 2, rows: Callable[[], Rows] = _ps_rows,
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

    def _eligible(self, pr: dict[str, Any]) -> str | None:
        if pr.get("draft"):
            return "draft"
        if (pr["head"].get("repo") or {}).get("id") != pr["base"]["repo"]["id"]:
            return "foreign-head"
        updated = pr.get("updated_at")
        if updated is not None and datetime.fromisoformat(updated.replace("Z", "+00:00")) < self.now() - self.max_age:
            return "stale-pr"
        return None

    def launch_order(self, pulls: list[dict[str, Any]], busy: set[int]) -> list[dict[str, Any]]:
        """审查派发的先后（并发上限内谁先拿到名额）。只改先后，不改每个 PR 派不派、怎么审。
        1. 当前 head 能沿用同 patch_id/policy/contract 的已发布 PASS 的（ExternalReview.would_reuse，约 1 分钟、不调模型）；
        2. 其余按 head 提交的 committer 时间从新到旧；
        3. head 提交早于 STALE_PUSH（48 小时）或时间读不到的排最后，组内同样从新到旧。
        同组同时间按 PR 号升序。不进活动窗的 PR 本轮跳过，不读接口，排在末尾；已在审的 PR 不探沿用。
        排在后面的不会被饿死：前面的 PR 已完成、在等追平、在退避或要操作员处理时都不占名额，名额空着就轮到它。"""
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
                    "head_ref": pr["head"]["ref"], "head_sha": pr["head"]["sha"]}):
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
                stamped.append((path.stat().st_mtime, path))
            except OSError:
                continue
        for mtime, path in sorted(stamped, reverse=True):
            try:
                outcome = json.loads(path.read_text())
                if outcome.get("verdict") not in ("PASS", "BLOCK", "FAILED") or not outcome.get("reviews"):
                    continue
                limited = False
                for receipt in path.parent.glob("*/receipt.json"):
                    try:
                        limited = limited or json.loads(receipt.read_text()).get("failure_code") == "rate_limited"
                    except (OSError, ValueError, AttributeError):
                        continue
            except (OSError, ValueError, AttributeError):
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

    def _resumes(self, number: int, head: str, attempt: int) -> Path:
        return self.folder / f"p{number}-{head}-a{attempt}.resumes"

    def _has_commits(self, *shas: str) -> bool:
        try:
            for sha in shas:
                _git(self.lane.source, "cat-file", "-e", f"{sha}^{{commit}}")
        except subprocess.CalledProcessError:
            return False
        return True

    def _launch(self, number: int, head: str, attempt: int) -> int:
        self.folder.mkdir(parents=True, exist_ok=True, mode=0o700)
        return self.spawn(number, attempt, head, self.folder / "logs" / f"p{number}-{head[:12]}-a{attempt}.log")

    def _resume_once(self, number: int, head: str, attempt: int, action: str) -> tuple[str, dict | None]:
        marker = self._resumes(number, head, attempt)
        if marker.exists():
            return ("needs-reconcile" if action == "publish" else "needs-operator"), None
        self.folder.mkdir(parents=True, exist_ok=True, mode=0o700)
        marker.write_text(str(time.time()))
        return f"resume-{action}", {"pid": self._launch(number, head, attempt), "attempt": attempt}

    @staticmethod
    def _resumable(row: dict) -> bool:
        target = row["target"]
        return target.get("policy_version") == POLICY and target.get("review_contract") == REVIEW_CONTRACT

    @classmethod
    def _matches_current_contract(cls, row: dict) -> bool:
        """原生当前合同 run，或经 migrate_stale 按当前合同逐项重验并发布的无合同旧 run。"""
        if cls._resumable(row):
            return True
        outcome = row.get("outcome") or {}
        migrated = outcome.get("migrated")
        return (
            isinstance(migrated, dict)
            and migrated.get("verified_policy_version") == POLICY
            and migrated.get("verified_review_contract") == REVIEW_CONTRACT
        )

    def _patch_base_unchanged(self, target: dict[str, Any], base: str, head: str) -> bool:
        """判断当前 (base, head) 的冻结补丁基线是否与该 run 一致：
        base_sha 相同时直接一致；base_sha 变化时，仅当本地对象库算出的唯一 merge-base 仍等于该 run
        的 merge_base_sha（如 main 向无关提交前进、PR 落后）才算一致；若 main 推进至同 head 的新祖先
        使 merge-base 改变，或本地无法核实，均返回 False，禁止把旧基线 PASS 当成已完成。"""
        if target.get("base_sha") == base:
            return True
        recorded_mb = target.get("merge_base_sha")
        if not isinstance(recorded_mb, str) or not recorded_mb:
            return False
        try:
            lines = _git(self.lane.source, "merge-base", "--all", base, head).decode().splitlines()
        except subprocess.CalledProcessError:
            return False
        return len(lines) == 1 and lines[0].strip() == recorded_mb

    def decide(self, pr: dict[str, Any], busy: set[int], running: int, behind: bool) -> tuple[str, dict | None]:
        number, head, base = pr["number"], pr["head"]["sha"], pr["base"]["sha"]
        if number in busy or self.lane.has_in_flight_review(number):
            return "running", None
        if self.lane.pending_update_blocks(number, head):
            return "behind-awaiting-update", None
        runs = [row for row in self.lane.status(number) if row["target"].get("head_sha") == head]
        latest = latest_registered(runs)
        if latest is not None and latest["outcome"] and latest["outcome"].get("verdict") != "STALE":
            if "publication" in latest["outcome"]:
                if latest["outcome"].get("verdict") != "PASS":
                    return "done", None
                if self._matches_current_contract(latest) and self._patch_base_unchanged(latest["target"], base, head):
                    return "done", None
                # 旧合同已发布 PASS，或 main 推进至同 head 的新祖先使补丁基线变化：保留旧证据，为当前合同与基线派新 attempt。
            else:
                if running >= self.max_running:
                    return "queued", None
                if latest["target"].get("base_sha") != base or not self._resumable(latest):
                    return "needs-reconcile", None
                return self._resume_once(number, head, latest["target"]["attempt"], "publish")
        if running >= self.max_running:
            return "queued", None
        if behind:  # 先追平再审：不审一个合入前必然被替换的 head
            return "behind-awaiting-update", None
        if self._backoff is not None:  # 限流退避：不派新审查（含续跑审查），本轮汇总一行日志
            return "review-backoff", None
        if not self._has_commits(base, head):
            if self.sync is None:
                return "needs-source-sync", None
            source = f"git fetch {REPO} main pull/{number}/head"
            if self._sync_failed:  # 一轮里 fetch 失败过就不再试，免得超时逐个累加
                return "source-unreadable", {"unreadable": source, "reason": "本轮 fetch 已失败过，下轮再试"}
            try:
                self.sync(number, base, head)
            except Exception as error:  # 读不到对象：不派审、不算通过，写明读不到哪个源
                self._sync_failed = True
                detail = getattr(error, "stderr", b"") or b""
                detail = detail.decode(errors="replace") if isinstance(detail, bytes) else str(detail)
                return "source-unreadable", {"unreadable": source,
                                             "reason": f"{type(error).__name__}: {detail.strip()[:200] or error}"}
            if not self._has_commits(base, head):
                return "needs-source-sync", None
        current = [r for r in runs if r["target"].get("base_sha") == base]
        if latest is not None and latest["outcome"] is None and latest["target"].get("base_sha") == base:
            if not self._resumable(latest):
                return "needs-operator", None
            return self._resume_once(number, head, latest["target"]["attempt"], "review")
        attempt = max((r["target"]["attempt"] for r in current), default=0) + 1
        # 子进程在登记前就退出（读 PR 失败、App 身份未就绪、controller 不干净）时同一 attempt 会原样再派；
        # 退避一段时间，免得每轮都派一个必死的子进程。
        marker = self.folder / f"p{number}-{head}-{base}-a{attempt}.launched"
        if marker.exists() and time.time() - marker.stat().st_mtime < LAUNCH_BACKOFF_SECONDS:
            return "launch-backoff", None
        self.folder.mkdir(parents=True, exist_ok=True, mode=0o700)
        marker.write_text(str(time.time()))
        return "launch", {"pid": self._launch(number, head, attempt), "attempt": attempt}

    def tick(self) -> list[dict[str, Any]]:
        try:
            rows = self.rows()
        except Exception as error:  # 不知道谁在审就不能派审/追平/合入；但启用 auto_merge 时仍尽力枚举开放 PR 并撤原生 auto-merge
            unreadable_err = SourceUnreadable("host process table", error)
            if self.auto_merge:
                try:
                    pulls_for_withdraw = sorted(self.open_pulls(), key=lambda pr: pr["number"])
                except Exception:
                    pulls_for_withdraw = []
                if pulls_for_withdraw:
                    unreadable_err.actions = self.fail_closed(pulls_for_withdraw, {}, set(), set())
            raise unreadable_err from error
        in_flight_dir_error: str | None = None
        try:
            lock_procs, lock_only_prs, broken_lock_prs = self.lane.in_flight_processes()
        except Exception as error:
            # 整个在途锁目录不可读/权限不合规时：禁止本轮派审、追平和合入，但仍须读取开放 PR 列表
            # 并在启用 auto_merge 时撤销已挂原生 auto-merge（不让本地锁目录故障跳过远端撤销兜底）。
            lock_procs, lock_only_prs, broken_lock_prs = [], set(), set()
            in_flight_dir_error = f"读取本机在途审查锁目录失败：{type(error).__name__}: {error}"
        ps_pids = {pid for pid, _, stat, command in rows if not stat.startswith("Z") and _review_pr_number(command) is not None}
        ps_busy = reviewing(rows)
        lock_busy = {number for _, number in lock_procs} | lock_only_prs
        busy = ps_busy | lock_busy  # 单 PR 去重：ps 进程或受管在途锁任一活跃都不再派
        # 并发上限：按活进程数，再补上仅通过受管进程令牌（按 PID 去重，支持同 PR 多 attempt）或单 PR 共享锁识别的在途审查。
        running = (reviewer_processes(rows)
                   + sum(1 for pid, _ in lock_procs if pid not in ps_pids)
                   + len(lock_only_prs - ps_busy))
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
        skipped: dict[int, str] = {}
        unreadable: set[int] = set()
        review_actions: dict[int, str] = {}
        clean: set[int] = set()       # 本轮已确认无原生 auto-merge 或已合入的 PR
        withdrawn: set[int] = set()   # 本轮已撤掉原生 auto-merge 的 PR
        if in_flight_dir_error is not None:
            actions.append({"action": "evidence-insufficient", "reason": in_flight_dir_error})
            if self.auto_merge:
                actions += self.fail_closed(pulls, states, clean, withdrawn)
            return actions
        try:
            try:
                native = self.github.allow_auto_merge()
            except SourceUnreadable:
                raise
            except Exception as error:
                native, why = True, f"读取仓库设置 allow_auto_merge 失败：{type(error).__name__}: {error}"
            else:
                why = "仓库设置 allow_auto_merge=true：原生 auto-merge 可在两轮之间被挂上，绕过人工确认两类与 DevSkim"
            native_auto_merge = (native, why)
            if native and not self.auto_merge:
                actions.append({"action": "native-auto-merge-enabled", "reason": why})
            ordered = pulls if native else self.launch_order(pulls, busy)
            for pr in ordered:  # 审查按 launch_order；合入、追平、兜底撤销仍按 PR 号
                entry: dict[str, Any] = {"pr": pr["number"], "head": pr["head"]["sha"]}
                try:
                    skip = self._eligible(pr)
                    if skip:  # 闲置超过活动窗、draft 或跨仓 PR 不派审、不追平、不合入；但若列表挂着原生 auto-merge 仍撤销
                        skipped[pr["number"]] = skip
                        actions.append({**entry, "action": skip})
                        continue
                    try:
                        states[pr["number"]] = self.github.pr(pr["number"])
                    except SourceUnreadable:
                        raise
                    except Exception:  # 状态读不到：不派审，合入阶段按失败关闭处理（撤原生 auto-merge）
                        unreadable.add(pr["number"])
                        raise
                    if (states[pr["number"]].get("base_ref") != "main"
                            or states[pr["number"]].get("base_repo") != REPO
                            or states[pr["number"]].get("state", "open") != "open"
                            or states[pr["number"]].get("draft", False)):
                        action = "target-moved"
                        actions.append({**entry, "action": action,
                                        "base_ref": states[pr["number"]].get("base_ref"),
                                        "base_repo": states[pr["number"]].get("base_repo")})
                        review_actions[pr["number"]] = action
                        continue
                    if pr["number"] in broken_lock_prs:
                        action = "evidence-insufficient"
                        actions.append({**entry, "action": action, "reason": "该 PR 的在途审查锁文件异常，暂停派审"})
                        review_actions[pr["number"]] = action
                        continue
                    behind = (states[pr["number"]]["mergeable_state"] == "behind") if self.auto_merge else False
                    # 无论是否开启 --auto-merge，确认仓库层未开 allow_auto_merge 且本 PR 未挂原生 auto-merge 后，
                    # 才允许派审或续发状态：否则沿用 PASS 或续发子进程可能补齐最后一项必需检查，触发 GitHub 绕过 DevSkim 或人工确认自行合入。
                    if native:
                        action = "native-auto-merge-hold"
                        actions.append({**entry, "action": action})
                        review_actions[pr["number"]] = action
                        continue
                    if states[pr["number"]].get("auto_merge") is not False:
                        action = "auto-merge-disarm-pending"
                        actions.append({**entry, "action": action})
                        review_actions[pr["number"]] = action
                        continue
                    action, record = self.decide(pr, busy, running, behind)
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
                self.merge_actions(pulls, states, reviewing_now, review_actions, unreadable, skipped,
                                   busy=busy, broken_locks=broken_lock_prs, native_auto_merge=native_auto_merge,
                                   out=actions, clean=clean, withdrawn=withdrawn)
        except SourceUnreadable as error:
            # 超时（或整轮输入源读不到）：本轮不再合入、不再追平；凡不能确认不触及两类的 PR 都撤原生 auto-merge，
            # 否则它会在检查转绿后由 GitHub 自己合入、绕过 HUMAN_GATED。已做的动作随异常带出，照常写日志。
            if self.auto_merge:
                actions += self.fail_closed(pulls, states, clean, withdrawn)
            error.actions = actions
            raise
        return actions

    def _review_binding_unsafe(self, bound: int) -> str | None:
        """必需检查 REVIEW_CONTEXT 须绑定审查专用 App（IDENTITY_CONFIG 配的那个），且它不是执行器 App。
        绑定执行器 App 时，执行器交付时自写的 success 就能满足必需检查：draft 一标 ready，sweep 可能在同一轮
        刚派出正式审查、还没发 pending 时就合入。"""
        try:
            reviewer = self.review_app()
        except Exception:  # 读不了审查身份：不知道绑定对不对，按不安全处理
            reviewer = None
        if bound == EXECUTOR_APP_ID:
            return f"必需检查 {REVIEW_CONTEXT} 绑定执行器 App {bound}：执行器交付时自写的 success 会被当成正式审查，不合入"
        if reviewer is None or bound != reviewer:
            return (f"必需检查 {REVIEW_CONTEXT} 绑定 App {bound}，与审查身份文件配的审查 App {reviewer} 不符"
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
            merge_base = _git(self.lane.source, "merge-base", state["base"], state["head"]).decode().strip()
            raw = _git(self.lane.source, "diff", "--name-only", "-z", "--no-renames", merge_base, state["head"])
        except subprocess.CalledProcessError:
            raise EvidenceInsufficient(f"文件清单不全（接口 {len(entries)} 条，changed_files={state['changed_files']}），"
                                       "本地也缺对象") from None
        return sorted(p for p in raw.decode().split("\0") if p)

    def _latest_review_info(self, number: int, head: str, remote_review: str | None,
                            *, base: str | None = None) -> tuple[str, str | None, int | None]:
        """比对本 PR、本 head（及可选 base）本地最新登记 run、head 归属与远端 deepagents/review/v3 状态及描述，
        返回 (state, run_id, repository_id)，其中 state 为四态之一：
        - ready：本地最新 run 属当前审查合同且冻结 base_sha 与当前 base 一致、已发布 PASS、head 持久化归属指向同一 run_id，且远端为 success 且非空描述逐字一致；
        - blocked：本地最新 run 已发布非 PASS（BLOCK/FAILED），且远端一致为 failure；
        - reconcile：本地最新 run 已到已发布终态（decide 会返回 done，不再自动派审），但远端状态、描述或 head 归属与之不符；
        - pending：尚无本地记录、未到已发布终态、基线已变更或仅存旧合同 PASS（待新审）。"""
        runs = [row for row in self.lane.status(number) if row["target"].get("head_sha") == head]
        latest = latest_registered(runs)
        if latest is None:
            return "pending", None, None
        outcome = latest["outcome"]
        if not outcome or outcome.get("verdict") == "STALE" or "publication" not in outcome:
            return "pending", None, None
        verdict = outcome.get("verdict")
        if verdict != "PASS":
            return ("blocked" if remote_review == "failure" else "reconcile"), None, None
        if not self._matches_current_contract(latest):
            return "pending", None, None
        target = latest["target"]
        if base is not None and target.get("base_sha") != base:
            return "pending", None, None
        run_id = target.get("run_id")
        repo_id = target.get("repository_id")
        publication = outcome.get("publication")
        expected_desc = publication.get("description") if isinstance(publication, dict) else None
        if (not isinstance(run_id, str) or not run_id or type(repo_id) is not int
                or not isinstance(publication, dict) or publication.get("state") != "success"
                or not isinstance(expected_desc, str) or not expected_desc):
            return "reconcile", None, None
        owner = self.lane.head_status_owner(repo_id, head)
        if not isinstance(owner, dict) or owner.get("run_id") != run_id:
            return "reconcile", None, None
        remote_desc = self.github.review_description(head)
        if remote_review != "success" or not isinstance(remote_desc, str) or not remote_desc or remote_desc != expected_desc:
            return "reconcile", None, None
        return "ready", run_id, repo_id

    def _latest_review_state(self, number: int, head: str, remote_review: str | None,
                             *, base: str | None = None) -> str:
        return self._latest_review_info(number, head, remote_review, base=base)[0]

    def _latest_review_ready(self, number: int, head: str, remote_review: str | None = "success",
                             *, base: str | None = None) -> bool:
        return self._latest_review_state(number, head, remote_review, base=base) == "ready"

    def _plan_one(self, pr: dict[str, Any], state: dict[str, Any], gate_ok: bool, head_free: bool,
                  reviewing_now: bool = False, review_action: str | None = None,
                  bindings: dict[str, int] | None = None,
                  in_flight_review: bool = False) -> tuple[dict[str, Any], bool, str | None]:
        """只读、不写：返回（动作，是否占队首，要做的写：merge / update / disable / None）。
        只有 head_free（前面没有 PR 占队首）且本 PR 仍可能合入时才可能追平。"""
        number, head = pr["number"], pr["head"]["sha"]
        if (state.get("base_ref") != "main" or state.get("base_repo") != REPO
                or state.get("state", "open") != "open" or state.get("draft", False)):
            return ({"action": "target-moved", "base_ref": state.get("base_ref"), "base_repo": state.get("base_repo")},
                    False, "disable" if state["auto_merge"] else None)
        if state["head"] != head:  # 列表上的 head 与实时状态不符：新 head 没分类过，挂着的原生 auto-merge 撤掉
            return ({"action": "head-moved", "listed": head, "now": state["head"]}, False,
                    "disable" if state["auto_merge"] else None)
        files = self.complete_files(number, state)  # 证据不足抛出，由 merge_actions 失败关闭
        # 文件清单接口不按 SHA 取：读完后再读一次 PR，head、base 与目标分支/仓库/状态未变才算这份清单属于它。
        try:
            again = self.github.pr(number)
        except SourceUnreadable:
            raise
        except Exception as error:
            raise EvidenceInsufficient(f"复核 head 失败：{type(error).__name__}: {error}") from None
        armed = bool(state["auto_merge"] or again["auto_merge"])
        if armed:
            # 将第二次读取观测到的原生 auto-merge 同步回 states，确保后续读取超时进入 fail_closed 时同样撤销。
            state["auto_merge"] = True
        if (again.get("base_ref") != "main" or again.get("base_repo") != REPO
                or again.get("base") != state["base"]
                or again.get("state", "open") != "open" or again.get("draft", False)):
            return ({"action": "target-moved", "base_ref": again.get("base_ref"), "base_repo": again.get("base_repo"),
                     "base": again.get("base")},
                    False, "disable" if armed else None)
        if again["head"] != head:
            return ({"action": "head-moved", "classified": head, "now": again["head"]}, False,
                    "disable" if armed else None)
        gated = human_gated(files)
        if gated:
            return ({"action": "needs-human-confirm", "gated": gated}, False,
                    "disable" if armed else None)
        try:
            checks = self.github.checks(head, bindings or {})
        except SourceUnreadable:
            raise
        except Exception as error:
            raise EvidenceInsufficient(f"读取 {head[:12]} 的检查失败：{type(error).__name__}: {error}") from None
        review = checks.get(REVIEW_CONTEXT)
        behind = state["mergeable_state"] == "behind"
        review_state, run_id, repo_id = self._latest_review_info(number, head, review, base=state["base"])
        review_ready = review_state == "ready"
        if review_action == "done" and review_state == "reconcile":
            # 本 head 本地审查已发布终态（decide 返回 done，不会再自动派审），但远端状态或描述与本地记录不一致：
            # 标为待对账并释放队首，若挂着 GitHub 原生 auto-merge 必须撤销，避免旧 success 绕过当前审查合同。
            return {"action": "needs-reconcile",
                    "reason": f"本地审查已终态，但远端 {REVIEW_CONTEXT} 状态或描述与本地当前合同发布记录不一致",
                    "checks": {name: checks.get(name) for name in MERGE_CHECKS},
                    "mergeable_state": state["mergeable_state"],
                    "queue_head": False, "review_ready": False}, False, ("disable" if armed else None)
        remote_all_green = all(checks.get(name) == "success" for name in MERGE_CHECKS)
        all_green = remote_all_green and review_ready
        # 本 head 已发布失败结论（BLOCK/error）时追平只会换来注定被拦的重审；落后时其余检查失败可能是旧 base 造成的，
        # 追平给一次新 CI；不落后时检查失败要作者处理；不落后、远端三项全绿却不可合入（blocked/unknown 等）的也不占队首。
        candidate = (review != "failure" and state["mergeable_state"] != "dirty" and review_action not in STUCK_REVIEW
                     and (behind or not any(checks.get(name) == "failure" for name in MERGE_CHECKS))
                     and (behind or not remote_all_green or state["mergeable_state"] in ("clean", "unstable")))
        is_head = candidate and head_free
        will_merge = (not behind and not in_flight_review and gate_ok
                      and state["mergeable_state"] in ("clean", "unstable") and all_green)
        if armed and not will_merge:
            # 只要 PR 仍挂着 GitHub 原生 auto-merge 且本轮不会由 sweep 立即带 sha 合入，一律撤销原生 auto-merge，
            # 防止检查转绿后由 GitHub 绕过人工确认门禁或在门禁异常时自行合入。
            if behind:
                return {"action": "behind-waiting", "review": review, "reviewing": reviewing_now,
                        "queue_head": is_head,
                        **({} if review_ready else {"review_ready": False})}, candidate, "disable"
            return {"action": "waiting", "checks": {name: checks.get(name) for name in MERGE_CHECKS},
                    "mergeable_state": state["mergeable_state"], "queue_head": is_head,
                    **({} if review_ready else {"review_ready": False}),
                    **({} if gate_ok else {"gate": "ci-ok 未设为必需检查"})}, candidate, "disable"
        if behind:
            if self.lane.pending_update_blocks(number, head):
                return {"action": "behind-waiting", "review": review, "reviewing": reviewing_now,
                        "queue_head": is_head, "update_pending": True}, candidate, None
            if is_head and not reviewing_now:  # 本地有在途审查时不追平
                return {"action": "update-branch"}, True, "update"
            return {"action": "behind-waiting", "review": review, "reviewing": reviewing_now,
                    "queue_head": is_head}, candidate, None
        if will_merge:
            assert run_id is not None and repo_id is not None
            self._merge_bindings[number] = (run_id, repo_id)
            return {"action": "merged"}, candidate, "merge"
        return {"action": "waiting", "checks": {name: checks.get(name) for name in MERGE_CHECKS},
                "mergeable_state": state["mergeable_state"], "queue_head": is_head,
                **({} if review_ready else {"review_ready": False}),
                **({} if gate_ok else {"gate": "ci-ok 未设为必需检查"})}, candidate, None

    def _withdraw(self, number: int, armed: bool) -> dict[str, Any]:
        """失败关闭：撤掉原生 auto-merge。armed 为真（挂着或不知道挂没挂）才撤；撤失败如实记下，不影响其他 PR。"""
        if not armed:
            return {}
        try:
            self.github.disable_auto_merge(number)
        except SourceUnreadable:
            raise
        except Exception as error:
            return {"auto_merge_withdrawn": False, "withdraw_error": f"{type(error).__name__}: {error}"}
        return {"auto_merge_withdrawn": True}

    def fail_closed(self, pulls: list[dict[str, Any]], states: dict[int, dict[str, Any]], clean: set[int],
                    withdrawn: set[int]) -> list[dict[str, Any]]:
        """本轮中途超时后的兜底：对每个本轮未成功合入且未撤销、又挂着（或不知道挂没挂）原生 auto-merge 的
        开放 PR（含活动窗外、draft、跨仓 PR）尽力撤掉，每个一行日志。撤销本身也超时就停下（GitHub 不通，后面的照样会超时），下轮重试。"""
        actions: list[dict[str, Any]] = []
        for pr in pulls:
            number = pr["number"]
            if number in clean or number in withdrawn:
                continue
            state = states.get(number)
            armed = bool(state["auto_merge"]) if state else pr.get("auto_merge", True) is not None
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

    def merge_actions(self, pulls: list[dict[str, Any]], states: dict[int, dict[str, Any]],
                      reviewing_now: set[int] | frozenset[int] = frozenset(),
                      review_actions: dict[int, str] | None = None,
                      unreadable: set[int] | frozenset[int] = frozenset(),
                      skipped: dict[int, str] | None = None, *,
                      busy: set[int] | frozenset[int] | None = None,
                      broken_locks: set[int] | frozenset[int] = frozenset(),
                      native_auto_merge: tuple[bool, str] | None = None,
                      out: list[dict[str, Any]] | None = None, clean: set[int] | None = None,
                      withdrawn: set[int] | None = None) -> list[dict[str, Any]]:
        """两段：先把每个 PR 的证据读完并定好动作（只读），全部读完才按序执行写（合入、追平、撤 auto-merge）。
        读阶段任何超时都在写之前抛出，本轮一个 PR 也不合入、不追平。动作逐条追加到 out，超时时已做的也不丢。"""
        actions = [] if out is None else out
        clean = set() if clean is None else clean
        withdrawn = set() if withdrawn is None else withdrawn
        review_actions = review_actions or {}
        skipped = skipped or {}
        in_flight = reviewing_now if busy is None else busy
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
        if native_auto_merge is not None:
            native, why = native_auto_merge
        else:
            try:
                native = self.github.allow_auto_merge()
            except SourceUnreadable:
                raise
            except Exception as error:
                native, why = True, f"读取仓库设置 allow_auto_merge 失败：{type(error).__name__}: {error}"
            else:
                why = "仓库设置 allow_auto_merge=true：原生 auto-merge 可在两轮之间被挂上，绕过人工确认两类与 DevSkim"
        if native:  # 本轮不合入、不追平；撤原生 auto-merge 照常做
            gate_ok = evidence_ok = False
            actions.append({"action": "native-auto-merge-enabled", "reason": why})
        if evidence_ok and not gate_ok:
            actions.append({"action": "auto-merge-unsafe",
                            "reason": f"main 须 strict、enforce_admins 且必需检查含绑定来源 app 的 {sorted(GATE)}，不合入"})
        elif gate_ok:
            unsafe = self._review_binding_unsafe(required[REVIEW_CONTEXT])
            if unsafe is None and required["ci-ok"] != GITHUB_ACTIONS_APP_ID:
                unsafe = f"必需检查 ci-ok 绑定 App {required['ci-ok']}，不是 GitHub Actions ({GITHUB_ACTIONS_APP_ID})，不合入"
            if unsafe is None and required["DevSkim"] != GITHUB_ACTIONS_APP_ID:
                unsafe = f"必需检查 DevSkim 绑定 App {required['DevSkim']}，不是 GitHub Actions ({GITHUB_ACTIONS_APP_ID})，不合入"
            if unsafe:  # 来源绑定不符：本轮不合入、不追平
                gate_ok = False
                actions.append({"action": "auto-merge-unsafe", "reason": unsafe})
        self._merge_bindings: dict[int, tuple[str, int]] = {}
        plan: list[tuple[dict[str, Any], dict[str, Any], str | None, bool, tuple[str, int] | None]] = []
        head_free = True
        for pr in pulls:  # 与 tick 同序（PR 号升序）：队首是第一个仍可能合入的 PR
            number = pr["number"]
            entry = {"pr": number, "head": pr["head"]["sha"]}
            if number in unreadable:  # 状态读不到，不知道挂没挂原生 auto-merge：照撤
                plan.append((entry, {"action": "evidence-insufficient", "reason": "读取 PR 状态失败"}, "disable", True, None))
                continue
            if number not in states:
                # 活动窗外、draft 或跨仓 PR 不派审、不追平、不合入；但只要开放 PR 列表显示挂着（或缺少字段未知是否挂着）
                # GitHub 原生 auto-merge，仍须撤销，防止必需检查转绿后绕过 DevSkim 或人工确认门禁。
                if pr.get("auto_merge", True) is not None:
                    plan.append((entry, {"action": "ineligible-withdraw", "reason": skipped.get(number, "ineligible")},
                                 "disable", True, None))
                continue
            claimed = False
            write: str | None
            expected: tuple[str, int] | None = None
            try:
                if number in broken_locks:
                    raise EvidenceInsufficient("该 PR 的在途审查锁文件异常，拒绝合入")
                in_flight_now = number in in_flight or self.lane.has_in_flight_review(number)
                result, claimed, write = self._plan_one(pr, states[number], gate_ok, head_free and evidence_ok and gate_ok,
                                                        number in reviewing_now or in_flight_now,
                                                        review_actions.get(number), bindings,
                                                        in_flight_review=in_flight_now)
                if write == "merge":
                    expected = self._merge_bindings.get(number)
                    if expected is None:
                        raise EvidenceInsufficient("合入前缺少本地审查 run_id 或仓库 ID")
                if (write != "disable"
                        and states[number].get("auto_merge") is False
                        and result["action"] not in ("head-moved", "target-moved", "needs-human-confirm", "needs-reconcile")
                        and result.get("review_ready", True)):
                    clean.add(number)
            except SourceUnreadable:
                raise
            except Exception as error:  # 单个 PR 隔离；不明即不合入，并撤原生 auto-merge（失败关闭）
                armed = states[number].get("auto_merge") is not False
                kind = "evidence-insufficient" if isinstance(error, EvidenceInsufficient) else "error"
                reason = str(error) if kind == "evidence-insufficient" else f"{type(error).__name__}: {error}"
                result, write = {"action": kind, "reason": reason}, ("disable" if armed else None)
            armed = states[number].get("auto_merge") is not False
            head_free = head_free and not claimed
            plan.append((entry, result, write, armed, expected))
        for entry, result, write, armed, expected in plan:
            number, head = entry["pr"], entry["head"]
            write_started = False
            try:
                if write == "merge":
                    assert expected is not None
                    expected_run_id, repo_id = expected
                    with ExitStack() as lock_stack:
                        try:
                            # 按与 ExternalReview 相同的锁序（in_flight -> pr_lock -> head_status_lock）非阻塞全拿，
                            # 持续持有至 merge 返回：既拒绝已进入空间准入的在途审查，也阻断合入期间新启动的重审。
                            lock_stack.enter_context(self.lane.in_flight_exclusive_lock(number, blocking=False))
                            lock_stack.enter_context(self.lane.pr_lock(number, blocking=False))
                            ownership = lock_stack.enter_context(self.lane.head_status_lock(repo_id, head))
                        except (BlockingIOError, EffectPending):
                            lock_stack.close()
                            clean.discard(number)
                            result = {
                                "action": "waiting",
                                "reason": "PR 在途审查锁、PR 锁或 head 状态锁正被其他进程持有，下一轮再复核合入",
                                "checks": {name: "success" for name in MERGE_CHECKS},
                                "mergeable_state": states[number]["mergeable_state"],
                                "queue_head": True,
                                "review_ready": False,
                            }
                            if armed:
                                write = "disable"
                                write_started = True
                                result.update(self._withdraw(number, True))
                                if result.get("auto_merge_withdrawn"):
                                    withdrawn.add(number)
                        except Exception as error:
                            # 单 PR 的锁目录权限/属主/IO 异常隔离在本 PR 内，先释放已取得锁再撤 auto-merge，不中断其余 PR。
                            lock_stack.close()
                            clean.discard(number)
                            result = {
                                "action": "evidence-insufficient",
                                "reason": f"获取合入审查锁失败：{type(error).__name__}: {error}",
                                "review_ready": False,
                            }
                            if armed:
                                write = "disable"
                                write_started = True
                                result.update(self._withdraw(number, True))
                                if result.get("auto_merge_withdrawn"):
                                    withdrawn.add(number)
                        else:
                            # 在持续持有的三把非阻塞排他锁内复核本机进程表、本地登记历史、持久化 head 归属，
                            # 并在最终发送 merge 前再次实时核对 PR 目标分支/仓库、状态、head 与可合入态。
                            try:
                                live_rows = self.rows()
                            except Exception as error:
                                raise SourceUnreadable("host process table", error) from error
                            live_reviewing = number in reviewing(live_rows)
                            owner = ownership.owner()
                            latest = latest_registered(
                                [row for row in self.lane.status(number) if row["target"].get("head_sha") == head]
                            )
                            latest_outcome = latest["outcome"] if latest is not None else None
                            latest_pub = latest_outcome.get("publication") if isinstance(latest_outcome, dict) else None
                            if live_reviewing:
                                lock_stack.close()
                                clean.discard(number)
                                result = {
                                    "action": "waiting",
                                    "reason": "本机仍有该 PR 的在途审查进程，禁止按旧回执合入",
                                    "checks": {name: "success" for name in MERGE_CHECKS},
                                    "mergeable_state": states[number]["mergeable_state"],
                                    "queue_head": True,
                                    "review_ready": False,
                                }
                                if armed:
                                    write = "disable"
                                    write_started = True
                                    result.update(self._withdraw(number, True))
                                    if result.get("auto_merge_withdrawn"):
                                        withdrawn.add(number)
                            elif not isinstance(owner, dict) or owner.get("run_id") != expected_run_id:
                                lock_stack.close()
                                clean.discard(number)
                                result = {
                                    "action": "needs-reconcile",
                                    "reason": "head 状态归属已被其他审查 run 接管或缺失，禁止按旧回执合入",
                                    "checks": {name: "success" for name in MERGE_CHECKS},
                                    "mergeable_state": states[number]["mergeable_state"],
                                    "queue_head": False,
                                    "review_ready": False,
                                }
                                if armed:
                                    write = "disable"
                                    write_started = True
                                    result.update(self._withdraw(number, True))
                                    if result.get("auto_merge_withdrawn"):
                                        withdrawn.add(number)
                            elif (latest is None or latest["target"].get("run_id") != expected_run_id
                                    or latest["target"].get("base_sha") != states[number]["base"]
                                    or not self._matches_current_contract(latest)
                                    or not isinstance(latest_outcome, dict) or latest_outcome.get("verdict") != "PASS"
                                    or not isinstance(latest_pub, dict) or latest_pub.get("state") != "success"):
                                lock_stack.close()
                                clean.discard(number)
                                result = {
                                    "action": "waiting",
                                    "checks": {name: "success" for name in MERGE_CHECKS},
                                    "mergeable_state": states[number]["mergeable_state"],
                                    "queue_head": True,
                                    "review_ready": False,
                                }
                                if armed:
                                    write = "disable"
                                    write_started = True
                                    result.update(self._withdraw(number, True))
                                    if result.get("auto_merge_withdrawn"):
                                        withdrawn.add(number)
                            else:
                                clean.discard(number)
                                live = self.github.pr(number)
                                armed = bool(armed or live.get("auto_merge"))
                                if armed:
                                    states[number]["auto_merge"] = True
                                if (live.get("base_ref") != "main" or live.get("base_repo") != REPO
                                        or live.get("base") != states[number]["base"]
                                        or live.get("state", "open") != "open" or live.get("draft", False)):
                                    lock_stack.close()
                                    result = {
                                        "action": "target-moved",
                                        "base_ref": live.get("base_ref"),
                                        "base_repo": live.get("base_repo"),
                                        "base": live.get("base"),
                                        "state": live.get("state", "open"),
                                        "draft": bool(live.get("draft", False)),
                                        "review_ready": False,
                                    }
                                    if armed:
                                        write = "disable"
                                        write_started = True
                                        result.update(self._withdraw(number, True))
                                        if result.get("auto_merge_withdrawn"):
                                            withdrawn.add(number)
                                elif live.get("head") != head:
                                    lock_stack.close()
                                    result = {
                                        "action": "head-moved",
                                        "classified": head,
                                        "now": live.get("head"),
                                        "review_ready": False,
                                    }
                                    if armed:
                                        write = "disable"
                                        write_started = True
                                        result.update(self._withdraw(number, True))
                                        if result.get("auto_merge_withdrawn"):
                                            withdrawn.add(number)
                                elif live.get("mergeable_state") not in ("clean", "unstable"):
                                    lock_stack.close()
                                    result = {
                                        "action": "waiting",
                                        "checks": {name: "success" for name in MERGE_CHECKS},
                                        "mergeable_state": live.get("mergeable_state"),
                                        "queue_head": False,
                                        "review_ready": False,
                                    }
                                    if armed:
                                        write = "disable"
                                        write_started = True
                                        result.update(self._withdraw(number, True))
                                        if result.get("auto_merge_withdrawn"):
                                            withdrawn.add(number)
                                else:
                                    live_checks = self.github.checks(head, bindings)
                                    live_desc = self.github.review_description(head)
                                    expected_desc = latest_pub.get("description")
                                    if (not all(live_checks.get(name) == "success" for name in MERGE_CHECKS)
                                            or not isinstance(expected_desc, str) or not expected_desc
                                            or live_desc != expected_desc):
                                        lock_stack.close()
                                        reconcile_mismatch = (
                                            live_checks.get(REVIEW_CONTEXT) == "success" and live_desc != expected_desc
                                        )
                                        result = {
                                            "action": "needs-reconcile" if reconcile_mismatch else "waiting",
                                            "checks": {name: live_checks.get(name) for name in MERGE_CHECKS},
                                            "mergeable_state": live.get("mergeable_state"),
                                            "queue_head": False,
                                            "review_ready": not reconcile_mismatch and live_checks.get(REVIEW_CONTEXT) == "success",
                                        }
                                        if armed:
                                            write = "disable"
                                            write_started = True
                                            result.update(self._withdraw(number, True))
                                            if result.get("auto_merge_withdrawn"):
                                                withdrawn.add(number)
                                    else:
                                        # 读取完分页 checks 之后、发出 merge 请求之前再次实时核对目标仓库/分支/base/head/草稿状态，
                                        # 防止读取 checks 期间 PR 被改投到未核验的目标分支或切回草稿。
                                        final_live = self.github.pr(number)
                                        armed = bool(armed or final_live.get("auto_merge"))
                                        if armed:
                                            states[number]["auto_merge"] = True
                                        if (final_live.get("base_ref") != "main" or final_live.get("base_repo") != REPO
                                                or final_live.get("base") != states[number]["base"]
                                                or final_live.get("state", "open") != "open" or final_live.get("draft", False)):
                                            lock_stack.close()
                                            result = {
                                                "action": "target-moved",
                                                "base_ref": final_live.get("base_ref"),
                                                "base_repo": final_live.get("base_repo"),
                                                "base": final_live.get("base"),
                                                "state": final_live.get("state", "open"),
                                                "draft": bool(final_live.get("draft", False)),
                                                "review_ready": False,
                                            }
                                            if armed:
                                                write = "disable"
                                                write_started = True
                                                result.update(self._withdraw(number, True))
                                                if result.get("auto_merge_withdrawn"):
                                                    withdrawn.add(number)
                                        elif final_live.get("head") != head:
                                            lock_stack.close()
                                            result = {
                                                "action": "head-moved",
                                                "classified": head,
                                                "now": final_live.get("head"),
                                                "review_ready": False,
                                            }
                                            if armed:
                                                write = "disable"
                                                write_started = True
                                                result.update(self._withdraw(number, True))
                                                if result.get("auto_merge_withdrawn"):
                                                    withdrawn.add(number)
                                        elif final_live.get("mergeable_state") not in ("clean", "unstable"):
                                            lock_stack.close()
                                            result = {
                                                "action": "waiting",
                                                "checks": {name: live_checks.get(name) for name in MERGE_CHECKS},
                                                "mergeable_state": final_live.get("mergeable_state"),
                                                "queue_head": False,
                                                "review_ready": False,
                                            }
                                            if armed:
                                                write = "disable"
                                                write_started = True
                                                result.update(self._withdraw(number, True))
                                                if result.get("auto_merge_withdrawn"):
                                                    withdrawn.add(number)
                                        else:
                                            write_started = True
                                            self.github.merge(number, head)
                                            clean.add(number)
                elif write == "update":
                    clean.discard(number)
                    with ExitStack() as lock_stack:
                        try:
                            # 与合入/审查入口共用同一锁序（in_flight -> pr_lock）并持续持有至 update_branch 返回：
                            # 防止追平把正在运行或刚进入准入的三模型审查的冻结 head 推走。
                            lock_stack.enter_context(self.lane.in_flight_exclusive_lock(number, blocking=False))
                            lock_stack.enter_context(self.lane.pr_lock(number, blocking=False))
                        except (BlockingIOError, EffectPending):
                            lock_stack.close()
                            result = {
                                "action": "behind-waiting",
                                "reason": "PR 在途审查锁或 PR 锁正被其他进程持有，推迟追平",
                                "reviewing": True,
                                "queue_head": True,
                                "review_ready": False,
                            }
                            if armed:
                                write = "disable"
                                write_started = True
                                result.update(self._withdraw(number, True))
                                if result.get("auto_merge_withdrawn"):
                                    withdrawn.add(number)
                        except Exception as error:
                            lock_stack.close()
                            result = {
                                "action": "evidence-insufficient",
                                "reason": f"获取追平审查锁失败：{type(error).__name__}: {error}",
                                "review_ready": False,
                            }
                            if armed:
                                write = "disable"
                                write_started = True
                                result.update(self._withdraw(number, True))
                                if result.get("auto_merge_withdrawn"):
                                    withdrawn.add(number)
                        else:
                            try:
                                live_rows = self.rows()
                            except Exception as error:
                                raise SourceUnreadable("host process table", error) from error
                            if number in reviewing(live_rows):
                                lock_stack.close()
                                result = {
                                    "action": "behind-waiting",
                                    "reason": "本机仍有该 PR 的在途审查进程，推迟追平",
                                    "reviewing": True,
                                    "queue_head": True,
                                    "review_ready": False,
                                }
                                if armed:
                                    write = "disable"
                                    write_started = True
                                    result.update(self._withdraw(number, True))
                                    if result.get("auto_merge_withdrawn"):
                                        withdrawn.add(number)
                            else:
                                live = self.github.pr(number)
                                armed = bool(armed or live.get("auto_merge"))
                                if armed:
                                    states[number]["auto_merge"] = True
                                if (live.get("base_ref") != "main" or live.get("base_repo") != REPO
                                        or live.get("base") != states[number]["base"]
                                        or live.get("state", "open") != "open" or live.get("draft", False)):
                                    lock_stack.close()
                                    result = {
                                        "action": "target-moved",
                                        "base_ref": live.get("base_ref"),
                                        "base_repo": live.get("base_repo"),
                                        "base": live.get("base"),
                                        "state": live.get("state", "open"),
                                        "draft": bool(live.get("draft", False)),
                                        "review_ready": False,
                                    }
                                    if armed:
                                        write = "disable"
                                        write_started = True
                                        result.update(self._withdraw(number, True))
                                        if result.get("auto_merge_withdrawn"):
                                            withdrawn.add(number)
                                elif live.get("head") != head:
                                    self.lane.reconcile_pending_update(number, str(live.get("head") or ""))
                                    lock_stack.close()
                                    result = {
                                        "action": "head-moved",
                                        "classified": head,
                                        "now": live.get("head"),
                                        "review_ready": False,
                                    }
                                    if armed:
                                        write = "disable"
                                        write_started = True
                                        result.update(self._withdraw(number, True))
                                        if result.get("auto_merge_withdrawn"):
                                            withdrawn.add(number)
                                elif live.get("mergeable_state") != "behind":
                                    lock_stack.close()
                                    result = {
                                        "action": "waiting",
                                        "mergeable_state": live.get("mergeable_state"),
                                        "queue_head": False,
                                        "review_ready": False,
                                    }
                                    if armed:
                                        write = "disable"
                                        write_started = True
                                        result.update(self._withdraw(number, True))
                                        if result.get("auto_merge_withdrawn"):
                                            withdrawn.add(number)
                                elif armed:
                                    lock_stack.close()
                                    result = {
                                        "action": "behind-waiting",
                                        "mergeable_state": live.get("mergeable_state"),
                                        "queue_head": True,
                                        "review_ready": False,
                                    }
                                    write = "disable"
                                    write_started = True
                                    result.update(self._withdraw(number, True))
                                    if result.get("auto_merge_withdrawn"):
                                        withdrawn.add(number)
                                elif self.lane.reconcile_pending_update(number, head):
                                    lock_stack.close()
                                    result = {
                                        "action": "behind-waiting",
                                        "mergeable_state": live.get("mergeable_state"),
                                        "queue_head": True,
                                        "update_pending": True,
                                        "review_ready": False,
                                    }
                                    if armed:
                                        write = "disable"
                                        write_started = True
                                        result.update(self._withdraw(number, True))
                                        if result.get("auto_merge_withdrawn"):
                                            withdrawn.add(number)
                                else:
                                    # 在持锁状态下先写待完成追平标记，再发异步 202 的 update-branch：
                                    # 仅在明确收到 4xx 客户端拒绝时清标；5xx、断连或超时均按结果未知保留标记，
                                    # 等待远端 head 变化或 TTL 到期自动解除。
                                    self.lane.record_pending_update(number, head, states[number]["base"])
                                    write_started = True
                                    try:
                                        self.github.update_branch(number, head)
                                    except SourceUnreadable:
                                        raise
                                    except Exception as error:
                                        if _is_definite_client_rejection(error):
                                            self.lane.clear_pending_update(number)
                                        raise
                                    clean.add(number)
                elif write == "disable":
                    write_started = True
                    result = {**result, **self._withdraw(number, True)}
                    if result.get("auto_merge_withdrawn"):
                        withdrawn.add(number)
            except SourceUnreadable as error:  # 写超时：结果不明，本轮余下的写不再做
                if write_started:
                    actions.append({**entry, "action": "write-unknown", "write": write, "reason": str(error)})
                raise
            except Exception as error:  # 写失败或锁内复核异常：清除 clean，不明即撤原生 auto-merge
                clean.discard(number)
                result = {"action": "error", "reason": f"{type(error).__name__}: {error}"}
                if write != "disable":
                    try:
                        result.update(self._withdraw(number, armed))
                    except SourceUnreadable as timeout:  # 撤销也超时：这一行先记下再整轮作废
                        actions.append({**entry, **result, "auto_merge_withdrawn": False,
                                        "withdraw_error": str(timeout)})
                        raise
            actions.append({**entry, **result})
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
    lane = ExternalReview(None)
    return ServeRound(Sweep(GhCli(), lane, spawner(private_key), max_running=max_running, auto_merge=auto_merge,
                            sync=fetcher(lane.source)))


def spawner(private_key: Path) -> Spawn:
    def spawn(number: int, attempt: int, head: str, log: Path) -> int:
        log.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
        with open(log, "ab", opener=lambda p, f: os.open(p, f, 0o600)) as out:
            return subprocess.Popen(run_review_command(number, attempt, head, private_key), stdin=subprocess.DEVNULL,
                                    stdout=out, stderr=out, start_new_session=True,
                                    cwd=Path(__file__).resolve().parents[1]).pid
    return spawn


def run_review(argv: list[str], github: GitHubPort | None = None) -> int:
    """子进程入口：先核对 PR 仍是决策时的 head，再交给 external_review review-pr（身份由它负责）。"""
    parser = argparse.ArgumentParser(prog="pilot1742.review_sweep run-review")
    parser.add_argument("--pr", required=True, type=int)
    parser.add_argument("--attempt", required=True, type=int)
    parser.add_argument("--expect-head", required=True)
    parser.add_argument("--private-key", required=True, type=Path)
    args = parser.parse_args(argv)
    if (github or GhCli()).pr(args.pr)["head"] != args.expect_head:
        print(json.dumps({"pr": args.pr, "action": "head-moved-not-reviewed", "expected": args.expect_head}))
        return 3
    from . import external_review
    return external_review.main(["review-pr", "--pr", str(args.pr), "--attempt", str(args.attempt),
                                 "--expect-head", args.expect_head, "--private-key", str(args.private_key)])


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
