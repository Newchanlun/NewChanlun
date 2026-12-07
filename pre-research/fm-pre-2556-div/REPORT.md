# 票 #2556 研究报告：背驰与极限五处未定问题

## 〇、基线、环境与起点证据复核

- 任务目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-2556-div/`
- 主干基线：`origin/main` 提交 `6657f4e17aa4f9849019fa9c1c6524e2a06dc0f4`（提交时间 `2026-12-07T01:03:36Z`，消息：`fix(formal_math): #2551 run_lake_check.sh 改用 tee 实时流式输出日志并补 T23 行为回归 (#2554)`），已从该提交导出只读 `formal_math` 副本至临时工作区编译。
- 编译器：`Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`，只读 Mathlib 缓存取自 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`（零写入）。
- 编译开关：所有 Lean 文件统一使用 `lean -DautoImplicit=false -DrelaxedAutoImplicit=false`，零 `sorry`、零 `native_decide`、零自定义公理。
- 起点独审证据复核（镜像分支 `wip/fm-pre-research-mirror` 提交 `236b9fb291b0edce99c365d021e1742fc8db86e0`，目录 `pre-research/fm-pre-close-2322-audit/`）：对基线 `6657f4e17aa4f9849019fa9c1c6524e2a06dc0f4` 重新编译 5 份 Lean 文件，全部退出码为 0，日志见 `logs/baseline-audit2322.log`：
  - `Scope.lean`：退出码 0，`Audit2322.last_scope_is_singleton` 依赖公理 `[propext, Classical.choice, Quot.sound]`。
  - `Regression.lean`：退出码 0（含 `stageClock`、`per_layer`、`no_uniform` 等全部定理）。
  - `Internal.lean`：退出码 0，`Audit2322.internal_reachable` 依赖公理 `[propext, Classical.choice, Quot.sound]`。
  - `Lemmas.lean`：退出码 0。
  - `inventory/CloseoutWitnesses.lean`：退出码 0，6 条见证与定理全部依赖 `[propext, Classical.choice, Quot.sound]`。
- 引文核验口径：硬证据只认博文正本 `docs/chanlun/text/blog/`（109 课），按 `docs/agents/doctrine-rules.md` 核对行号、逐字文本、正文界（`---------↑正文---------` 之前）与行首注及行内注；答疑区及旧教义文件仅作二级旁证并单列标注。

---
