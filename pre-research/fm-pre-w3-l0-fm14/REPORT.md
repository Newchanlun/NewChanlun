# #2592 FM-14 甲组第一级证明报告

- 分支：`proof/fm14-symmetry-basics`
- 头提交：`fc0332a9b0abd4a886b66f27edc6fdbe36b5ba33`
- 基线提交：`4f151271be6c716cac7cea797d02f02b5a54b4cd`
- 冻结文件：`pack/w3-stmts/Fm14Frozen.lean`（提交 `907fe04797fb00ff48ff659ed9ff2a50e3008b4b`，SHA-256 `c1e6447015d40c83dcac1f26e6928481752b55ac07d8603f97ca8da83654a7d7` 核对一致）
- 入库文件：`formal_math/Chan/Proofs/SymmetryBasics.lean`（单模块，466 行，未拆文件）
- 乙类移植来源：`wip/fm-pre-research-mirror` 提交 `de1fe80ac634fc0fe6041d44e10089a94492e7db`，目录 `pre-research/fm-pre-w3-cex-fm14/`（`gpt-6.2-astra` 草稿）
- 依赖方式：检出前检查空间，macOS 根卷可用 10 GiB（不足 12 GiB），Orb `/var/tmp` 可用 11 GiB，未向 Orb `/var/tmp` 复制副本，将只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 以只读符号链接挂给 `formal_math/.lake/packages`，构建未写入金源，未编译 Mathlib
- 全包构建：`lake build --wfail` 退出码 0（3804 jobs）
- 静态预检：`python3 -I formal_math/verification/precheck/precheck.py` 退出码 0（`PRECHECK GREEN OK fc0332a9b0abd4a886b66f27edc6fdbe36b5ba33 role=proof`；首次运行因 `--filter=blob:none` 缺 `.github/workflows/formal-math.yml` 报 `PRECHECK FAULT GIT ... 对象缺失`，拉取该单对象后重跑通过）
- 内核签名一致性核对：`CompareEnv.lean` 逐条比对 8 个辅助定义与 32 条定理的 `levelParams`、完整 `Expr` 类型（含绑定元名称与显隐）、定义体与对外暴露状态以及定理依赖公理，结果 `EXACT_MATCH_OK`

## 统计

- 甲类：27 / 27 证出
- 乙类：5 / 5 移植成功
- 未证出：0 条

## 逐条结果

| 序号 | 定理名 | 类别 | 结果 | 证明行数 | 轮次 |
|---:|---|---|---|---:|---:|
| 1 | `dualBar_injective` | 甲 | 证出 | 4 | 2 |
| 2 | `dualBar_dualBar` | 甲 | 证出 | 2 | 1 |
| 3 | `dualBar_contains` | 甲 | 证出 | 2 | 1 |
| 4 | `dualBar_gapUp` | 甲 | 证出 | 1 | 1 |
| 5 | `dualBar_gapDown` | 甲 | 证出 | 1 | 1 |
| 6 | `dualBar_strictUp` | 甲 | 证出 | 2 | 1 |
| 7 | `dualBar_strictDown` | 甲 | 证出 | 2 | 1 |
| 8 | `emb_injective` | 甲 | 证出 | 2 | 1 |
| 9 | `emb_strictMono` | 甲 | 证出 | 2 | 1 |
| 10 | `mapBarEmb_injective` | 甲 | 证出 | 4 | 1 |
| 11 | `mapBarEmb_id` | 甲 | 证出 | 2 | 1 |
| 12 | `mapBarEmb_comp` | 甲 | 证出 | 1 | 1 |
| 13 | `mapBarEmb_dualBar` | 甲 | 证出 | 1 | 1 |
| 14 | `mapBarEmb_eq_mapBar` | 甲 | 证出 | 1 | 1 |
| 15 | `mapBarEmb_contains` | 甲 | 证出 | 1 | 1 |
| 16 | `mapBarEmb_gapUp` | 甲 | 证出 | 1 | 1 |
| 17 | `mapBarEmb_gapDown` | 甲 | 证出 | 1 | 1 |
| 18 | `mapBarEmb_strictUp` | 甲 | 证出 | 1 | 1 |
| 19 | `mapBarEmb_strictDown` | 甲 | 证出 | 1 | 1 |
| 20 | `mapBarEmb_strictAbove` | 甲 | 证出 | 1 | 1 |
| 21 | `mapBarEmb_strictBelow` | 甲 | 证出 | 1 | 1 |
| 22 | `sameOrderType_refl` | 甲 | 证出 | 7 | 1 |
| 23 | `sameOrderType_symm` | 甲 | 证出 | 4 | 1 |
| 24 | `sameOrderType_trans` | 甲 | 证出 | 9 | 1 |
| 25 | `sameOrderType_map_emb` | 甲 | 证出 | 6 | 1 |
| 26 | `sameOrderType_overlaps` | 甲 | 证出 | 5 | 2 |
| 27 | `sameOrderType_overlapsList?` | 甲 | 证出 | 23 | 2 |
| 28 | `compress_sameOrderType` | 乙 | 移植成功 | 14 | 1 |
| 29 | `common_bar_model` | 乙 | 移植成功 | 48 | 1 |
| 30 | `bar_natural_invariant` | 乙 | 移植成功 | 2 | 1 |
| 31 | `small_model_reduction` | 乙 | 移植成功 | 4 | 1 |
| 32 | `nonnatural_witness` | 乙 | 移植成功 | 1 | 1 |
