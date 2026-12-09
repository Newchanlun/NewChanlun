# FM-33（#2696）主配置补充陈述证明报告

## 结果

证出 1/1：`Chan.Proofs.SegmentBasics.fm33_segmentTrace_main_confirmed_iff_has_successor_of_pos` 在 Lean 4.36.0 内核中完整证出，同时将无前提证否见证 `ChanTest.SegmentBasicsMainRefutation.refute_fm33_segmentTrace_main_confirmed_iff_has_successor` 按冻结件原样入库，零修改通过构建。

## 证明概要

1. 利用 `segmentTrace_main_wellformed` 与 `segmentTrace_main_eq_modelSegmentTrace`，反向蕴涵（存在后继段则当前段已确认）直接由 `ss.dropLast` 性质给出，正向蕴涵（已确认段必有后继段且首尾相接、方向相反）归约到证明 `modelRowTrace pens start` 的末行必满足 `endedBy = none`。
2. 对 `modelWalk` 施燃料归纳（`modelWalk_last_unconfirmed`），核心不变量为每笔严格正宽（`p.range.lo < p.range.hi`）在主配置单步约化中保持不变：
   - 首笔并入 `modelCutAt` 经 `landIdx_not_adv_of_getElem` 与 `modelCutAt_apply_pos` 保持严格正宽。
   - 确认笔单次闭包含并入 `editConfirmOnce` 经 `editConfirmOnce_pos` 保持严格正宽（闭包含下被吞并的同向笔严格正宽保证拼接结果仍严格正宽）。
3. 每次确认后的新工作列首三笔在无缺口（`mid' = []` 与 `mid' ≠ []` 两支）及第二种情况（`r ≠ .noGap`）下均满足第二笔止价未沿原段方向越过首笔起价；由统一三笔引理 `segmentOfPens_triple_isSome` 证得首三笔必有公共交且第三笔止价沿新段方向严格推进，从而 `openRow 0 0` 必返回 `some`，下一轮 `modelWalk` 必非空，归纳得末行未确认。

## 核验记录

- 分支与头提交：`proof/fm-w4-fm33main`，`ae599e8f95ea54578d1ea555fbfee77b40ffebd8`
- 冻结件核对：
  - 任务书 `L1-FM-33-main.md` SHA-256：`2e4229acbe3ea70df01b68cc37c57987d461e98f2a919595a1af2c74aad30b6c`
  - `Fm33MainSuppFrozen.lean` SHA-256：`7f5875b1dfb755f2c0346a54837de32726b8b0943b046461bbee4381ab99662f`
  - `Fm33MainRefutation.lean` 与入库件 `formal_math/ChanTest/SegmentBasicsMainRefutation.lean` SHA-256：`171544f310bccf867f0906d981139ba0bd896c9ce706cbcb7d2b3b71e4c8fac7`
- 文件行数：
  - `formal_math/Chan/Proofs/SegmentBasicsMain.lean`：651 行（其中私有辅助引理与主定理证明体共 622 行，主定理证明体 52 行）
  - `formal_math/ChanTest/SegmentBasicsMainRefutation.lean`：53 行（原样入库，零修改）
- 构建校验：`lake build Chan.Proofs.SegmentBasicsMain ChanTest.SegmentBasicsMainRefutation --wfail` 通过（1907 jobs，零告警零错误）
- `#print axioms` 结果：
  - `Chan.Proofs.SegmentBasics.fm33_segmentTrace_main_confirmed_iff_has_successor_of_pos`：`[propext, Classical.choice, Quot.sound]`
  - `ChanTest.SegmentBasicsMainRefutation.refute_fm33_segmentTrace_main_confirmed_iff_has_successor`：`[propext, Classical.choice, Quot.sound]`
- 只读依赖卸载：已从 `/var/tmp/fm-pre-w4-l1-fm33main/repo/formal_math/.lake/packages` 卸载并核验无残留挂载。
