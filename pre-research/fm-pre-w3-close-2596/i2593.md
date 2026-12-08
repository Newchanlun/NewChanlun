Part of #2293

## 目标

总计划第 2.4 节把 M4（`Chan/Defs/Alt`：`Basic.lean`、`CutChain.lean`、`Zigzag.lean`）归 FM-15。该模块的声明已随 #2296 的交付进入主干并入声明锁：主干 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4` 上，`formal_math/statement-lock.json` 里以 `Chan.Defs.Alt.` 开头的条目有 183 个。本票把模块卡片列的定理证出来，把反例与见证入库。

## 待证清单

下列各项是目标，不是已证事实。来源：总计划第 2.5 节 M1、M4 卡片（本机 `/home/workspace/fm/FM-MASTER-PLAN-v2.md`，SHA-256 `051c25e62759ac4a01204dec6e3d054d334dd08cc717e677989e67e54c48447b`）；#2296 计划附录 r2 第三节（本机 `/home/workspace/fm/w2-2296-plan-appendix.md`，SHA-256 `881a1cc7673c7d9462ee6eb90cf8ab38b7f5e488a439140b05f2b5bff9633292`，该附录自述是规划稿，不属 #2296 封闸的受审面）。

甲组，读 `CutChain.lean` 的声明（该文件只导入 Mathlib）：

1. 切点链诱导层状族：由 `NestedCuts` 各行相邻切点构成的左闭右开块满足 `Laminar`。
2. 多级地址唯一：`MultiAddress` 在每一层给出的块号，是该层里包含该底层位置的块中唯一的一个。
3. 每块至少三段时，第 n 级的块数不超过底层段数除以 3 的 n 次方。

乙组，读 `Seg` 的字段：

4. `dualSeg`、`dualAltSeq` 是对合；`AltSeq.mapEmb` 与 `dualAltSeq` 保持长度与相邻反向关系。
5. 折线到方向交替区间序列的嵌入保持重叠、中枢与第三类事件（M4 卡片）。`Zigzag.toAltSeq` 是取子类型的值，这一句照字面在定义上成立；立项时改写成有内容的陈述（折线上按端点写的经典判据与按区间写的主干判据一致）。
6. 折线上三段之交等于首末两段之交（M1 卡片，对应 `020:54` 用两个同向段定义 ZG 与 ZD）。
7. 形态谓词不依赖来源跨度的具体数值，只依赖先后次序。
8. 反例（M4 卡片）：偶数段分组破坏方向交替；端点不是极值的线段序列上，「第四个转折点不低于第一个」这个折线判据失效。

## 次序

甲组先做。乙组等 #2296 冻结输入汇总第 3 条（`F2`，是否收紧 `Decomposition` 的收笔字段）出结论后再做：该条有一个候选是把收笔下沉为段的字段，会改 `Chan/Defs/Alt/Basic.lean` 的 `Seg`。

## 主干现状（`e9407b8b70`，2026-12-07 检索）

- `formal_math/Chan/Defs/Alt/Zigzag.lean` 第 32 行有 `Zigzag.toAltSeq_injective`。
- `formal_math/ChanTest/Fm10bParity.lean` 第 133 行的 `O1`，`formal_math/Chan/Proofs/DirectionReadersStructure.lean` 第 974 行的 `tower_open_close_iff_odd` 与第 1086 行的 `tower_seam_alternates`，与第 8 项的偶数段分组同题或相邻，立项时核对是否直接引用。
- `formal_math/Chan/Proofs/SameLevelSearchLead.lean` 第 1146 行 `zigzag_firstSeedFrom_le_succ`、第 1166 行 `zigzag_firstSeedFrom_isSome_iff`。
- `formal_math/Chan/Proofs/CanonicalTowerBase.lean` 第 500 行 `cutChain_eq_of_marks`、第 504 行 `nestedCuts_eq_of_map_marks`。
- `formal_math/ChanTest/Closeout2320Regressions.lean` 有具体数据上的见证：`w4_empty_direction`（第 145 行）、`w5a_non_extremal_joint`（第 157 行）、`w5b_unique_lift`（第 166 行）、`w7_empty_and_reversed_blocks`（第 173 行）、`w6_non_zero_anchored_nested`（第 660 行）。
- 在 `Chan/Proofs`、`ChanTest`、`Chan/Audit/Math`、`Chan/Audit/Separation` 四个目录里检索 `MultiAddress`，没有命中。
- 立项时逐项对照主干，上面的检索不替代那一步。

## 依赖

总计划第 5.2 节写 FM-15 依赖 FM-12。乙组另等 #2296 第 3 条的结论（见「次序」）。

## 做法

本票承接八步（总计划第 3.3 节）里的第 7、8 步；模块的声明已入锁，本票不改 `Chan/Defs/`。

1. **立项。** 主控把上面每一项写成 Lean 陈述（先以命题定义的形式过类型检查），贴在本票评论里。与主干已有定理同题的，直接引用主干定理，不另证。
2. **反例先行（总计划第 3.5 节）。** 非作者对每条陈述做有界穷举找反例、跑平凡战术探针（标为实质的定理若被 `simp` 或 `decide` 一步证完，先查陈述是否空洞）。搜到反例的陈述退回第 1 步，反例入 `ChanTest/`。
3. **冻结陈述。** 过了第 2 步的陈述清单连同 SHA-256 贴在本票评论里。此后证不出不改陈述，交不可证报告（总计划第 3.8 节的模板）。
4. **证明。** 按总计划第 3.8 节的阶梯逐级升档，每一级至多试两次，只重跑失败的；各级执行者写在本票的开工评论里。每一级的尝试数与通过数记在本票，供 W3 的流程校准用。
5. **证明后审计。** 非作者确认入库定理的类型与冻结清单一致、没有禁用构造。
6. 证明进 `formal_math/Chan/Proofs/`，见证与反例进 `formal_math/ChanTest/`，分支角色 `proof`。发现受锁声明本身有问题时不改声明，登记到 #2296。

## 验收

- 待证清单每一项有结论：定理（全限定名）、反例（内核见证），或未决（附不可证报告）。
- 入库 PR 的七步闸门通过；零 `sorry`、零 `native_decide`、零自定义公理。
- 非作者独立核验给出绑定 `head_sha`、`base_sha`、`base_branch` 与 `git patch-id --stable` 的 `PASS` 或 `PASS+NOTES` 后，由主控按 `.agents/playbooks/shipping.md` 合入。
- 各级尝试数与通过数贴在本票。
- 需要动 `formalization.yaml` 或 `HISTORY.md` 的登记，由 `decl` 角色的收尾 PR 做（FM-12 至 FM-15 四张票合成一批）。

