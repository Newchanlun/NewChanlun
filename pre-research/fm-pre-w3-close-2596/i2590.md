Part of #2293

## 目标

总计划第 2.4 节把 M0（`Chan/Defs/Order/Bar`）与 M1（`Chan/Defs/Order/IntervalAlg`）归 FM-12。两个模块的声明已随 #2296 的交付进入主干并入声明锁：主干 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4` 上，`formal_math/statement-lock.json` 里以 `Chan.Defs.Order.` 开头的条目有 125 个。本票把模块卡片列的定理证出来，把反例与见证入库。

## 待证清单

下列各项是目标，不是已证事实。来源：总计划第 2.5 节 M1 卡片与第 2.6 节 M0 一行（本机 `/home/workspace/fm/FM-MASTER-PLAN-v2.md`，SHA-256 `051c25e62759ac4a01204dec6e3d054d334dd08cc717e677989e67e54c48447b`）；#2296 计划附录 r2 第三节（本机 `/home/workspace/fm/w2-2296-plan-appendix.md`，SHA-256 `881a1cc7673c7d9462ee6eb90cf8ab38b7f5e488a439140b05f2b5bff9633292`，该附录自述是规划稿，不属 #2296 封闸的受审面）。

1. `overlaps a b` 等价于存在一个价位同时落在两个区间内。
2. `overlapsList a bs` 等价于存在一个价位落在 `a` 与 `bs` 的每一项内（M1 卡片：n 个闭区间有公共部分，当且仅当最大的低点不超过最小的高点）。
3. `hullInterval a bs` 覆盖 `a` 与 `bs` 的每一项，并且含于每一个具有这一性质的区间。
4. `relPos a b` 的返回值满足 `RelPos.Holds a b`；五种情形两两互斥，且至少一种成立。
5. `Quantizer.mapBar` 保持 `overlaps`；对缺口（`gapUp`、`gapDown`）给出不保持的反例。
6. `interInterval` 的成员刻画：一个价位在交区间内，当且仅当它同时在两个区间内。这一项是主控补充的，两份来源里没有。
7. 见证与反例（M1 卡片）：三段首尾相接而公共部分为空；只在一个价位相触算重叠的边界例。

M1 卡片里「折线特例下三段之交等于首末两段之交」要用到 `Zigzag`，列在 FM-15。

## 主干现状（`e9407b8b70`，2026-12-07 检索）

- `formal_math/Chan/Proofs/InterfaceLaws.lean` 有换价与对偶下的搬运引理：`mapBarEmb_overlaps`（第 320 行）、`mapBarEmb_hullInterval`（第 324 行）、`mapBarEmb_overlapsList`（第 340 行）、`relPos_mapEmb`（第 610 行）、`dualBar_overlaps`（第 811 行）、`dualBar_hullInterval`（第 823 行）、`dualBar_overlapsList`（第 839 行）。
- `formal_math/Chan/Proofs/CleanSplitUpper.lean` 第 38、43、48 行有三条 `private` 引理：`hullInterval_contains_init`、`hullInterval_contains_mem`、`hullInterval_hi_le_of_all`。
- 在 `Chan/Proofs`、`ChanTest`、`Chan/Audit/Math`、`Chan/Audit/Separation` 四个目录里检索 `Quantizer`、`interInterval`、`RelPos.Holds`，没有命中。
- 立项时逐项对照主干，上面的检索不替代那一步。

## 依赖

总计划第 5.2 节写 FM-12 依赖 #2296 与 FM-06。FM-06（#2315）已关闭。#2296 还开着；FM-10b 主控线程转述用户 2026-12-07 的选择是「现在开 W3，#2296 并行收尾」，本票据此开工，没有接 #2296 的阻塞边。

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

