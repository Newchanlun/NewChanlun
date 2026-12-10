## 交付记录（主控）

三张 PR 都已合入 `main`，每张都经非作者独立验收（`gpt-6.2-astra`）绑定精确版本后合入，验收记录在各自的 PR 评论里。

| PR | 角色 | 主干提交 | 内容 |
|---|---|---|---|
| #2537 | `decl` | `e1fa810862` | `Chan/Hypotheses/Dynamics.lean` 删 `DivReturnsToCenterStmt`，增显式经验假设 `DivReturnsToCenterHyp`；语句锁删 1 键增 1 键；台账 B-17 改写。 |
| #2541 | `proof` | `f73957fa9f` | 新增 `Chan/Proofs/DynamicsCrossing.lean`（五条定理）与 `ChanTest/DynamicsCrossingWitnesses.lean`（四个见证）。 |
| #2543 | `decl` | `26548e43b2` | 台账 B-17 的证据出处改指主干声明，补回 `DivCrossedCore`、`DivTouchedCore` 两个确认函数的名字。 |

主干现在的状态：

- B-17 的命题是 `Chan.Hypotheses.DivReturnsToCenterHyp`：给定的背驰判据与最近枢配准成立时，离开时刻之后存在严格更晚的时刻，价格越过或触及离开侧核沿。它是经验假设，不带推力或回复前件。
- 它不由主干定义推出：盘整背驰与两中枢趋势背驰各有一个反模型（`wit_consol_refutes_divReturnsToCenterHyp`、`wit_trend_refutes_divReturnsToCenterHyp`）。它也不是只能空真成立（`wit_active_agreement`）。反模型的读层器与分析器是为给定前缀构造的，结论是主干接口上没有这条普遍蕴含，不是行情上的失败率。
- 推力衰竭（对某个预算）加一致正回复是越沿的一组充分条件（`crossing_of_exhaustion_pullback_budget`、`divReturnsToCenterHyp_of_exists_exhaustion_pullback`），不是必要条件（`wit_crossed_without_budget`）。

照结论没有做的：

- 三种经推力预算的桥接假设没有入主干，定义、蕴含链与分离见证留在本票的研究与独审目录。
- `033:26` 的局部比较候选没有接到价格路径上的越沿事件，登记为未接通。
- `029:16` 的趋势背驰三种结局不在本票范围。实盘样本的回归没有做。
- 「旧命题可证」随旧声明删除而没有主干定理与之对应，出处是 #2478。

过程里被拦下并改掉的：草案漏列不经推力预算的候选（独审补上）；主控的结论草稿两轮被挡（一句把三种桥说成给新假设提供充分条件的更强假设，实际一般输入上互不可比；一处计数写错）；#2541 一轮被挡（见证模块文档把同批入库的定理说成主干已有；一条文档串缺时间范围）。公开定理的陈述没有因返修而改弱。

本票关闭。

