# 从段列序型得到整塔同构

已有两条端点序型相同的交替段列，直接导入 [Signal 的结构入口](../StructIso.lean)，无需引入期权模型：

```lean
import ChanLab.Proved.Signal.StructIso

open Chan.Defs.Alt Chan.Defs.Level ChanLab.Signal

example {P Q : Type} [LinearOrder P] [LinearOrder Q] (dir : CoarseDirPolicy)
    {xs : AltSeq P} {ys : AltSeq Q} (h : SameSegOrderType xs.items ys.items) :
    TowerStructIso RRule dir xs ys :=
  ChanLab.Signal.towerStructIso_carry_default_of_sameSegOrderType dir h
```

这里的 `RRule` 是默认九段规则。结论包含第 0 层结构同构和逐层规范切点表相等；逆向不成立，见[两段反例](../../../Refuted/Signal/StructIsoImpliesOrderType.lean)。要换用主线小模型，`segEnd_eq_segPrice` 逐项对齐四种价格，`sameSegOrderType_iff_smallModel` 转换序型条件。

## 从比价代码改用纯结构入口

下表的 `Ratio` 指 `ChanLab.Option.Ratio`，`Signal` 指 `ChanLab.Signal`。旧客户端可以继续只导入 `ChanLab.Proved.Option.RatioStructIso` 或 `ChanLab.Proved.Signal.OrderInvariance`。改用 Signal 时，贪心定理把 `pol` 放在 `f` 之前，深度零分解把 `pol` 放在 `laws` 之前：

| 原 Ratio 调用 | Signal 调用 |
|---|---|
| `IsEmbDecomp (A := P) (B := Q) f d e` | `IsEmbDecomp (P := P) (Q := Q) f d e` |
| `greedyCenters_mapEmb f pol xs lo hi` | `greedyCenters_mapEmb pol f xs lo hi` |
| `greedyCenters_dual pol xs lo hi` | `greedyCenters_dual pol xs lo hi` |
| `decompAtDepth0?_mapEmb_isEmbDecomp laws pol f origin xs` | `decompAtDepth0?_mapEmb pol laws f origin xs` |
| `decompAtDepth0?_dual_isDualDecomp laws pol origin xs` | `decompAtDepth0?_dual pol laws origin xs` |
| `structIso_of_mapEmb laws f xs` | `ChanLab.Signal.structIso_of_mapEmb laws f xs` |

**两份原生证书，共用证明。** 旧代码按 `A/B` 或 `P/Q` 构造、消去 `IsEmbDecomp`，`lab.py impact` 按真实内核名查询。因此保留两个七字段结构及各自的构造器和消去器，不能把一个名字当作另一个的别名。只在要换证时导入 [`ChanLab.Proved.Option.RatioSignal`](../../Option/RatioSignal.lean)，用全名 `ChanLab.Option.Ratio.certificate_iff_signal.mp h` 从 Ratio 转到 Signal，`.mpr h` 反向转换。两边同用时把证书和贪心定理写成全名。

- [Transport](Transport.lean) 只证明一次贪心中枢和认证的对应。深度零的 `mapZero` 收到哪边的 `.mk`，就把七项事实装进哪边的证书。
- [Readout](Readout.lean) 按读数所需的字段传递阶段、三类点和震荡点。一类点和二类点强弱另需两边的力度判定逐项相同，不能只凭序型推出。
- [Lift](Lift.lean) 给出八个用全名调用的 `protected` 定理。旧 Ratio 同名定理转调它们，旧短名仍可用。[固定篮子换成分](../../Fin/Xidx/Weights.lean)的 `repricedIso` 直接调 Signal；[比价单调性](../../Option/RatioMonotone.lean)仍从原入口调用。

## 折线选择会改变来源坐标

用 [`ChanLab.Proved.Tower.Polyline`](../../Tower/Polyline.lean) 比较两条价格带时，两边用同一个构造器。以 `[4,4,1,3]` 为例：

- `segsOfPts` 保留同价首段，方向向下，三段来源依次为 `(0,1)、(1,2)、(2,3)`。[F4 的两个见证](../../Fin/Pricing/StructuralCounterexamples.lean)都对原始有理价格用它。
- `segsOfPricesNat` 跳过同价首段，余下两段来源均为 `(0,1)`。[`stockNoSeed3` 等期权对照样本](../../Option/RatioWitnesses.lean)仍用它。

## #2770 迁移清单

[逐项表](Migration.tsv)列出原五模块的 172 个手写声明、`Signal.OrderInvariance` 的 70 项、两批新增声明和改用纯入口的 `repricedIso`。现名或现模块栏的 `=` 表示沿用旧值；`—` 表示该栏不适用。末栏只列旧声明直接调用的新增实现。私有名供台账定位，不是调用入口。

| [冻结清单 §四](https://github.com/Newchanlun/NewChanlun/blob/1bd12311292960bc7e26a51d00e8499a534b8e72/tracks-batch1/rulings/ruling-2761-r2.md#L87-L114) | 实际落点 |
|---|---|
| A | P0a 将 23 项移入 [Core](Core.lean)，两项移入 `Refuted.Signal`。其余 40 项保留 Ratio 全名和宿主；P0b 中 34 项直接使用共享证明。 |
| B | P0a 将 4 个折线工具、27 个结构见证及辅助、18 个 GG 声明分别移至 `Tower.Polyline`、[`Signal.StructIsoWitnesses`](../StructIsoWitnesses.lean)、[`Tower.GGRewrite`](../../Tower/GGRewrite.lean)。两个 Tower 反例直接导入 GG；`mkSegOf`、`zigzagSnocStep` 只供原期权文件使用。 |
| C | `Base.OrderInvariance`、`Signal.OrderInvariance`、`Base.KlineExpiryBounds`、`Tower.PostDepartureCoreShift`、`Refuted.Tower.Z5ScanCoreShiftUp` 原位，不迁入 Fin。`Signal.OrderInvariance` 中 36 项直接使用共享证明，X3.1 指定的 `kline_sameOrderType_full_invariance` 仍由原模块提供；[`OptionGreeksModel`](../OptionGreeksModel.lean) 直接调用它。 |
| D | 期权定价、CRR、期限和比价样本、其余 8 个 `Refuted.Option` 模块维持原入口；`OptionCheck`、`OptionRatioCheck` 仍是工具。 |

P0a（#2771）迁位的 74 个声明中，30 条台账换名、换模块并改归 Signal，15 条 GG 台账仅换模块，另增两条主线桥。P0b 以 `da3d848036` 的 2,452 条为底，保留原行、原序和来源，只增 41 条：Transport 17、Readout 14、Lift 9、双向换证 1。另两个新定义 `embULift`、`segULift` 不单独记账。
