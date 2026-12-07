module

public import Chan.Defs.Base.Pen

/-!
# 缠论原典字面版命题：以主干笔定义陈述的两条（B-7）

本模块收载 #2321 裁定 `R-7` 要求归档的两条字面命题。它们的陈述直接引用主干声明
（`Chan.Defs.Base.ValidPenDecomp`、`Chan.Defs.Base.penOnlineState`），因此导入 `Chan.Defs.Base.Pen`；
同目录其余四个模块不导入任何主线模块，二者分开放置。本模块不包含定理证明。
-/

@[expose] public section

namespace Chan.Audit.Literal

/-- B-7 笔划分全称唯一性字面命题（来自 #2321 裁定 R-7，`077:40`）：
对给定笔规则 `r` 与无包含合并 K 线列 `bars`，满足主干声明式合法笔分解谓词
`Chan.Defs.Base.ValidPenDecomp r bars` 的分解至多一个（即任意两条均相等）。
所刻画确切命题：`077:40` 原文未附加相邻局部分型两两成笔的充分前提；
在无该前提的一般无包含序列上，#2321 的见证 `W7c`（首端不同）与 `F6`（同首端）在主干老笔规则
`Chan.Defs.Base.oldPenRule` 上各自给出两条不同的 `ValidPenDecomp` 分解。
引文：[077:40]「因此，在确定笔的过程中，必须要满足上面的条件，这样可以唯一确定出笔的划分。」 -/
def b7_penDecompUniqueLiteral : Prop :=
  ∀ (r : Chan.Defs.Base.PenRule)
    (bars : List (Chan.Defs.Base.MergedBar Int))
    (xs ys : List (Chan.Defs.Base.LocalFractal Int)),
    Chan.Defs.Base.IsInclusionFree bars →
    Chan.Defs.Base.ValidPenDecomp r bars xs →
    Chan.Defs.Base.ValidPenDecomp r bars ys →
    xs = ys

/-- B-7 笔定理「任何的当下」字面命题（来自 #2321 裁定 R-7，`091:28`）：
对给定笔规则 `r`、破平策略 `tie` 与非空无包含合并 K 线列 `bars`，
主干在线笔状态 `Chan.Defs.Base.penOnlineState r bars tie` 存在确定的方向与阶段（不为 `none`）。
所刻画确切命题：`091:28` 原文未排除首个局部分型出现之前的初始阶段；
#2321 的见证 `W8a`（两根上升合并 K 线）非空且无包含，但尚未出现局部分型，
`penOnlineState` 返回 `none`（主干以 `Option PenOnlineState` 显式保留该无状态情形）。
引文：[091:28]「缠中说禅笔定理：任何的当下，在任何时间周期的K线图中，走势必然落在一确定的具有明确方向的笔当中（向上笔或向下笔），而在笔当中的位置，必然只有两种情况：一、在分型构造中。二、分型构造确认后延伸为笔的过程中。」 -/
def b7_penOnlineStateAlwaysSomeLiteral : Prop :=
  ∀ (r : Chan.Defs.Base.PenRule)
    (bars : List (Chan.Defs.Base.MergedBar Int))
    (tie : Chan.Defs.Base.PenTiePolicy),
    Chan.Defs.Base.IsInclusionFree bars →
    bars ≠ [] →
    ∃ s, Chan.Defs.Base.penOnlineState r bars tie = some s

end Chan.Audit.Literal
