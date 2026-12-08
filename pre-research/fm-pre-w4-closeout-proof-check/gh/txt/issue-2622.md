# issue-2622: [task] FM-20 M5 证明：中枢的核与外缘、第三类事件的定位、延伸判据、对偶与换价等变
URL: https://github.com/Newchanlun/NewChanlun/issues/2622

## BODY

Part of #2293

## 目标

总计划第 2.4 节把 M5（`Chan/Defs/Center`）归 FM-20。模块的声明已随 #2296 的交付进入主干并入声明锁：主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b` 上，我用正则从 `formal_math/Chan/Defs/Center/Center.lean` 取出的 23 个顶层声明名（`def`、`abbrev`、`structure`）都在 `formal_math/statement-lock.json` 里。本票把模块卡片与计划附录列的定理证出来，把反例与见证入库。

## 待证清单

下列各项是目标，不是已证事实。来源：总计划第 2.4、2.5、5.2 节（本机 `/home/workspace/fm/FM-MASTER-PLAN-v2.md`，SHA-256 `051c25e62759ac4a01204dec6e3d054d334dd08cc717e677989e67e54c48447b`）；#2296 计划附录 r2（本机 `/home/workspace/fm/w2-2296-plan-appendix.md`，SHA-256 `881a1cc7673c7d9462ee6eb90cf8ab38b7f5e488a439140b05f2b5bff9633292`，该附录自述是规划稿，待证对象是目标，不是已证事实）。

1. 核含于 `zZone` 的外缘，`zZone` 的外缘含于 `zone` 的外缘（附录第四节；M5 卡片「核非空且含于波动区间」）。
2. 深度 0（底层方向交替）上，`zSegs` 是否等于覆盖段里偶数位的那些段：给证明或反例（附录第四节）。
3. `thirdAt` 蕴含 `thirdShapeAt`、时序下界（离开段下标不小于成核起点加 3）与它是首个几何定位（附录第四节）。
4. 同一位置上第三类买与第三类卖互斥（附录第四节）。
5. 一段不延伸某中枢，等价于它整段在核上方或整段在核下方（附录第四节；M5 卡片「延伸判据 020:56 与破坏判据 018:64 在统一等号口径下一致」）。
6. 对偶与换价等变（附录第四节）。主干已有的见下一节；本票补齐缺的（例如 `zone`、`destroyed`、`CanSeedCenter` 两个方向的等变，立项时逐个核）。
7. M5 卡片的条件命题「若震荡结束，则结束处必有某个次级震荡越出中枢区间」：立项时先定它在现行声明上的陈述形状，定不出来就在本票登记为未决并写明缺什么。
8. 判例与见证（M5 卡片）：回抽恰好触及核边界时归核内震荡的回归例（`054:24`）。卡片里「`020:60` 字面含等号，字面版进 `Literal/`」属审计线，不在本票。

## 主干现状（`37cb70ab3d`，2026-12-08 检索）

- `formal_math/Chan/Proofs/InterfaceLaws.lean` 有换价下的 `centerMapEmb_start`（第 384 行）、`centerMapEmb_core`（386）、`centerMapEmb_cover`（391）、`centerMapEmb_stop`（394）、`window?_mapEmb`（409）、`zSegs_mapEmb`（567）、`zZone_mapEmb`（577）、`thirdShapeAt_mapEmb`（644）、`firstShapeIndex?_mapEmb`（664）、`thirdAt_mapEmb`（671）、`departureIndex?_mapEmb`（676）；对偶下的 `dual_start`（862）、`dual_core`（864）、`dual_cover`（868）、`dual_stop`（870）、`window?_dual`（874）、`zSegs_dual`（1030）、`zZone_dual`（1045）、`thirdShapeAt_dual`（1123）、`firstShapeIndex?_dual`（1143）、`thirdAt_dual`（1150）、`departureIndex?_dual`（1155）。
- `formal_math/Chan/Audit/Separation/CenterChoice.lean` 有 `firstShapeCases`（第 99 行）与 `coreBounds_of_mem`（第 179 行）；`formal_math/Chan/Proofs/AltBasics.lean` 有 `zigzag_thirdEvent_iff`（第 417 行）。
- 用定理名检索 `Chan/Proofs`、`ChanTest`、`Chan/Audit`，没有命中第 1 至 5 项的同题定理。这次检索只按名字找，立项时逐项对照主干，检索不替代那一步。

## 依赖

总计划第 5.2 节：FM-20 依赖 FM-12（#2590）、FM-15（#2593），两票已关闭。计划附录批次表批 1 的进入条件是批 0 关闭，#2590 至 #2593 与 #2296 均已关闭。

## 做法

本票承接八步（总计划第 3.3 节）里的第 7、8 步，不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。走法沿用 W3（#2590 至 #2593、#2596）：

1. **立项。** 主控把待证清单每一项写成 Lean 陈述（`theorem … := by sorry`，本机过类型检查），贴在本票评论里。与主干已有定理同题的，直接引用主干定理，不另证。
2. **反例先行（总计划第 3.5 节）。** 非作者对每条陈述做有界穷举找反例、跑平凡战术探针、读陈述；穷举域要包含字段乱填但仍合法的输入。阻断清单封闭：有反例、前提不可满足、与票面对应项的意思不符、类型检查不过。搜到反例的陈述退回第 1 步，反例入 `ChanTest/`。
3. **冻结陈述。** 过了第 2 步的陈述文件进只放冻结件的孤立分支，SHA-256 贴在本票评论里。此后证不出不改陈述，交不可证报告（总计划第 3.8 节的模板）。
4. **证明。** 三级阶梯（用户 2026-12-07 在 W3 线程选定）：第一级 Mac 上 `gemini-4-neon`（`thought_level` 取 `high`）把冻结陈述跑一遍；第二级 Mac 上 `gpt-6.2-astra`（`reasoningEffort` 取 `xhigh`）只跑第一级失败的；第三级主控在本机串行；仍证不出交不可证报告。每一级至多试两次。各级尝试数与通过数记在本票。
5. **证明后审计。** 主控用脚本比对入库定理的签名与冻结件，本机编译，查 `#print axioms` 与禁用构造。
6. 证明进 `formal_math/Chan/Proofs/`，见证与反例进 `formal_math/ChanTest/`，分支角色 `proof`。发现受锁声明本身有问题时不改声明，在本票登记；确需新增受锁声明时从八步的第 1 步走，只增不改，开 `decl` 角色的 PR 之前在本票留评论。

## 验收

- 待证清单每一项有结论：定理（全限定名）、反例（内核见证），或未决（附不可证报告）。
- 入库 PR 的七步闸门通过；零 `sorry`、零 `native_decide`、零自定义公理。
- 非作者独立核验给出绑定 `head_sha`、`base_sha`、`base_branch` 与 `git patch-id --stable` 的 `PASS` 或 `PASS+NOTES` 后，由主控按 `.agents/playbooks/shipping.md` 合入。
- 各级尝试数与通过数贴在本票。
- 关票前发结论对账评论（起草、非作者核对、发布）。
- 需要动 `formalization.yaml` 或 `HISTORY.md` 的登记，由 `decl` 角色的收尾 PR 做，同批的票合成一批。


## COMMENTS

### Comment 1 | https://github.com/Newchanlun/NewChanlun/issues/2622#issuecomment-7501292734 | 2026-12-08T00:57:42Z | xy7365527-lang
## 立项：陈述草稿（73 条）

主控起草，基线主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`，本机断网沙箱里 `lake env lean` 过类型检查（证明体是 `sorry` 占位）。文件名 `Fm20Stmts.lean`，SHA-256 `b8b8fb80c2fb535ad2af07403afd71bd371df094dbd0a1c635dfdd6290ba3b17`（对下面代码块的内容，结尾一个换行）。这是草稿，等反例先行之后才冻结。

对应票面待证清单：第一节对第 1 项，第二节对第 2 项，第三节对第 3 项，第四节对第 4 项，第五节对第 5、7 项与第 8 项的一般形式，第六节对第 6 项里主干缺的部分。主干已有的同题定理（`Chan.Proofs.InterfaceLaws` 里的 `centerMapEmb_*`、`dual_*`、`zSegs_*`、`zZone_*`、`thirdShapeAt_*`、`firstShapeIndex?_*`、`thirdAt_*`、`departureIndex?_*`、`window?_mapEmb`、`window?_dual`，`Chan.Proofs.CleanSplitBase` 里的 `canSeedCenter_mapEmb`、`canSeedCenter_dual`）不重列。

```lean
module

public import Chan.Proofs.InterfaceLaws

@[expose] public section

namespace Chan.Proofs.CenterBasics

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order Chan.Defs.Path
open Chan.Proofs.InterfaceLaws

variable {P Q : Type _} [LinearOrder P] [LinearOrder Q]

/-! ## 辅助定义 -/

/-- 取第 0、2、4 等偶数位的项。 -/
def evens {α : Type _} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: t => a :: evens t

/-! ## 一、核与两种外缘 -/

theorem zone_core (z : Center P) : z.zone.core = z.core := by sorry

theorem zZone_core (z : Center P) : z.zZone.core = z.core := by sorry

theorem seed_contains_core (z : Center P) :
    z.a.range.contains z.core ∧ z.b.range.contains z.core ∧ z.c.range.contains z.core := by sorry

theorem cover_overlaps_core (z : Center P) : ∀ s ∈ z.cover, overlaps z.core s.range := by sorry

theorem zone_hull_eq (z : Center P) :
    z.zone.hull = hullInterval z.core (z.cover.map (·.range)) := by sorry

theorem zZone_hull_eq (z : Center P) :
    z.zZone.hull = hullInterval z.core (z.zSegs.map (·.range)) := by sorry

theorem zone_hull_eq_cover_hull (z : Center P) :
    z.zone.hull = hullInterval z.a.range ((z.b :: z.c :: z.more).map (·.range)) := by sorry

theorem zone_hull_contains_cover (z : Center P) :
    ∀ s ∈ z.cover, z.zone.hull.contains s.range := by sorry

theorem zZone_hull_contains_zSegs (z : Center P) :
    ∀ s ∈ z.zSegs, z.zZone.hull.contains s.range := by sorry

theorem zZone_hull_contains_core (z : Center P) : z.zZone.hull.contains z.core := by sorry

theorem zone_hull_contains_zZone_hull (z : Center P) : z.zone.hull.contains z.zZone.hull := by sorry

theorem zone_hull_minimal (z : Center P) (b : Bar P) (h : ∀ s ∈ z.cover, b.contains s.range) :
    b.contains z.zone.hull := by sorry

theorem zZone_hull_minimal (z : Center P) (b : Bar P)
    (h : ∀ s ∈ z.zSegs, b.contains s.range) : b.contains z.zZone.hull := by sorry

/-! ## 二、Z 走势段 -/

theorem a_mem_zSegs (z : Center P) : z.a ∈ z.zSegs := by sorry

theorem zSegs_sublist (z : Center P) : z.zSegs.Sublist z.cover := by sorry

theorem mem_zSegs_iff (z : Center P) (s : Seg P) :
    s ∈ z.zSegs ↔ s ∈ z.cover ∧ s.dir = z.a.dir := by sorry

theorem zSegs_eq_evens_of_alternating (z : Center P)
    (h : z.cover.IsChain (fun a b => a.dir ≠ b.dir)) : z.zSegs = evens z.cover := by sorry

theorem window?_cover {xs : List (Seg P)} {i j : Nat} {z : Center P}
    (h : window? xs i j = some z) : z.start = i ∧ z.cover = xs.extract i j := by sorry

theorem window?_cover_alternating (s : AltSeq P) {i j : Nat} {z : Center P}
    (h : window? s.items i j = some z) :
    z.cover.IsChain (fun a b => a.dir ≠ b.dir) := by sorry

theorem window?_zSegs_eq_evens (s : AltSeq P) {i j : Nat} {z : Center P}
    (h : window? s.items i j = some z) : z.zSegs = evens (s.items.extract i j) := by sorry

/-! ## 三、第三类事件的定位 -/

theorem thirdShapeAt_up_iff (z : Center P) (xs : List (Seg P)) (k : Nat) :
    z.thirdShapeAt .up xs k = true ↔
      xs.extract z.start z.stop = z.cover ∧
      ∃ leave back, xs[k]? = some leave ∧ xs[k+1]? = some back ∧
        (k + 1 = z.stop ∨ (k = z.stop ∧ z.leavesUp leave)) ∧ z.thirdBuyEvent leave back := by sorry

theorem thirdShapeAt_down_iff (z : Center P) (xs : List (Seg P)) (k : Nat) :
    z.thirdShapeAt .down xs k = true ↔
      xs.extract z.start z.stop = z.cover ∧
      ∃ leave back, xs[k]? = some leave ∧ xs[k+1]? = some back ∧
        (k + 1 = z.stop ∨ (k = z.stop ∧ z.leavesDown leave)) ∧ z.thirdSellEvent leave back := by sorry

theorem thirdShapeAt_position {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (h : z.thirdShapeAt d xs k = true) : k + 1 = z.stop ∨ k = z.stop := by sorry

theorem thirdAt_imp_thirdShapeAt {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (h : z.thirdAt d xs k = true) : z.thirdShapeAt d xs k = true := by sorry

theorem thirdAt_imp_start_add_three_le {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (h : z.thirdAt d xs k = true) : z.start + 3 ≤ k := by sorry

theorem thirdAt_imp_first {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (h : z.thirdAt d xs k = true) : ∀ j, j < k → z.thirdShapeAt d xs j = false := by sorry

theorem thirdAt_unique {z : Center P} {d : Dir} {xs : List (Seg P)} {k k' : Nat}
    (h : z.thirdAt d xs k = true) (h' : z.thirdAt d xs k' = true) : k = k' := by sorry

theorem thirdAt_iff (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat) :
    z.thirdAt d xs k = true ↔
      z.start + 3 ≤ k ∧ z.thirdShapeAt d xs k = true ∧
        (k + 1 = z.stop ∨ (k = z.stop ∧ z.thirdShapeAt d xs (z.stop - 1) = false)) := by sorry

theorem thirdShapeAt_unique_of_alternating (s : AltSeq P) {z : Center P} {d : Dir} {k k' : Nat}
    (h : z.thirdShapeAt d s.items k = true) (h' : z.thirdShapeAt d s.items k' = true) : k = k' := by
  sorry

theorem thirdAt_iff_of_alternating (s : AltSeq P) (z : Center P) (d : Dir) (k : Nat) :
    z.thirdAt d s.items k = true ↔ z.start + 3 ≤ k ∧ z.thirdShapeAt d s.items k = true := by sorry

theorem thirdAt_last_cover_imp_more_ne_nil {z : Center P} {d : Dir} {xs : List (Seg P)}
    (h : z.thirdAt d xs (z.stop - 1) = true) : z.more ≠ [] := by sorry

theorem thirdAt_stop_of_shape_of_more_nil {z : Center P} {d : Dir} {xs : List (Seg P)}
    (hm : z.more = []) (h : z.thirdShapeAt d xs z.stop = true) :
    z.thirdAt d xs z.stop = true ↔ z.thirdShapeAt d xs (z.stop - 1) = false := by sorry

theorem departureIndex?_eq_some_iff (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat) :
    z.departureIndex? d xs = some k ↔ z.thirdAt d xs k = true := by sorry

theorem thirdBuyAt_iff_departure (z : Center P) (xs : List (Seg P)) (k : Nat) :
    z.thirdBuyAt xs k = true ↔ z.departureIndex? .up xs = some k := by sorry

theorem thirdSellAt_iff_departure (z : Center P) (xs : List (Seg P)) (k : Nat) :
    z.thirdSellAt xs k = true ↔ z.departureIndex? .down xs = some k := by sorry

theorem destroyed_iff (z : Center P) (xs : List (Seg P)) :
    z.destroyed xs = true ↔ ∃ d k, z.thirdAt d xs k = true := by sorry

/-! ## 四、买与卖互斥 -/

theorem leavesUp_not_leavesDown (z : Center P) (s : Seg P) :
    ¬ (z.leavesUp s ∧ z.leavesDown s) := by sorry

theorem thirdBuyEvent_not_thirdSellEvent (z : Center P) (leave back : Seg P) :
    ¬ (z.thirdBuyEvent leave back ∧ z.thirdSellEvent leave back) := by sorry

theorem thirdBuyEvent_thirdSellEvent_back_disjoint (z : Center P) (l₁ l₂ back : Seg P) :
    ¬ (z.thirdBuyEvent l₁ back ∧ z.thirdSellEvent l₂ back) := by sorry

theorem thirdShapeAt_up_down_exclusive (z : Center P) (xs : List (Seg P)) (k : Nat) :
    ¬ (z.thirdShapeAt .up xs k = true ∧ z.thirdShapeAt .down xs k = true) := by sorry

theorem thirdAt_up_down_exclusive (z : Center P) (xs : List (Seg P)) (k k' : Nat) :
    ¬ (z.thirdAt .up xs k = true ∧ z.thirdAt .down xs k' = true) := by sorry

theorem thirdBuyAt_thirdSellAt_exclusive (z : Center P) (xs : List (Seg P)) (k k' : Nat) :
    ¬ (z.thirdBuyAt xs k = true ∧ z.thirdSellAt xs k' = true) := by sorry

theorem departureIndex?_up_down_exclusive (z : Center P) (xs : List (Seg P)) :
    ¬ ((z.departureIndex? .up xs).isSome = true ∧ (z.departureIndex? .down xs).isSome = true) := by
  sorry

/-! ## 五、延伸判据与离开 -/

theorem not_extendsWith_iff (z : Center P) (s : Seg P) :
    ¬ z.extendsWith s ↔ z.leavesUp s ∨ z.leavesDown s := by sorry

theorem extends_leaves_trichotomy (z : Center P) (s : Seg P) :
    (z.extendsWith s ∧ ¬ z.leavesUp s ∧ ¬ z.leavesDown s) ∨
    (¬ z.extendsWith s ∧ z.leavesUp s ∧ ¬ z.leavesDown s) ∨
    (¬ z.extendsWith s ∧ ¬ z.leavesUp s ∧ z.leavesDown s) := by sorry

theorem extendsWith_of_touch_lo (z : Center P) (s : Seg P) (h : s.range.hi = z.core.lo) :
    z.extendsWith s := by sorry

theorem extendsWith_of_touch_hi (z : Center P) (s : Seg P) (h : s.range.lo = z.core.hi) :
    z.extendsWith s := by sorry

theorem thirdBuyEvent_back_not_extendsWith {z : Center P} {leave back : Seg P}
    (h : z.thirdBuyEvent leave back) : ¬ z.extendsWith back := by sorry

theorem thirdSellEvent_back_not_extendsWith {z : Center P} {leave back : Seg P}
    (h : z.thirdSellEvent leave back) : ¬ z.extendsWith back := by sorry

theorem not_thirdSellEvent_of_touch (z : Center P) (leave back : Seg P)
    (h : back.range.hi = z.core.lo) : ¬ z.thirdSellEvent leave back := by sorry

theorem not_thirdBuyEvent_of_touch (z : Center P) (leave back : Seg P)
    (h : back.range.lo = z.core.hi) : ¬ z.thirdBuyEvent leave back := by sorry

theorem window?_succ_isSome_iff {xs : List (Seg P)} {i j : Nat} {z : Center P} {s : Seg P}
    (h : window? xs i j = some z) (hs : xs[j]? = some s) :
    (window? xs i (j+1)).isSome = true ↔ z.extendsWith s := by sorry

theorem window?_succ_core {xs : List (Seg P)} {i j : Nat} {z z' : Center P}
    (h : window? xs i j = some z) (h' : window? xs i (j+1) = some z') : z'.core = z.core := by sorry

theorem window?_succ_cover {xs : List (Seg P)} {i j : Nat} {z z' : Center P} {s : Seg P}
    (h : window? xs i j = some z) (hs : xs[j]? = some s) (h' : window? xs i (j+1) = some z') :
    z'.cover = z.cover ++ [s] := by sorry

theorem window?_stops_iff_leaves {xs : List (Seg P)} {i j : Nat} {z : Center P} {s : Seg P}
    (h : window? xs i j = some z) (hs : xs[j]? = some s) :
    window? xs i (j+1) = none ↔ z.leavesUp s ∨ z.leavesDown s := by sorry

theorem destroyed_imp_back_leaves {z : Center P} {xs : List (Seg P)} (h : z.destroyed xs = true) :
    ∃ k back, (k + 1 = z.stop ∨ k = z.stop) ∧ xs[k+1]? = some back ∧
      (z.leavesUp back ∨ z.leavesDown back) := by sorry

theorem canSeedCenter_iff_window3 (xs : List (Seg P)) (i : Nat) :
    CanSeedCenter xs i = true ↔ (window? xs i (i+3)).isSome = true := by sorry

/-! ## 六、换价与对偶等变（主干缺的几项） -/

theorem zone_mapEmb (f : OrderEmb P Q) (z : Center P) :
    (centerMapEmb f z).zone = coreHullMapEmb f z.zone := by sorry

theorem zone_dual (z : Center P) : z.dual.zone = dualCoreHull z.zone := by sorry

theorem extendsWith_mapEmb (f : OrderEmb P Q) (z : Center P) (s : Seg P) :
    (centerMapEmb f z).extendsWith (s.mapEmb f) ↔ z.extendsWith s := by sorry

theorem leavesUp_mapEmb (f : OrderEmb P Q) (z : Center P) (s : Seg P) :
    (centerMapEmb f z).leavesUp (s.mapEmb f) ↔ z.leavesUp s := by sorry

theorem leavesDown_mapEmb (f : OrderEmb P Q) (z : Center P) (s : Seg P) :
    (centerMapEmb f z).leavesDown (s.mapEmb f) ↔ z.leavesDown s := by sorry

theorem thirdBuyEvent_mapEmb (f : OrderEmb P Q) (z : Center P) (leave back : Seg P) :
    (centerMapEmb f z).thirdBuyEvent (leave.mapEmb f) (back.mapEmb f) ↔
      z.thirdBuyEvent leave back := by sorry

theorem thirdSellEvent_mapEmb (f : OrderEmb P Q) (z : Center P) (leave back : Seg P) :
    (centerMapEmb f z).thirdSellEvent (leave.mapEmb f) (back.mapEmb f) ↔
      z.thirdSellEvent leave back := by sorry

theorem destroyed_mapEmb (f : OrderEmb P Q) (z : Center P) (xs : List (Seg P)) :
    (centerMapEmb f z).destroyed (xs.map (Seg.mapEmb f)) = z.destroyed xs := by sorry

theorem extendsWith_dual (z : Center P) (s : Seg P) :
    z.dual.extendsWith (dualSeg s) ↔ z.extendsWith s := by sorry

theorem leavesUp_dual (z : Center P) (s : Seg P) :
    z.dual.leavesUp (dualSeg s) ↔ z.leavesDown s := by sorry

theorem leavesDown_dual (z : Center P) (s : Seg P) :
    z.dual.leavesDown (dualSeg s) ↔ z.leavesUp s := by sorry

theorem thirdBuyEvent_dual (z : Center P) (leave back : Seg P) :
    z.dual.thirdBuyEvent (dualSeg leave) (dualSeg back) ↔ z.thirdSellEvent leave back := by sorry

theorem thirdSellEvent_dual (z : Center P) (leave back : Seg P) :
    z.dual.thirdSellEvent (dualSeg leave) (dualSeg back) ↔ z.thirdBuyEvent leave back := by sorry

theorem thirdBuyAt_dual (z : Center P) (xs : List (Seg P)) (k : Nat) :
    z.dual.thirdBuyAt (xs.map dualSeg) k = z.thirdSellAt xs k := by sorry

theorem thirdSellAt_dual (z : Center P) (xs : List (Seg P)) (k : Nat) :
    z.dual.thirdSellAt (xs.map dualSeg) k = z.thirdBuyAt xs k := by sorry

theorem destroyed_dual (z : Center P) (xs : List (Seg P)) :
    z.dual.destroyed (xs.map dualSeg) = z.destroyed xs := by sorry

end Chan.Proofs.CenterBasics
```


### Comment 2 | https://github.com/Newchanlun/NewChanlun/issues/2622#issuecomment-7501293659 | 2026-12-08T00:57:44Z | xy7365527-lang
## 立项：判例草稿（8 条）

主控起草，同一基线。文件名 `Fm20Witnesses.lean`，SHA-256 `3ace0a72abcf0439fd8c2e927066218d92d7efa896b284a2abf13a57ee224efc`（对下面代码块的内容，结尾一个换行）。8 条在本机把 `sorry` 换成 `decide +kernel` 后都编过。对应票面第 8 项（`054:24`）、第 2 项的反面、第 1 项的严格性，以及第 3 项两处边界。数字是主控构造的，不是原文图上的实测值。

```lean
module

public import Chan.Proofs.InterfaceLaws

@[expose] public section

namespace ChanTest.CenterBasicsWitnesses

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order Chan.Defs.Path

/-- 取第 0、2、4 等偶数位的项（与 `Chan.Proofs.CenterBasics.evens` 同一定义，证明文件入库后改为引用）。 -/
def evens {α : Type _} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: t => a :: evens t

/-- 第 `i` 段：方向、值域 `[lo, hi]`、来源跨度 `[i, i]`；向上段从低到高，向下段从高到低。 -/
def sg (d : Dir) (lo hi : Nat) (h : lo ≤ hi) (i : Nat) : Seg Nat :=
  match d with
  | .up => Seg.ofBounds .up ⟨lo, hi, h⟩ ⟨i, i, Nat.le_refl i⟩ lo hi ⟨Nat.le_refl lo, h⟩ ⟨h, Nat.le_refl hi⟩
  | .down => Seg.ofBounds .down ⟨lo, hi, h⟩ ⟨i, i, Nat.le_refl i⟩ hi lo ⟨h, Nat.le_refl hi⟩ ⟨Nat.le_refl lo, h⟩

/-! ## `054:24`：回抽恰好触及核边界归核内震荡 -/

/-- 前三段成核 `[12, 18]`；第 5 段向上回抽的高点恰为 12，第 7 段向上回抽的高点为 10。 -/
def xs054 : List (Seg Nat) :=
  [sg .down 10 20 (by decide) 0, sg .up 10 18 (by decide) 1, sg .down 12 18 (by decide) 2,
   sg .up 12 19 (by decide) 3, sg .down 6 19 (by decide) 4, sg .up 6 12 (by decide) 5,
   sg .down 4 12 (by decide) 6, sg .up 4 10 (by decide) 7]

/-- 反事实：把第 5 段回抽的高点从 12 改成 11。 -/
def xs054' : List (Seg Nat) :=
  [sg .down 10 20 (by decide) 0, sg .up 10 18 (by decide) 1, sg .down 12 18 (by decide) 2,
   sg .up 12 19 (by decide) 3, sg .down 6 19 (by decide) 4, sg .up 6 11 (by decide) 5]

theorem w054_touch_is_oscillation :
    (window? xs054 0 5).map
      (fun z => (z.core.lo, z.core.hi, z.thirdSellAt xs054 4, z.destroyed xs054)) =
      some (12, 18, false, false) := by sorry

theorem w054_touch_extends :
    (window? xs054 0 6).isSome = true ∧ (window? xs054 0 7).isSome = true ∧
      (window? xs054 0 8).isSome = false := by sorry

theorem w054_third_sell_after_gap :
    (window? xs054 0 7).map (fun z => (z.thirdSellAt xs054 6, z.destroyed xs054)) =
      some (true, true) := by sorry

theorem w054_counterfactual_third_sell :
    (window? xs054' 0 5).map (fun z => z.thirdSellAt xs054' 4) = some true := by sorry

/-! ## `zSegs` 与偶数位：方向不交替时不相等 -/

def xsNonAlt : List (Seg Nat) :=
  [sg .up 10 20 (by decide) 0, sg .up 10 18 (by decide) 1, sg .down 12 18 (by decide) 2]

theorem zSegs_ne_evens_nonalternating :
    (window? xsNonAlt 0 3).map (fun z => decide (z.zSegs = evens z.cover)) = some false := by sorry

/-! ## 两种外缘可以严格不同 -/

def xsHull : List (Seg Nat) :=
  [sg .down 10 20 (by decide) 0, sg .up 5 18 (by decide) 1, sg .down 12 18 (by decide) 2]

theorem zZone_hull_strictly_inside_zone_hull :
    (window? xsHull 0 3).map
      (fun z => (z.zZone.hull.lo, z.zZone.hull.hi, z.zone.hull.lo, z.zone.hull.hi)) =
      some (10, 20, 5, 20) := by sorry

/-! ## 两个候选位置同时满足几何定位（段列方向不交替）时只认靠前的一个 -/

def xsTwoShapes : List (Seg Nat) :=
  [sg .down 10 20 (by decide) 0, sg .up 10 18 (by decide) 1, sg .down 12 18 (by decide) 2,
   sg .up 12 19 (by decide) 3, sg .down 19 25 (by decide) 4, sg .down 20 24 (by decide) 5]

theorem two_shapes_first_wins :
    (window? xsTwoShapes 0 4).map
      (fun z => (z.thirdShapeAt .up xsTwoShapes 3, z.thirdShapeAt .up xsTwoShapes 4,
        z.thirdAt .up xsTwoShapes 3, z.thirdAt .up xsTwoShapes 4)) =
      some (true, true, true, false) := by sorry

/-! ## 只有成核三段时，第三段当离开段不算正式第三类事件 -/

def xsSeedOnly : List (Seg Nat) :=
  [sg .up 10 20 (by decide) 0, sg .down 10 19 (by decide) 1, sg .up 12 22 (by decide) 2,
   sg .down 20 22 (by decide) 3]

theorem seed_only_shape_but_not_third :
    (window? xsSeedOnly 0 3).map
      (fun z => (z.thirdShapeAt .up xsSeedOnly 2, z.thirdAt .up xsSeedOnly 2,
        z.thirdAt .up xsSeedOnly 3, z.destroyed xsSeedOnly)) =
      some (true, false, false, false) := by sorry

end ChanTest.CenterBasicsWitnesses
```


### Comment 3 | https://github.com/Newchanlun/NewChanlun/issues/2622#issuecomment-7501307653 | 2026-12-08T00:58:29Z | xy7365527-lang
## 反例先行任务书（派 Mac，`gpt-6.2-astra`，`reasoningEffort` 取 `xhigh`）

以下是任务书原文，贴在这里备查。

你是 #2622（FM-20）的非作者核验工位。本任务只做「反例先行」（缠论形式化总计划第 3.5 节）：对主控写的 Lean 陈述草稿逐条找反例、查是否空洞。不写入库证明。

## 对象

- 仓库 `Newchanlun/NewChanlun`，票 https://github.com/Newchanlun/NewChanlun/issues/2622 （先读票面的「待证清单」与「主干现状」）。
- 陈述草稿在该票评论 https://github.com/Newchanlun/NewChanlun/issues/2622#issuecomment-7501292734 的 Lean 代码块里，73 条 `theorem`，证明体是 `sorry` 占位。取法：`gh api repos/Newchanlun/NewChanlun/issues/comments/7501292734 -q .body`，截出 ```lean 与结尾 ``` 之间的内容存成 `Fm20Stmts.lean`。它的 SHA-256 应为 `b8b8fb80c2fb535ad2af07403afd71bd371df094dbd0a1c635dfdd6290ba3b17`；对不上先检查行尾换行，仍对不上就停下报告。
- 判例草稿在评论 https://github.com/Newchanlun/NewChanlun/issues/2622#issuecomment-7501293659 的 Lean 代码块里，8 条，文件名 `Fm20Witnesses.lean`，SHA-256 `3ace0a72abcf0439fd8c2e927066218d92d7efa896b284a2abf13a57ee224efc`，取法同上（评论号 7501293659）。对判例只做两件事：把 `sorry` 换成 `decide +kernel` 看能否编过；读它是否说明了注释所称的现象（例如 `054:24` 那组是否对得上票面第 8 项与 `formal_math/Chan/Defs/Center/Center.lean` 文档串里引的原文）。
- 基线：主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b` 的 `formal_math/`。草稿在这个基线上已过类型检查（`lake env lean`）。

## 对每条 theorem 做三件事

1. **有界穷举找反例。** 价格类型取 `Fin k`（k 至少到 4），段列长度至少到 5（中枢的覆盖段至少到 5 段，其后至少再跟 2 段）， 在界内枚举全部输入，检查陈述的可判定版本（`decide`，或任务目录里的 `#eval` 枚举器）。带函数参数或类型类实例参数的陈述，手工构造至少两个实例检验。枚举界与检查过的输入个数写进报告。穷举域必须包含「字段乱填但仍合法」的输入：段列方向不交替；段的 `entry`、`exit` 取值域内任意价；`source` 跨度任意（含各段相同、倒序）；陈述里同时出现中枢 `z` 与段列 `xs` 时，`xs` 与 `z.cover` 无关的情形、`z.start` 任意的情形；对带 `AltSeq` 或 `window?` 前提的陈述，另外检查去掉该前提后是否仍成立（仍成立的记为观察「前提可去」，不成立的给出分离例）。
2. **平凡战术探针。** 依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`，记录哪一个一步证完。被一步证完不等于陈述有问题；你要判断它是否空洞（前提不可满足、结论恒真、量词次序使其平凡）。
3. **读陈述本身。** 前提是否可满足（给一个满足全部前提的具体实例）；是否漏前提；方向是否写反；与票面待证清单第几项对应；与主干已有定理是否同题（同题的给出主干定理的全限定名，并用 `#check` 核过）。

另外核三件事，结论写进「观察」：(1) 草稿第六节的等变定理与主干 `Chan.Proofs.InterfaceLaws`、`Chan.Proofs.CleanSplitBase` 里已有的定理有没有重复；(2) 票面待证清单第 6 项里，主干与草稿合起来还缺哪些声明的换价或对偶等变（逐个列 `formal_math/Chan/Defs/Center/Center.lean` 的顶层声明）；(3) 草稿第二节的 `evens` 与主干或 Mathlib 里现成的定义有没有重复（有就给名字）。

## 环境与纪律（照做）

- 你在 Mac（Apple Silicon）上。Mac 主检出 `/Users/silencehan/Projects/NewChanlun` 与 `/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix` 只读，不得修改、不得在其中 `git fetch` 或建工作树。共享依赖缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages` 与只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 不得写入、不得改权限。严禁从源码编译 Mathlib；看到 Lake 开始编译 Mathlib 立刻中止并报告。严禁触碰仓库里的旧目录 `formal/`。
- 先 `df -h` 看空间并写进报告。任务目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm20`（目录名必须以 `fm-pre-` 开头），只放报告、脚本、日志与陈述文件；外置盘空间紧，源码解包目录与构建产物放 OrbStack 原生文件系统（Linux 里的 `/var/tmp` 之类），用完删除。源码取法：`gh api repos/Newchanlun/NewChanlun/tarball/37cb70ab3d02c490e6c244e5d694de530c5bad6b > src.tar.gz` 后解包，只用其中的 `formal_math/` 与 `scripts/fm_env.sh`。
- 编译在 OrbStack 的 Linux 里用 Lean 4.36.0。依赖用只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`，以只读方式挂给本任务的 `formal_math/.lake/packages`（只读绑定或只读链接），不拷独占副本；Lake 若因此要写依赖目录，停止并报告，不改金源权限。做法细节见该提交 `formal_math/verification/runner/README.md` 里讲 Mac 依赖副本的一节。本任务不跑七步闸门。
- 每完成一条陈述的检查就把结论追加进任务目录的 `REPORT.md`，不要攒到最后。
- 每条 shell 命令保持短、单一用途；多行脚本先写成文件再运行；命令里不写 `rm -rf` 指向本任务目录以外的路径。后台任务没有结束之前不结束回合。
- 禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`。探索用的 `#eval` 与 `sorry` 只出现在任务目录的草稿里。
- 不要向主控提问后等待；拿不准的地方照你的判断做，在报告的「观察」一节写明。
- 只做核验：不推任何业务分支，不开 PR，不评论或改动任何 issue 与 PR。唯一允许的推送是收尾时运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-cex-fm20"`，把任务目录同步到 `wip/fm-pre-research-mirror` 分支，并回报新提交的 SHA。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。

## 交付

任务目录里的 `REPORT.md`，结构固定：

1. 环境一节：Lean 版本、依赖用的哪种方式、陈述文件的 SHA-256 核对结果、磁盘读数。
2. 逐条表：`名字 | 穷举（无反例 / 有反例 / 未检，附枚举界与输入个数）| 探针（被哪个战术一步证完，或都不行）| 判断（可冻结 / 须改 / 须删）| 一句说明`。
3. 须改与须删各条的细节：反例给可直接编译的 Lean 片段（用 `decide`）；须改的给改后的完整签名，并自己过类型检查。
4. 遗漏：票面「待证清单」里有、草稿没有覆盖的项。
5. 观察：阻断清单之外的发现（含与主干同题的定理名）。

阻断清单是封闭的，只有这四种情形把一条陈述判为不能冻结：(a) 有反例；(b) 前提不可满足；(c) 与票面对应项的意思不符；(d) 类型检查不过。其余一律记为观察。

回复正文里直接写出：逐条表的统计（可冻结、须改、须删各几条）、每条须改或须删陈述的名字与完整的替换签名、与主干同题的定理清单、遗漏项、镜像提交 SHA。不要只写「见报告」，主控跨机读不到 Mac 的路径。最后一行写 `RESULT: <可冻结数>/<总数>，镜像 <SHA>`。


### Comment 4 | https://github.com/Newchanlun/NewChanlun/issues/2622#issuecomment-7501784547 | 2026-12-08T01:21:42Z | xy7365527-lang
反例先行结论与冻结（2026-12-08，W4 主控 Claude Fable 5.2）。

- 非作者核验（Mac `gpt-6.2-astra` `xhigh`）：73 条里可冻结 72、须改 1、须删 0；8 条判例过 `decide +kernel`。报告在 `wip/fm-pre-research-mirror` 提交 `d5d3bb79b8b7f872513043b655a7378176330738` 的 `pre-research/fm-pre-w4-cex-fm20/REPORT.md`。
- 须改的一条是 `destroyed_imp_back_leaves`：原结论允许拿一次没发生的事件指认结束处（内核分离例见报告 `SemanticGap.lean`）。已换成核验方给的签名，把见证绑到实际发生的 `thirdAt`、同一下标与同一侧；新结论在同一枚举模型上无反例。
- 判例补三条「`054:24` 的原文次序」：原草稿把回试放在第 5 段，比原文晚两段。按原文次序，恰触核下沿归震荡；只把 `g₂` 降到核下方时，局部三卖事件与几何定位为真，正式三卖为假（被 `start + 3 ≤ k` 拦住）。原四条改标「仿 `054:24` 的数值」。11 条判例本机全过 `decide +kernel`。
- 冻结件在孤立分支 `pack/w4-stmts` 提交 `b9e3b7021380d5efcda86039c6e0eb5e1bd2f971`：`Fm20Frozen.lean` SHA-256 `3c6c560170b257836035b1282904ef34cedeecd228bb24a5c53bca7959bf5150`，`Fm20Witnesses.lean` SHA-256 `5c8a0573edcbc176af6ca3c7f7bc663e39e7d2154306b90c1394ee433d240289`。此后证不出不改陈述，交不可证报告。
- 未进本次冻结的两项：`Center.dual` 与换价交换、二次对偶运回后恒等这两条中枢级律（核验方给了已过类型检查的写法，还没过反例先行，补一轮后追加）；待证清单第 7 项里 B-37 的次级震荡中点越界一层，现有接口没有监控状态与中点运算，记未决，转 #2630。
- 可直接引用主干的同题定理清单见报告「同题、特化」一节，证明工位照用，不另证。


### Comment 5 | https://github.com/Newchanlun/NewChanlun/issues/2622#issuecomment-7502492093 | 2026-12-08T01:51:47Z | xy7365527-lang
证明阶梯第一级读数与证明后审计（2026-12-08，W4 主控 Claude Fable 5.2）。

- 第一级（Mac `gemini-4-neon`，`thought_level` 取 `high`）：73 条证出 73 条（67 条第一轮，6 条第二轮），11 条判例全过 `decide +kernel`；第二、三级不需要。工位回报全包 `lake build --wfail` 退出 0。报告在 `wip/fm-pre-research-mirror` 提交 `c5fced1678b9b04233f8ec29bb8df8003f00de68` 的 `pre-research/fm-pre-w4-l1-fm20/`。
- 分支 `proof/fm-w4-fm20-center-basics`，头 `130bb38e6ed8d9d2e506a44f45c12b4ce156a8f5`，基线 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`；只新增 `formal_math/Chan/Proofs/CenterBasics.lean`（801 行）与 `formal_math/ChanTest/CenterBasicsWitnesses.lean`（123 行）。未开 PR，等批 1 其余票合批送审。
- 主控的证明后审计（本机）：签名比对脚本对冻结件 74 个声明零差异、零多余公开声明；判例文件唯一差别是按任务书删掉重复的 `evens` 改为引用证明文件；两个模块本机 `lake build --wfail` 通过；84 条定理与判例的 `#print axioms` 只有 `propext`、`Quot.sound`、`Classical.choice`；两文件里检索不到 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern`、`partial`、`#eval`、`set_option`。


### Comment 6 | https://github.com/Newchanlun/NewChanlun/issues/2622#issuecomment-7503161559 | 2026-12-08T02:17:27Z | xy7365527-lang
补充陈述冻结（2026-12-08，W4 主控 Claude Fable 5.2）。

- 承担上次记的差额「`Center.dual` 与换价交换、二次对偶运回后恒等」：`centerMapEmb_dual`、`centerMapEmb_undual_dual_dual`。起草 Mac `gpt-6.2-sol`，非作者反例先行（另一个 `gpt-6.2-sol` 进程）结论可冻结、无替换签名，报告在 `wip/fm-pre-research-mirror` 提交 `ff64cf77b97a53c8d5b5e72a820caea863be4b15` 的 `pre-research/fm-pre-w4-cex-supp-20-40a/REPORT.md`。
- 冻结件在 `pack/w4-stmts` 提交 `32f51f687f5b6de6646996296cf0defd99c5e0f3`：`Fm20SuppFrozen.lean` SHA-256 `af9603f736c4f8ccd3611ecb018d3a709d25ea48da24e48e7680134784177c2d`，入库路径 `formal_math/Chan/Proofs/CenterBasicsDual.lean`。
- 已派第一级，与 #2624 的补充陈述同一个工位，分支 `proof/fm-w4-supp-20-40a`。这是批 1 之后的第二张 PR，不拖批 1。


### Comment 7 | https://github.com/Newchanlun/NewChanlun/issues/2622#issuecomment-7507551339 | 2026-12-08T05:54:12Z | xy7365527-lang
入库（2026-12-08，W4 主控 Claude Fable 5.2）：本票第一批证明随 PR #2635 合入主干，squash 提交 `f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d`。非作者独立核验（`gpt-6.2-astra`）五轮，最后一轮 `PASS` 在 https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7506975931 ，绑定头 `12a914d75c67193517c708c9422aee786c8379d6`、基线 `ce46b9dbd552095e368e2dd0253bb966b048b5d2`、`patch-id` `1b4ebbaa8eeb5c9d70eaab7a8422e3dfa186cb11`；此后追平到 `7506cfb45214bad9f934ad536ef555303d2ba845` 的一段按机械重绑定条款方向 A 处理，记录在 https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7507508432 。五轮里证明、类型一致与闸门没有被打回过，返修的都是源码节标题、文档串与 PR 正文的措辞。本票不因此关闭，关票前另发结论对账评论。


### Comment 8 | https://github.com/Newchanlun/NewChanlun/issues/2622#issuecomment-7510666423 | 2026-12-08T08:16:34Z | xy7365527-lang
入库（2026-12-08，W4 主控 Claude Fable 5.2）：本票的补充陈述随 PR #2643 合入主干，squash 提交 `285b25acc9be0e057989f286ebf264c93dfa3ba5`。非作者独立核验（`gpt-6.2-astra`）两轮：第一轮核过七步闸门、公开定理与定义同冻结件在 Lean 里的一致性与公理，阻断在两处文档串与两句 PR 正文；第二轮 `PASS`，绑定头 `782315a98fd0f90b1c6ae56d833aaf51a6d9dc4b`、基线 `dbb91e0dbb40e51c31210d7258e54891cb4b56ec`、`patch-id` `de00ba7c92fce194df63c8a190759d0ba57fa90b`，记录在 https://github.com/Newchanlun/NewChanlun/pull/2643#issuecomment-7509883246 ；此后追平到 `58fc938d3b64fa594bfb9ec24610e4efcb6a9f79` 的一段按机械重绑定条款方向 A 处理，记录在 https://github.com/Newchanlun/NewChanlun/pull/2643#issuecomment-7510632725 。读结论时带上 PR 正文「读结论时要带上的限定」一节。本票不因此关闭，关票前另发结论对账评论。

