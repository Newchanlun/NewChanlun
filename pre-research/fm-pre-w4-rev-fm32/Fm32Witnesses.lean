module

public import Chan.Proofs.PenBasics

namespace ChanTest.PenBasicsWitnesses

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path
open Chan.Proofs.PenBasics

@[expose] public section

/-! ## 公共构造辅助 -/

/-- 由点价构造零宽原始 K 线列。 -/
def mkRawPoints (xs : List Nat) : List (Bar Nat) :=
  xs.map fun v => ⟨v, v, le_rfl⟩

/-- 由区间端点对 `(lo, hi)` 构造原始 K 线列。 -/
def mkRawBars (xs : List (Nat × Nat)) : List (Bar Nat) :=
  xs.map fun (lo, hi) => ⟨min lo hi, max lo hi, (min_le_left _ _).trans (le_max_left _ _)⟩

/-- 将原始 K 线列按位置打包为单根合并 K 线列。 -/
def mkMergedPoints (xs : List Nat) : List (MergedBar Nat) :=
  xs.zipIdx.map fun (v, i) => MergedBar.singleton ⟨v, v, le_rfl⟩ i

/-- 六种常用笔规则：老笔、新笔、六单位及各自开启分型区间不相交开关。 -/
def sixRules : List PenRule :=
  [oldPenRule, newPenRule, sixBarPenRule,
   disjointFractalPenRule oldPenRule,
   disjointFractalPenRule newPenRule,
   disjointFractalPenRule sixBarPenRule]

/-- 两种破平策略。 -/
def bothTies : List PenTiePolicy := [.preferEarlier, .preferLater]

/-- 两种初始包含策略。 -/
def bothPolicies : List InitIncludePolicy := [⟨.up⟩, ⟨.down⟩]

/-! ## 前提可满足性基础见证 -/

/-- 自然数价格类型满足 `fm32HasFourOrdered` 与 `fm32HasSixOrdered`。 -/
theorem fm32_witness_nat_ordered_chains :
    fm32HasFourOrdered Nat ∧ fm32HasSixOrdered Nat :=
  ⟨⟨0, 1, 2, 3, by decide, by decide, by decide⟩,
   ⟨0, 1, 2, 3, 4, 5, by decide, by decide, by decide, by decide, by decide⟩⟩

/-! ## 第 2 项见证：已完成笔被延拓抹除、区间内改写与全相邻成笔前缀稳定 -/

/-- 六价循环单元 `[2, 1, 2, 3, 4, 3]`。 -/
def waveUnit : List Nat := [2, 1, 2, 3, 4, 3]

/-- 25 根六价无包含前缀：在六种笔规则与两种破平下均至少产出 2 笔。 -/
def erasurePref25 : List Nat :=
  waveUnit ++ waveUnit ++ waveUnit ++ waveUnit ++ [2]

/-- 23 根六价无包含前缀：末尾创新高至 4，在线状态为向上延伸，在六种规则下仍至少产出 2 笔。 -/
def erasurePref23 : List Nat :=
  waveUnit ++ waveUnit ++ waveUnit ++ [2, 1, 2, 3, 4]

/-- 追加 3 根 `[5, 0, 1]` 构成 28 根无包含序列，抹除前缀的全部笔。 -/
def erasureFull28 : List Nat := erasurePref25 ++ [5, 0, 1]

/-- 追加 3 根 `[5, 0, 1]` 到 23 根前缀构成 26 根无包含序列，同样抹除全部笔。 -/
def erasureFull26 : List Nat := erasurePref23 ++ [5, 0, 1]

/-- 核验六种笔规则、两种破平与两种初始包含策略下，25 根前缀（在线状态为向上构造）的 `dropLast` 非空且 28 根整列归零；
23 根前缀在线状态为向上延伸且 `dropLast` 非空，追加 3 根后整列同样归零。 -/
theorem fm32_witness_dropLast_erased_all_rules :
    IsInclusionFree (mkMergedPoints erasureFull28) ∧
    IsInclusionFree (mkMergedPoints erasureFull26) ∧
    penOnlineState oldPenRule (mkMergedPoints erasurePref23) .preferEarlier = some ⟨.up, .extending⟩ ∧
    penOnlineState oldPenRule (mkMergedPoints erasurePref25) .preferEarlier = some ⟨.up, .forming⟩ ∧
    sixRules.all (fun r => bothTies.all (fun tie =>
      let mp := mkMergedPoints erasurePref25
      let mf := mkMergedPoints erasureFull28
      !(parsePens r mp tie).dropLast.isEmpty && (parsePens r mf tie).isEmpty &&
      !(parsePens r (mkMergedPoints erasurePref23) tie).dropLast.isEmpty &&
      (parsePens r (mkMergedPoints erasureFull26) tie).isEmpty)) = true ∧
    bothPolicies.all (fun p => sixRules.all (fun r => bothTies.all (fun tie =>
      let rp := klineNormalize p (mkRawPoints erasurePref25)
      let rf := klineNormalize p (mkRawPoints erasureFull28)
      !(parsePens r rp tie).dropLast.isEmpty && (parsePens r rf tie).isEmpty))) = true := by
  decide +kernel

/-- 18 根原始点价列：前 14 根合并项价格落在 `[0, 5]`，后续合并项价格全部落在 `[0, 4]` 内，
但老笔取早下前缀两笔 `[(2, 7), (7, 11)]` 的 `dropLast` 仍被改写为单笔 `[(2, 13)]`。 -/
def withinBoundsRaw : List Nat :=
  [4, 2, 0, 4, 2, 4, 0, 4, 3, 4, 4, 2, 1, 4, 5, 0, 4, 2]

/-- 延拓价格不突破前缀最高最低价时，`parsePens oldPenRule ... .preferEarlier` 的 `dropLast` 仍被改写。 -/
theorem fm32_witness_dropLast_rewritten_within_bounds :
    let full := klineNormalize ⟨.up⟩ (mkRawPoints withinBoundsRaw)
    let pref := full.take 14
    let tail := full.drop 14
    (pref.all fun b => decide (0 ≤ b.range.lo ∧ b.range.hi ≤ 5)) = true ∧
    (tail.all fun b => decide (0 ≤ b.range.lo ∧ b.range.hi ≤ 4)) = true ∧
    (parsePens oldPenRule pref .preferEarlier).map
      (fun q => (q.start.pivot.center, q.stop.pivot.center)) = [(2, 7), (7, 11)] ∧
    (parsePens oldPenRule full .preferEarlier).map
      (fun q => (q.start.pivot.center, q.stop.pivot.center)) = [(2, 13)] ∧
    ¬ ((parsePens oldPenRule pref .preferEarlier).dropLast <+:
        parsePens oldPenRule full .preferEarlier) := by
  decide +kernel

/-- 18 根三笔全相邻成笔序列，在六种笔规则下均满足 `fm32AllAdjValid`、`fm32RawAllAdjValid` 与
`fm32RawSettledAllAdjValid`。 -/
def allAdjRaw18 : List Nat :=
  [1, 0, 1, 2, 3, 4, 5, 4, 3, 2, 1, 0, 1, 2, 3, 4, 5, 4]

/-- 满足全相邻成笔前提的正例：六种规则与两种破平下，前 13 根（2 笔）均为整列 18 根（3 笔）的前缀，
同时核验 `fm32AllAdjValid`、`fm32RawAllAdjValid` 与 `fm32RawSettledAllAdjValid` 前提可满足。 -/
theorem fm32_witness_allAdj_prefix_satisfiable :
    let mFull := mkMergedPoints allAdjRaw18
    let mPref := mFull.take 13
    let rFull := mkRawPoints allAdjRaw18
    let rPref := rFull.take 13
    fm32AllAdjValid oldPenRule mFull ∧
    fm32RawAllAdjValid ⟨.up⟩ oldPenRule rFull ∧
    fm32RawSettledAllAdjValid ⟨.up⟩ oldPenRule rFull ∧
    parsePens oldPenRule mPref .preferEarlier <+: parsePens oldPenRule mFull .preferEarlier ∧
    (parsePens oldPenRule (klineNormalize ⟨.up⟩ rPref) .preferEarlier).dropLast <+:
      parsePens oldPenRule (klineNormalize ⟨.up⟩ rFull) .preferEarlier ∧
    parsePens oldPenRule (klineNormalize ⟨.up⟩ rPref).dropLast .preferEarlier <+:
      parsePens oldPenRule (klineNormalize ⟨.up⟩ rFull).dropLast .preferEarlier ∧
    sixRules.all (fun r =>
      decide (fm32AllAdjValid r mFull) &&
      bothPolicies.all (fun p =>
        decide (fm32RawAllAdjValid p r rFull) &&
        decide (fm32RawSettledAllAdjValid p r rFull) &&
        bothTies.all (fun tie =>
          (parsePens r mPref tie).isPrefixOf (parsePens r mFull tie) &&
          (parsePens r (klineNormalize p rPref) tie).dropLast.isPrefixOf
            (parsePens r (klineNormalize p rFull) tie) &&
          (parsePens r (klineNormalize p rPref).dropLast tie).isPrefixOf
            (parsePens r (klineNormalize p rFull).dropLast tie)))) = true ∧
    (parsePens oldPenRule mPref .preferEarlier).length = 2 ∧
    (parsePens oldPenRule mFull .preferEarlier).length = 3 := by
  dsimp only
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## 第 4 项见证：分型边沿规则的必要性边界与不充分性 -/

/-- 左翼高企的 7 根序列：底分型中心 1 的 `fractalEdge = 10`，顶分型中心 5 的 `extreme = 5 < 10`。 -/
def edgeBypassRaw7 : List Nat := [10, 0, 2, 3, 4, 5, 4]

/-- 左翼高企的 8 根序列：同上且满足 `sixBarPenRule` 原始跨度，顶极值 `6 < 10`。 -/
def edgeBypassRaw8 : List Nat := [10, 0, 2, 3, 4, 5, 6, 5]

/-- 证明右翼上界紧性的 7 根区间序列：`a.right.range.hi = 5 = b.extreme` 而 `fractalEdge a = 10`。 -/
def rightWingTightRaw : List (Bar Nat) :=
  mkRawBars [(10, 10), (0, 2), (1, 5), (0, 3), (1, 4), (2, 5), (1, 4)]

/-- 未开启 `requireDisjointFractal` 时，越过 `fractalEdge` 甚至不是成笔的必要条件：
`oldPenRule`、`newPenRule` 在 7 根例上、`sixBarPenRule` 在 8 根例上均成笔，但终点极值严格低于起点 `fractalEdge`；
开启 `disjointFractalPenRule` 后两者均拒成笔；在 `rightWingTightRaw` 上 `a.right.range.hi = b.extreme` 给出右翼不等式的等号紧例；
同时在 `allAdjRaw18` 上核验 `fm32_disjoint_validPenPair_crosses_fractalEdge` 的正例前提可满足。 -/
theorem fm32_witness_fractalEdge_not_necessary_without_disjoint :
    let m7 := mkMergedPoints edgeBypassRaw7
    let f7 := scanLocalFractals m7
    let m8 := mkMergedPoints edgeBypassRaw8
    let f8 := scanLocalFractals m8
    let mT := klineNormalize ⟨.up⟩ rightWingTightRaw
    let fT := scanLocalFractals mT
    let mG := mkMergedPoints allAdjRaw18
    let fG := scanLocalFractals mG
    IsInclusionFree m7 ∧ IsInclusionFree m8 ∧
    f7.length = 2 ∧ f8.length = 2 ∧
    (parsePens oldPenRule m7).length = 1 ∧
    (parsePens newPenRule m7).length = 1 ∧
    (parsePens (disjointFractalPenRule oldPenRule) m7).length = 0 ∧
    (parsePens (disjointFractalPenRule newPenRule) m7).length = 0 ∧
    (parsePens sixBarPenRule m8).length = 1 ∧
    (parsePens (disjointFractalPenRule sixBarPenRule) m8).length = 0 ∧
    (f7.map fun f => (f.kind, f.extreme, fractalEdge f)) = [(.bottom, 0, 10), (.top, 5, 4)] ∧
    (f8.map fun f => (f.kind, f.extreme, fractalEdge f)) = [(.bottom, 0, 10), (.top, 6, 5)] ∧
    (match fT.head?, fT.getLast? with
      | some a, some b =>
        decide (ValidPenPair oldPenRule mT a b) &&
        decide (a.right.range.hi = b.extreme) &&
        decide (b.extreme < fractalEdge a)
      | _, _ => false) = true ∧
    (match fG[0]?, fG[1]? with
      | some a, some b =>
        decide (ValidPenPair (disjointFractalPenRule oldPenRule) mG a b) &&
        decide (fractalEdge a < b.extreme) &&
        decide (a.extreme < fractalEdge b)
      | _, _ => false) = true := by
  decide +kernel

/-- 底分型 `[2, 0, 1]`（`fractalEdge = 2`）之后三根严格站住边沿之上 `[3, 4, 5]` 却一直单调上升未出顶分型。 -/
def standAboveMonotone : List Nat := [2, 0, 1, 3, 4, 5]

/-- 底分型 `[2, 0, 1]`（`fractalEdge = 2`）之后先严格站住边沿之上（`3 > 2`），随后直接破底（`0` 下破前须用 `Nat` 改取底 `1`、破底 `0`）。 -/
def standAboveThenBreak : List Nat := [3, 1, 2, 4, 0, 1]

/-- 严格站住分型边沿之上不构成成笔的充分条件：无论持续单调上升还是站上后回落破底，
在全部六种笔规则下均输出 0 笔。 -/
theorem fm32_witness_fractalEdge_not_sufficient :
    let m1 := mkMergedPoints standAboveMonotone
    let m2 := mkMergedPoints standAboveThenBreak
    IsInclusionFree m1 ∧ IsInclusionFree m2 ∧
    ((scanLocalFractals m1).head?.map fun f => (f.kind, f.extreme, fractalEdge f)) =
      some (.bottom, 0, 2) ∧
    ((m1.drop 3).all fun b => decide (2 < b.range.lo)) = true ∧
    ((scanLocalFractals m2).head?.map fun f => (f.kind, f.extreme, fractalEdge f)) =
      some (.bottom, 1, 3) ∧
    (m2[3]?.map fun b => decide (3 < b.range.lo)) = some true ∧
    (m2[4]?.map fun b => decide (b.range.lo < 1)) = some true ∧
    sixRules.all (fun r =>
      (parsePens r m1).isEmpty && (parsePens r m2).isEmpty) = true := by
  decide +kernel

/-! ## 第 5 项见证：三条笔规则两两分离与最小例 -/

/-- 7 根原始序列（归并为 6 根）：新笔 1 笔，老笔与六单位均 0 笔；也是老笔与新笔分离的最小例。 -/
def sepNewOnlyRaw7 : List Nat := [2, 0, 2, 2, 3, 5, 4]

/-- 7 根原始无包含序列（归并为 7 根）：老笔与新笔均 1 笔，六单位 0 笔。 -/
def sepOldNewNotSixRaw7 : List Nat := [2, 0, 1, 2, 3, 4, 3]

/-- 8 根原始序列（归并为 6 根）：新笔与六单位均 1 笔，老笔 0 笔；也是六单位成笔的最小原始长度例。 -/
def sepSixNewNotOldRaw8 : List Nat := [2, 0, 2, 2, 2, 3, 5, 4]

/-- 三条笔规则在归并输出上的两两全分离见证（两种初始包含策略与两种破平下均成立），
同时给出老笔与新笔在原始 7 根、合并 6 根上的最小分离例，以及六单位在原始 8 根上的最小成笔例。 -/
theorem fm32_witness_three_rules_pairwise_separation :
    sepNewOnlyRaw7.length = 7 ∧
    sepOldNewNotSixRaw7.length = 7 ∧
    sepSixNewNotOldRaw8.length = 8 ∧
    bothPolicies.all (fun p => bothTies.all (fun tie =>
      let m1 := klineNormalize p (mkRawPoints sepNewOnlyRaw7)
      let m2 := klineNormalize p (mkRawPoints sepOldNewNotSixRaw7)
      let m3 := klineNormalize p (mkRawPoints sepSixNewNotOldRaw8)
      m1.length == 6 && m2.length == 7 && m3.length == 6 &&
      (parsePens newPenRule m1 tie).length == 1 &&
      (parsePens oldPenRule m1 tie).length == 0 &&
      (parsePens sixBarPenRule m1 tie).length == 0 &&
      (parsePens oldPenRule m2 tie).length == 1 &&
      (parsePens newPenRule m2 tie).length == 1 &&
      (parsePens sixBarPenRule m2 tie).length == 0 &&
      (parsePens sixBarPenRule m3 tie).length == 1 &&
      (parsePens newPenRule m3 tie).length == 1 &&
      (parsePens oldPenRule m3 tie).length == 0)) = true := by
  decide +kernel

/-- 在长度边界上直接核验下界定理的前提与紧性：合并长 5 在六种规则下全空，
原始长 6 在老笔与新笔下全空，原始长 7 在六单位下为空。 -/
theorem fm32_witness_min_len_bounds_satisfiable :
    let m5 := (mkMergedPoints allAdjRaw18).take 5
    let r6 := (mkRawPoints sepNewOnlyRaw7).take 6
    let r7 := (mkRawPoints sepSixNewNotOldRaw8).take 7
    m5.length = 5 ∧ r6.length = 6 ∧ r7.length = 7 ∧
    sixRules.all (fun r => bothTies.all (fun tie =>
      (parsePens r m5 tie).isEmpty)) = true ∧
    bothPolicies.all (fun p => bothTies.all (fun tie =>
      (parsePens oldPenRule (klineNormalize p r6) tie).isEmpty &&
      (parsePens newPenRule (klineNormalize p r6) tie).isEmpty &&
      (parsePens sixBarPenRule (klineNormalize p r7) tie).isEmpty)) = true := by
  decide +kernel

/-- 非归并合并列：7 根无包含点价，前两根极值下标设为 0、后五根设为 1，
使 `ValidPenPair oldPenRule` 成立而 `ValidPenPair newPenRule` 不成立。 -/
def unnormalizedOldNotNew : List (MergedBar Nat) :=
  (([2, 0, 1, 2, 3, 4, 3] : List Nat).zipIdx).map fun (v, i) =>
    let idx := if i ≤ 1 then 0 else 1
    ⟨⟨v, v, le_rfl⟩, ⟨0, 0, le_rfl⟩, idx, idx⟩

/-- 脱离 `klineNormalize` 来源约束时，`ValidPenPair oldPenRule` 不蕴含 `ValidPenPair newPenRule`。 -/
theorem fm32_witness_old_not_imp_new_unnormalized :
    let fs := scanLocalFractals unnormalizedOldNotNew
    IsInclusionFree unnormalizedOldNotNew ∧
    fs.length = 2 ∧
    (match fs[0]?, fs[1]? with
      | some a, some b =>
        decide (ValidPenPair oldPenRule unnormalizedOldNotNew a b) &&
        !decide (ValidPenPair newPenRule unnormalizedOldNotNew a b)
      | _, _ => false) = true := by
  decide +kernel

/-- 14 根原始点价列：经归并后老笔输出 2 笔，新笔仅输出 1 笔。 -/
def oldMoreThanNewRaw : List Nat := [3, 5, 2, 5, 2, 0, 1, 6, 5, 3, 3, 1, 6, 4]

/-- 15 根原始点价列：经归并后六单位输出 2 笔，新笔仅输出 1 笔。 -/
def sixMoreThanNewRaw : List Nat := [0, 4, 0, 0, 1, 0, 1, 4, 3, 1, 2, 2, 1, 3, 6]

/-- 即使在归并序列上单边满足 `old -> new` 与 `sixBar -> new`，整列 `parsePens` 的总笔数也不单调：
老笔与六单位各自存在比新笔产出更多笔的归并序列。 -/
theorem fm32_witness_old_and_six_more_pens_than_new :
    let m1 := klineNormalize ⟨.up⟩ (mkRawPoints oldMoreThanNewRaw)
    let m2 := klineNormalize ⟨.up⟩ (mkRawPoints sixMoreThanNewRaw)
    (parsePens oldPenRule m1 .preferEarlier).length = 2 ∧
    (parsePens newPenRule m1 .preferEarlier).length = 1 ∧
    (parsePens sixBarPenRule m2 .preferEarlier).length = 2 ∧
    (parsePens newPenRule m2 .preferEarlier).length = 1 := by
  decide +kernel

/-! ## 第 6 项见证：同根单 K 线在两条历史中端点判定相反 -/

/-- 合并列 `[1, 0]` 与 `[1, 0, 1]` 在下标 1 处拥有完全相同的 `MergedBar`；
7 根无包含序列 `allAdjRaw18.take 7` 与其 6 根前缀在下标 6 处拥有完全相同的 `MergedBar`（前者终点、后者非终点）。 -/
theorem fm32_witness_single_bar_not_sufficient :
    let h1 := mkMergedPoints [1, 0]
    let h2 := mkMergedPoints [1, 0, 1]
    let p1 := (mkMergedPoints allAdjRaw18).take 7
    let p2 := (mkMergedPoints allAdjRaw18).take 8
    IsInclusionFree h1 ∧ IsInclusionFree h2 ∧
    IsInclusionFree p1 ∧ IsInclusionFree p2 ∧
    h1[1]? = h2[1]? ∧
    sixRules.all (fun r => bothTies.all (fun tie =>
      fm32MergedHasPivotAt r tie h1 1 == false &&
      fm32MergedHasPivotAt r tie h2 1 == true)) = true ∧
    p1[6]? = p2[6]? ∧
    sixRules.all (fun r => bothTies.all (fun tie =>
      (fm32MergedPenEndingAt r tie p1 6).isSome == false &&
      (fm32MergedPenEndingAt r tie p2 6).isSome == true)) = true := by
  decide +kernel

/-! ## 第 7 项见证：无条件延迟无界（排除三类假象）与全相邻成笔延迟 0 反例 -/

/-- 在 28 根六价序列 `erasureFull28` 上，取 `k = 14`，对 `j = 0` 与终点 `i = 10`（起点 `i = 1`）：
截断前缀已存在去末一笔后的第 0 笔、终点在 `10` 的笔、起点在 `1` 的笔且计数至少为 1，
而全列解析归零，三类读数在合并与原始两类历史上同时由非空/非零退回 `none`/`0`/`false`。 -/
theorem fm32_witness_delay_unbounded_all_readouts :
    let mFull := mkMergedPoints erasureFull28
    let rFull := mkRawPoints erasureFull28
    10 + 14 < mFull.length ∧
    0 + 24 < mFull.length ∧
    sixRules.all (fun r => bothTies.all (fun tie =>
      (fm32MergedSettledPenAt r tie (mFull.take 25) 0).isSome &&
      (fm32MergedSettledPenAt r tie mFull 0).isNone &&
      (fm32MergedSettledPenCountUpTo r tie (mFull.take 25) 10 > 0) &&
      (fm32MergedSettledPenCountUpTo r tie mFull 10 == 0) &&
      (fm32MergedSettledPenEndingAt r tie (mFull.take 25) 10).isSome &&
      (fm32MergedSettledPenEndingAt r tie mFull 10).isNone &&
      (fm32MergedSettledPenStartingAt r tie (mFull.take 25) 1).isSome &&
      (fm32MergedSettledPenStartingAt r tie mFull 1).isNone &&
      fm32MergedHasPivotAt r tie (mFull.take 25) 10 &&
      !fm32MergedHasPivotAt r tie mFull 10 &&
      bothPolicies.all (fun p =>
        (fm32RawSettledPenAt p r tie (rFull.take 25) 0).isSome &&
        (fm32RawSettledPenAt p r tie rFull 0).isNone &&
        (fm32RawSettledPenCountUpToEnd p r tie (rFull.take 25) 10 > 0) &&
        (fm32RawSettledPenCountUpToEnd p r tie rFull 10 == 0) &&
        (fm32RawSettledPenEndingAtEnd p r tie (rFull.take 25) 10).isSome &&
        (fm32RawSettledPenEndingAtEnd p r tie rFull 10).isNone &&
        fm32RawHasPivotAtEnd p r tie (rFull.take 25) 10 &&
        !fm32RawHasPivotAtEnd p r tie rFull 10))) = true := by
  decide +kernel

/-- 在满足全相邻成笔前提的 `allAdjRaw18` 上，核验延迟 `k = 0` 在三类读数（合并列与原始列）上均失败，
同时核验 `k = 1` 读数相等以及 `fm32_merged_allAdj_penAt_end_window` 与
`fm32_raw_settled_allAdj_penAt_end_window` 的窗口边界。 -/
theorem fm32_witness_allAdj_delay_zero_counterexample :
    let mFull := mkMergedPoints allAdjRaw18
    let rFull := mkRawPoints allAdjRaw18
    6 + 0 < mFull.length ∧
    7 + 0 < rFull.length ∧
    sixRules.all (fun r => bothTies.all (fun tie =>
      -- 合并列 k=0 失败、k=1 相等（i=6 为首笔终点中心）
      (fm32MergedPenEndingAt r tie (mFull.take 7) 6).isNone &&
      (fm32MergedPenEndingAt r tie mFull 6).isSome &&
      (fm32MergedPenEndingAt r tie (mFull.take 8) 6 == fm32MergedPenEndingAt r tie mFull 6) &&
      (fm32MergedPenCountUpTo r tie (mFull.take 7) 6 == 0) &&
      (fm32MergedPenCountUpTo r tie mFull 6 == 1) &&
      (fm32MergedPenCountUpTo r tie (mFull.take 8) 6 == 1) &&
      (fm32MergedHasPivotAt r tie (mFull.take 7) 6 == false) &&
      (fm32MergedHasPivotAt r tie mFull 6 == true) &&
      (fm32MergedHasPivotAt r tie (mFull.take 8) 6 == true) &&
      -- 合并列第 0 笔端窗：截到 7 为 none，截到 8 即固定
      (fm32MergedPenAt r tie (mFull.take 7) 0).isNone &&
      (fm32MergedPenAt r tie (mFull.take 8) 0 == fm32MergedPenAt r tie mFull 0) &&
      bothPolicies.all (fun p =>
        -- 原始列 k=0 失败、k=1 相等
        (fm32RawPenCountUpToEnd p r tie (rFull.take 7) 6 == 0) &&
        (fm32RawPenCountUpToEnd p r tie rFull 6 == 1) &&
        (fm32RawPenCountUpToEnd p r tie (rFull.take 8) 6 == 1) &&
        (fm32RawHasPivotAtEnd p r tie (rFull.take 7) 6 == false) &&
        (fm32RawHasPivotAtEnd p r tie rFull 6 == true) &&
        (fm32RawHasPivotAtEnd p r tie (rFull.take 8) 6 == true) &&
        -- 原始列归并去末项后按终点右翼原始末端 i=7：k=0 失败、k=1 相等
        (fm32RawSettledPenAtRightEnd p r tie (rFull.take 8) 7).isNone &&
        (fm32RawSettledPenAtRightEnd p r tie rFull 7).isSome &&
        (fm32RawSettledPenAtRightEnd p r tie (rFull.take 9) 7 ==
          fm32RawSettledPenAtRightEnd p r tie rFull 7) &&
        -- 原始列归并去末项后第 0 笔端窗：截到 8 为 none，截到 9 即固定
        ((parsePens r (klineNormalize p (rFull.take 8)).dropLast tie)[0]?).isNone &&
        ((parsePens r (klineNormalize p (rFull.take 9)).dropLast tie)[0]? ==
          (parsePens r (klineNormalize p rFull).dropLast tie)[0]?)))) = true := by
  decide +kernel

/-- 全相邻成笔原始列追加包含于末笔右翼的 K 线：完整第 1 笔对象因 `stop.pivot.right` 扩展而改变，
但去掉末一笔后的第 0 笔、`fm32RawPenCountUpToEnd` 与 `fm32RawHasPivotAtEnd` 均不变。 -/
def rightWingExtendPref : List (Bar Nat) := mkRawPoints (allAdjRaw18.take 13)
def rightWingExtendFull : List (Bar Nat) := rightWingExtendPref ++ [⟨1, 2, by decide⟩]

theorem fm32_witness_raw_full_pen_rewrites_at_right_wing :
    bothPolicies.all (fun p =>
      decide (fm32RawAllAdjValid p oldPenRule rightWingExtendFull) &&
      bothTies.all (fun tie =>
        let p1 := parsePens oldPenRule (klineNormalize p rightWingExtendPref) tie
        let p2 := parsePens oldPenRule (klineNormalize p rightWingExtendFull) tie
        (p1.length == 2) && (p2.length == 2) &&
        (p1.dropLast == p2.dropLast) &&
        (p1[1]? != p2[1]?) &&
        (fm32RawPenCountUpToEnd p oldPenRule tie rightWingExtendPref 11 ==
          fm32RawPenCountUpToEnd p oldPenRule tie rightWingExtendFull 11) &&
        (fm32RawHasPivotAtEnd p oldPenRule tie rightWingExtendPref 11 ==
          fm32RawHasPivotAtEnd p oldPenRule tie rightWingExtendFull 11))) = true := by
  decide +kernel

/-! ## 第 8 项见证：同首尾、同长度、无等值平局且仅一处相邻失败的双合法分解 -/

/-- 20 根无包含点价序列：6 个局部分型极值两两严格相异（0, 10, 5, 12, 6, 20），
5 对相邻分型中仅第 3 对（中心 9 到 10）不成笔；在老笔与新笔下存在两条同首端、同尾端、同长度的合法分解。 -/
def uniqueSharpRaw20 : List Nat :=
  [2, 0, 3, 5, 8, 10, 9, 8, 7, 5, 12, 11, 9, 8, 6, 9, 13, 17, 20, 18]

private theorem sublist_6_0125 {α : Type _} (a b c d e f : α) :
    [a, b, c, f].Sublist [a, b, c, d, e, f] :=
  .cons_cons a (.cons_cons b (.cons_cons c (.cons d (.cons e (.cons_cons f .slnil)))))

private theorem sublist_6_0345 {α : Type _} (a b c d e f : α) :
    [a, d, e, f].Sublist [a, b, c, d, e, f] :=
  .cons_cons a (.cons b (.cons c (.cons_cons d (.cons_cons e (.cons_cons f .slnil)))))

private theorem sublist_of_len6_0125 {α : Type _} (xs : List α) (h : xs.length = 6) :
    [xs[0]'(by omega), xs[1]'(by omega), xs[2]'(by omega), xs[5]'(by omega)].Sublist xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact sublist_6_0125 a b c d e f

private theorem sublist_of_len6_0345 {α : Type _} (xs : List α) (h : xs.length = 6) :
    [xs[0]'(by omega), xs[3]'(by omega), xs[4]'(by omega), xs[5]'(by omega)].Sublist xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact sublist_6_0345 a b c d e f

/-- 否证第 8 项两轮加强候选（无包含 + 无等值平局 + 同首端 + 同尾端 + 同长度 + 至多一处相邻失败）：
在 `uniqueSharpRaw20` 上，`[1, 5, 9, 18]` 与 `[1, 10, 14, 18]` 同时满足 `ValidPenDecomp oldPenRule`
与 `ValidPenDecomp newPenRule`。 -/
theorem fm32_witness_uniqueness_same_head_last_no_tie :
    let bars := mkMergedPoints uniqueSharpRaw20
    let fs := scanLocalFractals bars
    let c1 := [fs[0]'(by decide), fs[1]'(by decide), fs[2]'(by decide), fs[5]'(by decide)]
    let c2 := [fs[0]'(by decide), fs[3]'(by decide), fs[4]'(by decide), fs[5]'(by decide)]
    IsInclusionFree bars ∧
    fs.map (fun f => (f.kind, f.center, f.extreme)) =
      [(.bottom, 1, 0), (.top, 5, 10), (.bottom, 9, 5),
       (.top, 10, 12), (.bottom, 14, 6), (.top, 18, 20)] ∧
    c1 ≠ c2 ∧
    c1.head? = c2.head? ∧
    c1.getLast? = c2.getLast? ∧
    c1.length = c2.length ∧
    ValidPenDecomp oldPenRule bars c1 ∧
    ValidPenDecomp oldPenRule bars c2 ∧
    ValidPenDecomp newPenRule bars c1 ∧
    ValidPenDecomp newPenRule bars c2 ∧
    (penPivots oldPenRule bars .preferEarlier).map LocalFractal.center = [1, 10, 14, 18] ∧
    (penPivots oldPenRule bars .preferLater).map LocalFractal.center = [1, 10, 14, 18] := by
  dsimp only
  have hfs : (scanLocalFractals (mkMergedPoints uniqueSharpRaw20)).length = 6 := by decide
  have hsub1 := sublist_of_len6_0125 (scanLocalFractals (mkMergedPoints uniqueSharpRaw20)) hfs
  have hsub2 := sublist_of_len6_0345 (scanLocalFractals (mkMergedPoints uniqueSharpRaw20)) hfs
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl, rfl,
    ⟨hsub1, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨hsub2, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨hsub1, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨hsub2, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, by decide +kernel⟩


/-! ## 第 7、8 项见证（追加，核验工位建议）：抹除不是声明式语义强制的 -/

private theorem sublist_11_0369 {α : Type _} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    [a0, a3, a6, a9].Sublist [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] :=
  .cons_cons a0 (.cons a1 (.cons a2 (.cons_cons a3 (.cons a4 (.cons a5 (.cons_cons a6
    (.cons a7 (.cons a8 (.cons_cons a9 (.cons a10 .slnil))))))))))

private theorem sublist_of_len11_0369 {α : Type _} (xs : List α) (h : xs.length = 11) :
    [xs[0]'(by omega), xs[3]'(by omega), xs[6]'(by omega), xs[9]'(by omega)].Sublist xs := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ |
    ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact sublist_11_0369 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10

/-- 手给输入：28 根六价点价无包含列 `erasureFull28`（前 25 根是 `fm32_witness_dropLast_erased_all_rules` 的前缀）。
老笔规则下 `parsePens` 在整列上两种破平都输出空笔表（前缀已报出的笔全部撤销），而保留前缀三笔并续接到顶 `5` 的端点链
（中心 `1, 10, 19, 25`）仍满足 `ValidPenDecomp`：整列笔表被抹除是解析器的回溯取舍，不是声明式合法性所强制。 -/
theorem fm32_witness_erasure_not_forced_by_validPenDecomp :
    let bars := mkMergedPoints erasureFull28
    let fs := scanLocalFractals bars
    let keep := [fs[0]'(by decide), fs[3]'(by decide), fs[6]'(by decide), fs[9]'(by decide)]
    IsInclusionFree bars ∧
    keep.map LocalFractal.center = [1, 10, 19, 25] ∧
    ValidPenDecomp oldPenRule bars keep ∧
    (parsePens oldPenRule (mkMergedPoints erasurePref25) .preferEarlier).dropLast ≠ [] ∧
    parsePens oldPenRule bars .preferEarlier = [] ∧
    parsePens oldPenRule bars .preferLater = [] := by
  dsimp only
  have hfs : (scanLocalFractals (mkMergedPoints erasureFull28)).length = 11 := by decide +kernel
  have hsub := sublist_of_len11_0369 (scanLocalFractals (mkMergedPoints erasureFull28)) hfs
  refine ⟨by decide +kernel, by decide +kernel,
    ⟨hsub, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, by decide +kernel, by decide +kernel⟩


/-! ## 第 4 项见证（追加，合稿工位补强）：站上边沿并出现非共根反向顶分型仍不成笔 -/

/-- 手给输入：6 根无包含点价列 `[1, 0, 1, 0, 2, 0]`。
首分型是中心在 `1` 的底分型（`first = 0`，`extreme = 0`，`fractalEdge = 1`），
随后在 `first = 3`（中心 `4`）处出现与底分型不共根且极值 `2` 严格高于 `fractalEdge = 1` 的顶分型，
但六种常用笔规则与两种破平、两种初始包含策略下 `parsePens` 均输出 0 笔。 -/
def standAboveWithTopRaw6 : List Nat := [1, 0, 1, 0, 2, 0]

/-- 在 `standAboveWithTopRaw6` 上，底分型之后已出现严格站上其 `fractalEdge` 且首根相距 3 的顶分型，
但在全部六种笔规则、两种破平与两种初始包含策略下仍产出 0 笔（跨度不足）。 -/
theorem fm32_witness_fractalEdge_not_sufficient_with_top :
    let m := mkMergedPoints standAboveWithTopRaw6
    let fs := scanLocalFractals m
    IsInclusionFree m ∧
    fs.length = 4 ∧
    (match fs[0]?, fs[3]? with
      | some a, some b =>
        decide (a.kind = .bottom ∧ a.first = 0 ∧ a.center = 1 ∧ a.extreme = 0 ∧ fractalEdge a = 1) &&
        decide (b.kind = .top ∧ b.first = 3 ∧ b.center = 4 ∧ b.extreme = 2) &&
        decide (a.first + 3 ≤ b.first ∧ fractalEdge a < b.extreme)
      | _, _ => false) = true ∧
    sixRules.all (fun r => bothTies.all (fun tie =>
      (parsePens r m tie).isEmpty &&
      bothPolicies.all (fun p =>
        (parsePens r (klineNormalize p (mkRawPoints standAboveWithTopRaw6)) tie).isEmpty))) = true := by
  decide +kernel

end

end ChanTest.PenBasicsWitnesses
