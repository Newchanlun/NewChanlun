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

/-- 由自然数点价列构造零宽单根合并 K 线列，每项以从零起算的位置作为原始来源跨度与极值下标。 -/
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

/-! ## 去掉末一笔后的笔表被延拓抹除、区间内改写与全相邻成笔前缀稳定见证 -/

/-- 手给 6 根四价（取值 1 至 4）循环单元 `[2, 1, 2, 3, 4, 3]`。 -/
def waveUnit : List Nat := [2, 1, 2, 3, 4, 3]

/-- 手给 25 根四价点价前缀（4 个 `waveUnit` 后接 `[2]`），用作延拓抹除见证的前缀输入。 -/
def erasurePref25 : List Nat :=
  waveUnit ++ waveUnit ++ waveUnit ++ waveUnit ++ [2]

/-- 手给 23 根四价点价前缀（3 个 `waveUnit` 后接 `[2, 1, 2, 3, 4]`），用作延拓抹除见证的另一前缀输入。 -/
def erasurePref23 : List Nat :=
  waveUnit ++ waveUnit ++ waveUnit ++ [2, 1, 2, 3, 4]

/-- 手给 28 根六价点价列，在 `erasurePref25` 后接 3 根 `[5, 0, 1]`（取值 0 至 5）。 -/
def erasureFull28 : List Nat := erasurePref25 ++ [5, 0, 1]

/-- 手给 26 根六价点价列，在 `erasurePref23` 后接 3 根 `[5, 0, 1]`（取值 0 至 5）。 -/
def erasureFull26 : List Nat := erasurePref23 ++ [5, 0, 1]

/-- 在手给点价列 `erasurePref25` 与 `erasureFull28` 及 `erasurePref23` 与 `erasureFull26` 上：`mkMergedPoints erasureFull28` 与 `mkMergedPoints erasureFull26` 均无包含；
在 `oldPenRule` 与 `.preferEarlier` 下，
合并列 `mkMergedPoints erasurePref23` 与 `mkMergedPoints erasurePref25` 的 `penOnlineState` 分别为 `some ⟨.up, .extending⟩` 与 `some ⟨.up, .forming⟩`；
在手给 `sixRules` 与 `bothTies` 下，两对合并列均满足前缀笔表的 `.dropLast` 非空而整列 `parsePens` 为空；在手给 `bothPolicies`、
`sixRules` 与 `bothTies` 下，
原始列 `erasurePref25` 与 `erasureFull28` 经 `klineNormalize` 后同样满足前缀笔表的 `.dropLast` 非空而整列 `parsePens` 为空。 -/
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

/-- 手给 18 根自然数点价列，用作区间内延拓改写 `dropLast` 见证的原始输入。 -/
def withinBoundsRaw : List Nat :=
  [4, 2, 0, 4, 2, 4, 0, 4, 3, 4, 4, 2, 1, 4, 5, 0, 4, 2]

/-- 在手给 18 根点价列 `withinBoundsRaw` 经 `klineNormalize ⟨.up⟩` 得到的合并列 `full` 上，
前 14 根合并项 `pref` 的价格均落在 `[0, 5]`、剩余合并项 `tail` 的价格均落在 `[0, 4]`；
在 `oldPenRule` 与 `.preferEarlier` 下，`pref` 解析出 2 笔（起终点中心为 `[(2, 7), (7, 11)]`），
`full` 解析出 1 笔（`[(2, 13)]`），且 `pref` 笔表的 `dropLast` 不是 `full` 笔表的前缀。 -/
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

/-- 手给 18 根自然数点价列，用作全相邻成笔子类前提可满足性与延迟 0 反例的输入。 -/
def allAdjRaw18 : List Nat :=
  [1, 0, 1, 2, 3, 4, 5, 4, 3, 2, 1, 0, 1, 2, 3, 4, 5, 4]

/-- 在手给点价列 `allAdjRaw18`（18 根）及其前 13 根前缀上：对手给 `sixRules`、`bothPolicies` 与 `bothTies`，
合并列满足 `fm32AllAdjValid`、原始列满足 `fm32RawAllAdjValid` 与 `fm32RawSettledAllAdjValid`，且合并列笔表、
原始列归并解析后去掉末一笔的笔表、原始列归并去末项后解析的笔表均保持前缀关系；
同时在 `oldPenRule` 与 `.preferEarlier` 下，合并列前 13 根产出 2 笔、整列 18 根产出 3 笔。 -/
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

/-! ## 分型边沿规则的必要性边界与不充分性见证 -/

/-- 手给 7 根点价列 `[10, 0, 2, 3, 4, 5, 4]`：中心 1 处底分型的 `fractalEdge = 10`，
中心 5 处顶分型的 `extreme = 5`（小于 10）。 -/
def edgeBypassRaw7 : List Nat := [10, 0, 2, 3, 4, 5, 4]

/-- 手给 8 根点价列 `[10, 0, 2, 3, 4, 5, 6, 5]`：中心 1 处底分型的 `fractalEdge = 10`，
中心 6 处顶分型的 `extreme = 6`（小于 10）。 -/
def edgeBypassRaw8 : List Nat := [10, 0, 2, 3, 4, 5, 6, 5]

/-- 手给 7 根区间原始 K 线列，
用于构造 `oldPenRule` 下 `a.right.range.hi = b.extreme = 5` 而 `fractalEdge a = 10` 的等号例。 -/
def rightWingTightRaw : List (Bar Nat) :=
  mkRawBars [(10, 10), (0, 2), (1, 5), (0, 3), (1, 4), (2, 5), (1, 4)]

/-- 在手给输入上的具体见证（`parsePens` 取默认破平 `.preferEarlier`）：无包含合并列 `mkMergedPoints edgeBypassRaw7`（7 根，
2 个局部分型 `(.bottom, 0, 10)` 与 `(.top, 5, 4)`）在 `oldPenRule` 与 `newPenRule` 下各成 1 笔、
开启 `disjointFractalPenRule` 后均 0 笔；无包含合并列 `mkMergedPoints edgeBypassRaw8`（8 根，
2 个局部分型 `(.bottom, 0, 10)` 与 `(.top, 6, 5)`）在 `sixBarPenRule` 下成 1 笔、
开启 `disjointFractalPenRule` 后 0 笔；
在 `klineNormalize ⟨.up⟩ rightWingTightRaw` 上首尾分型满足 `ValidPenPair oldPenRule`、
`a.right.range.hi = b.extreme` 且 `b.extreme < fractalEdge a`；
在 `mkMergedPoints allAdjRaw18` 上前两分型满足 `ValidPenPair (disjointFractalPenRule oldPenRule)` 且 `fractalEdge a < b.extreme`、
`a.extreme < fractalEdge b`。 -/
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

/-- 手给 6 根点价列 `[2, 0, 1, 3, 4, 5]`：前 3 根构成底分型（`extreme = 0`，`fractalEdge = 2`），后 3 根严格高于 2 且单调上升。 -/
def standAboveMonotone : List Nat := [2, 0, 1, 3, 4, 5]

/-- 手给 6 根点价列 `[3, 1, 2, 4, 0, 1]`：前 3 根构成底分型（`extreme = 1`，`fractalEdge = 3`），下标 3 处取值 `4 > 3`，
下标 4 处取值 `0 < 1`。 -/
def standAboveThenBreak : List Nat := [3, 1, 2, 4, 0, 1]

/-- 在手给无包含合并列 `mkMergedPoints standAboveMonotone`（首分型为底 `0`、边沿 `2`，
下标 3 起均满足 `2 < lo`）与 `mkMergedPoints standAboveThenBreak`（首分型为底 `1`、边沿 `3`，下标 3 满足 `3 < lo`、
下标 4 满足 `lo < 1`）上，对手给 `sixRules` 与默认破平 `.preferEarlier`，`parsePens` 均为空，
以此见证仅站上底分型 `fractalEdge` 不足以成笔。 -/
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

/-! ## 三条笔规则两两分离、非单调性与长度边界见证 -/

/-- 手给 7 根原始点价列 `[2, 0, 2, 2, 3, 5, 4]`，用作新笔成 1 笔而老笔与六单位均为 0 笔的分离输入。 -/
def sepNewOnlyRaw7 : List Nat := [2, 0, 2, 2, 3, 5, 4]

/-- 手给 7 根原始点价列 `[2, 0, 1, 2, 3, 4, 3]`，用作老笔与新笔各成 1 笔而六单位为 0 笔的分离输入。 -/
def sepOldNewNotSixRaw7 : List Nat := [2, 0, 1, 2, 3, 4, 3]

/-- 手给 8 根原始点价列 `[2, 0, 2, 2, 2, 3, 5, 4]`，用作新笔与六单位各成 1 笔而老笔为 0 笔的分离输入。 -/
def sepSixNewNotOldRaw8 : List Nat := [2, 0, 2, 2, 2, 3, 5, 4]

/-- 在手给原始点价列 `sepNewOnlyRaw7`（原始 7 根，归并 6 根）、`sepOldNewNotSixRaw7`（原始 7 根，
归并 7 根）与 `sepSixNewNotOldRaw8`（原始 8 根，归并 6 根）上，
对手给 `bothPolicies` 与 `bothTies`：`parsePens` 在三例上的笔数（依次对应 `oldPenRule`、`newPenRule`、
`sixBarPenRule`）分别为 `(0, 1, 0)`、`(1, 1, 0)` 与 `(0, 1, 1)`，由此在归并输出上将三条规则两两区分。 -/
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

/-- 在手给边界长度前缀 `m5 := (mkMergedPoints allAdjRaw18).take 5`（合并长 5）、
`r6 := (mkRawPoints sepNewOnlyRaw7).take 6`（原始长 6）与 `r7 := (mkRawPoints sepSixNewNotOldRaw8).take 7`（原始长 7）上，
见证长度下界定理前提非空：对手给 `sixRules` 与 `bothTies`，`parsePens r m5 tie` 为空；
对手给 `bothPolicies` 与 `bothTies`，`r6` 经归并后在 `oldPenRule` 与 `newPenRule` 下笔表为空，
`r7` 经归并后在 `sixBarPenRule` 下笔表为空（本定理不证下界紧性）。 -/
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

/-- 手给 7 根非归并合并 K 线列：点价取 `[2, 0, 1, 2, 3, 4, 3]`，各根 `source` 均取 `⟨0, 0, le_rfl⟩`，
前两根（下标 0 与 1）的 `lowAt` 与 `highAt` 取 `0`，后五根取 `1`。 -/
def unnormalizedOldNotNew : List (MergedBar Nat) :=
  (([2, 0, 1, 2, 3, 4, 3] : List Nat).zipIdx).map fun (v, i) =>
    let idx := if i ≤ 1 then 0 else 1
    ⟨⟨v, v, le_rfl⟩, ⟨0, 0, le_rfl⟩, idx, idx⟩

/-- 在手给非归并合并列 `unnormalizedOldNotNew` 上：`IsInclusionFree` 成立，`scanLocalFractals` 恰扫出 2 个局部分型，
且首尾一对满足 `ValidPenPair oldPenRule` 而不满足 `ValidPenPair newPenRule`，
以此见证脱离 `klineNormalize` 来源约束时 `ValidPenPair oldPenRule` 不蕴含 `ValidPenPair newPenRule`。 -/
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

/-- 手给 14 根原始点价列，用作 `oldPenRule` 笔数多于 `newPenRule` 的输入。 -/
def oldMoreThanNewRaw : List Nat := [3, 5, 2, 5, 2, 0, 1, 6, 5, 3, 3, 1, 6, 4]

/-- 手给 15 根原始点价列，用作 `sixBarPenRule` 笔数多于 `newPenRule` 的输入。 -/
def sixMoreThanNewRaw : List Nat := [0, 4, 0, 0, 1, 0, 1, 4, 3, 1, 2, 2, 1, 3, 6]

/-- 在手给原始点价列 `oldMoreThanNewRaw`（14 根）与 `sixMoreThanNewRaw`（15 根）经 `klineNormalize ⟨.up⟩` 得到的归并列上，
取破平 `.preferEarlier`：`oldPenRule` 在前者上输出 2 笔而 `newPenRule` 输出 1 笔，
`sixBarPenRule` 在后者上输出 2 笔而 `newPenRule` 输出 1 笔，见证 `parsePens` 总笔数不随单笔规则包含关系单调。 -/
theorem fm32_witness_old_and_six_more_pens_than_new :
    let m1 := klineNormalize ⟨.up⟩ (mkRawPoints oldMoreThanNewRaw)
    let m2 := klineNormalize ⟨.up⟩ (mkRawPoints sixMoreThanNewRaw)
    (parsePens oldPenRule m1 .preferEarlier).length = 2 ∧
    (parsePens newPenRule m1 .preferEarlier).length = 1 ∧
    (parsePens sixBarPenRule m2 .preferEarlier).length = 2 ∧
    (parsePens newPenRule m2 .preferEarlier).length = 1 := by
  decide +kernel

/-! ## 单根合并 K 线在两条历史中保留分型与笔终点判定相反见证 -/

/-- 在手给无包含合并列上：点价列 `[1, 0]` 与 `[1, 0, 1]` 打包的合并列在下标 1 处拥有相同的 `MergedBar`，
但在手给 `sixRules` 与 `bothTies` 下 `fm32MergedHasPivotAt` 在下标 1 处分别取 `false` 与 `true`；
`(mkMergedPoints allAdjRaw18).take 7`（7 根）与 `.take 8`（8 根）在下标 6 处拥有相同的 `MergedBar`，
但在手给 `sixRules` 与 `bothTies` 下 `fm32MergedPenEndingAt` 在下标 6 处的 `.isSome` 分别取 `false` 与 `true`。 -/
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

/-! ## 延迟后撤销单点见证、全相邻成笔延迟 0 反例与右翼扩展见证 -/

/-- 单点延迟撤销见证（非任意 `k` 的无界族）：在手给 28 根六价点价列 `erasureFull28` 及其前 25 根前缀（满足 `10 + 14 < 28` 与 `0 + 24 < 28`）上，
对手给 `sixRules` 与 `bothTies`，合并列上 `fm32MergedSettledPenAt`（`j = 0`）、
`fm32MergedSettledPenCountUpTo`（`i = 10`）、`fm32MergedSettledPenEndingAt`（终点中心 `10`）、
`fm32MergedSettledPenStartingAt`（起点中心 `1`）与 `fm32MergedHasPivotAt`（`i = 10`）均由前缀的 `isSome`、
大于 `0` 或 `true` 变为整列的 `isNone`、`0` 或 `false`；对手给 `bothPolicies`、`sixRules` 与 `bothTies`，
原始列上 `fm32RawSettledPenAt`（`j = 0`）、`fm32RawSettledPenCountUpToEnd`（`i = 10`）、
`fm32RawSettledPenEndingAtEnd`（`i = 10`）与 `fm32RawHasPivotAtEnd`（`i = 10`）同样由前缀的 `isSome`、
大于 `0` 或 `true` 变为整列的 `isNone`、`0` 或 `false`。 -/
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

/-- 在手给 18 根点价列 `allAdjRaw18` 上，对手给 `sixRules` 与 `bothTies`：合并列在 `i = 6` 处，`fm32MergedPenEndingAt`、
`fm32MergedPenCountUpTo` 与 `fm32MergedHasPivotAt` 在 `take 7`（`k = 0`）均与整列不同、
在 `take 8`（`k = 1`）均与整列相同，第 0 笔 `fm32MergedPenAt` 在 `take 7` 为 `none`、在 `take 8` 与整列相同；
对手给 `bothPolicies`、`sixRules` 与 `bothTies`，
原始列在 `i = 6` 处 `fm32RawPenCountUpToEnd` 与 `fm32RawHasPivotAtEnd` 在 `take 7` 与整列不同、
在 `take 8` 与整列相同，在 `i = 7` 处 `fm32RawSettledPenAtRightEnd` 与归并去末项第 0 笔在 `take 8` 为 `none`、
在 `take 9` 与整列相同。 -/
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

/-- 手给 13 根原始点价 K 线前缀（取自 `allAdjRaw18.take 13`），用作末笔右翼包含延拓见证的前缀输入。 -/
def rightWingExtendPref : List (Bar Nat) := mkRawPoints (allAdjRaw18.take 13)
/-- 在 `rightWingExtendPref` 末尾接一根手给 K 线 `⟨1, 2, _⟩` 得到的原始列。 -/
def rightWingExtendFull : List (Bar Nat) := rightWingExtendPref ++ [⟨1, 2, by decide⟩]

/-- 在两种初始包含策略、两种破平下，按 `oldPenRule`：手给延拓列 `rightWingExtendFull` 满足 `fm32RawAllAdjValid`；
前缀 `rightWingExtendPref` 与延拓列的 `parsePens` 都是 2 笔，去掉末笔后相同，第 2 笔（下标 1）不同；
原始下标 11 处的 `fm32RawPenCountUpToEnd` 与 `fm32RawHasPivotAtEnd` 在两列上相同。 -/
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

/-! ## 同首尾、同长度且分型极值两两相异的双合法分解见证 -/

/-- 手给 20 根自然数点价列，用作同首尾、同长度双合法分解见证的输入。 -/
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

/-- 在手给 20 根点价列 `uniqueSharpRaw20` 打包的无包含合并列上：`scanLocalFractals` 扫出 6 个极值两两相异的局部分型 `[(.bottom, 1, 0), (.top, 5, 10), (.bottom, 9, 5), (.top, 10, 12), (.bottom, 14, 6), (.top, 18, 20)]`；
子列 `c1 = [fs[0], fs[1], fs[2], fs[5]]`（中心 `[1, 5, 9, 18]`）与 `c2 = [fs[0], fs[3], fs[4], fs[5]]`（中心 `[1, 10, 14, 18]`）不同但同首端、
同尾端、同长度，且同时满足 `ValidPenDecomp oldPenRule` 与 `ValidPenDecomp newPenRule`；
`penPivots oldPenRule` 在 `.preferEarlier` 与 `.preferLater` 下中心列均为 `[1, 10, 14, 18]`（本定理不额外断言相邻分型成笔失败的次数）。 -/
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


/-! ## 解析器清空笔表时声明式合法分解仍可保留前缀笔的见证 -/

private theorem sublist_11_0369 {α : Type _} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    [a0, a3, a6, a9].Sublist [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] :=
  .cons_cons a0 (.cons a1 (.cons a2 (.cons_cons a3 (.cons a4 (.cons a5 (.cons_cons a6
    (.cons a7 (.cons a8 (.cons_cons a9 (.cons a10 .slnil))))))))))

private theorem sublist_of_len11_0369 {α : Type _} (xs : List α) (h : xs.length = 11) :
    [xs[0]'(by omega), xs[3]'(by omega), xs[6]'(by omega), xs[9]'(by omega)].Sublist xs := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ |
    ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact sublist_11_0369 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10

/-- 在手给 28 根六价点价列 `erasureFull28` 打包的无包含合并列 `bars` 上：在 `oldPenRule` 下，
前缀 `mkMergedPoints erasurePref25` 取 `.preferEarlier` 时 `(parsePens oldPenRule (mkMergedPoints erasurePref25) .preferEarlier).dropLast` 非空，
而整列 `bars` 在 `.preferEarlier` 与 `.preferLater` 下 `parsePens` 均为空；
同时 4 个端点的子列 `keep`（中心 `[1, 10, 19, 25]`，共 3 笔，
即前缀保留端点 `[1, 10, 19]` 构成的两笔再续一笔至中心 `25`）仍满足 `ValidPenDecomp oldPenRule bars keep`（本定理正文对前缀仅断言 `.dropLast ≠ []`）。 -/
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


/-! ## 站上边沿且出现非共根反向顶分型仍不成笔见证 -/

/-- 手给输入：6 根无包含点价列 `[1, 0, 1, 0, 2, 0]`。
首分型是中心在 `1` 的底分型（`first = 0`，`extreme = 0`，`fractalEdge = 1`），
随后在 `first = 3`（中心 `4`）处出现与底分型不共根且极值 `2` 严格高于 `fractalEdge = 1` 的顶分型，
但六种常用笔规则与两种破平、两种初始包含策略下 `parsePens` 均输出 0 笔。 -/
def standAboveWithTopRaw6 : List Nat := [1, 0, 1, 0, 2, 0]

/-- 在手给 6 根点价列 `standAboveWithTopRaw6` 上：合并列 `mkMergedPoints standAboveWithTopRaw6` 无包含且扫出 4 个局部分型，
其中 `fs[0]` 为底分型（`first = 0`、`center = 1`、`extreme = 0`、`fractalEdge = 1`），
`fs[3]` 为顶分型（`first = 3`、`center = 4`、`extreme = 2`），
满足 `a.first + 3 ≤ b.first` 与 `fractalEdge a < b.extreme`；
在手给 `sixRules` 与 `bothTies` 下合并列 `parsePens` 为空，且对手给 `bothPolicies`、
`sixRules` 与 `bothTies` 原始列经 `klineNormalize` 后 `parsePens` 均为空。 -/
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
