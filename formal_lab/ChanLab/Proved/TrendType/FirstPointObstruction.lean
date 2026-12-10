module

public import ChanLab.Proved.TrendType.Defs
public import ChanLab.Proved.Signal.CrossBlockFirstBuy

/-!
# 贴尾归并块的一类点障碍（#2634 走势类型层）

本模块承载 TT3 的一般结构定理。被否证的存在陈述位于
`ChanLab.Refuted.TrendType.MergedFirstPointReachable`。
-/

namespace ChanLab.TrendType

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.TrendTypeBasics ChanLab.Signal

universe u

public section

theorem chainToFinished_last_center_stop {P : Type u} [LinearOrder P]
    {xs : List (Seg P)} {g : List (AtomicBlock xs)} (hne : g ≠ [])
    (hch : g.IsChain (fun a b => a.stop = b.first)) :
    (chainToFinished g hne hch).centers.getLast?.map Center.stop =
      some (chainToFinished g hne hch).stop := by
  change (g.map AtomicBlock.center).getLast?.map Center.stop = some (g.getLast hne).stop
  rw [List.getLast?_map, List.getLast?_eq_some_getLast hne]
  simp [AtomicBlock.tightStop]

theorem chainToFinished_reverse_head_not_lt_cut {P : Type u} [LinearOrder P]
    {xs : List (Seg P)} {g : List (AtomicBlock xs)} (hne : g ≠ [])
    (hch : g.IsChain (fun a b => a.stop = b.first))
    {z prev : Center P} {rest : List (Center P)}
    (hrev : (chainToFinished g hne hch).centers.reverse = z :: prev :: rest)
    {cut : Nat} (hcut : (chainToFinished g hne hch).stop = cut) :
    ¬ z.stop < cut := by
  have hzlast : (chainToFinished g hne hch).centers.getLast? = some z := by
    rw [← List.head?_reverse, hrev]
    rfl
  have hlast := chainToFinished_last_center_stop hne hch
  rw [hzlast] at hlast
  have hz : z.stop = (chainToFinished g hne hch).stop := Option.some.inj hlast
  omega

theorem firstPoint_false_of_completed_chainToFinished {P : Type u} [LinearOrder P]
    (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) (cut : Nat)
    (hall : ∀ b ∈ d.ledger.completed,
      ∃ (g : List (AtomicBlock d.steps)) (hne : g ≠ [])
        (hch : g.IsChain (fun a b => a.stop = b.first)),
        b = chainToFinished g hne hch) :
    firstPoint d judge side cut = false := by
  unfold firstPoint
  rw [Bool.and_eq_false_iff]
  right
  rw [List.any_eq_false]
  intro b hb
  obtain ⟨g, hne, hch, rfl⟩ := hall b hb
  intro hany
  rw [Bool.and_eq_true] at hany
  let b := chainToFinished g hne hch
  let trend := match side with | .up => TrendKind.downtrend | .down => TrendKind.uptrend
  by_cases hleft : b.stop = cut ∧ classifyTrend b = some trend
  · have hmatch := hany.2
    cases hrev : (chainToFinished g hne hch).centers.reverse with
    | nil => simp [hrev] at hmatch
    | cons z rest =>
      cases rest with
      | nil => simp [hrev] at hmatch
      | cons prev rest2 =>
        have hnot : ¬ z.stop < cut :=
          chainToFinished_reverse_head_not_lt_cut hne hch hrev hleft.1
        cases hclose : d.closingDir? (cut - 1) with
        | none => simp [hrev, hclose] at hmatch
        | some closing =>
          cases hprice : d.prices? (cut - 1) with
          | none => simp [hrev, hclose, hprice] at hmatch
          | some prices =>
            simp [hrev, hclose, hprice, hnot] at hmatch
  · have hleft' : b.stop = cut ∧ classifyTrend b = some trend :=
      of_decide_eq_true hany.1
    exact hleft hleft'

/-- 与跨块代理对照：已有 9 段见证使 `crossBlockFirstBuy` 为真，但这不是主线 `firstPoint` 的见证。 -/
theorem crossBlockFirstBuy_control_witness :
    (match decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
        cbFirstBuyBase9.toAltSeq.items with
    | some d => crossBlockFirstBuy d ampStrengthNat 8
    | none => false) = true := by
  decide +kernel

end

end ChanLab.TrendType
