module

public import ChanLab.Proved.Tower.TenorCases

/-!
# 已否证：将第 1 层底层结构保护价位由严格高于 `GG₁` 放宽为不低于 `GG₁` 仍锁定首切点（#2634 猜想第三批辛，T2 锐度）

22 段反例 `tenorStopGeGG1_22` 及其 16 段前缀 `tenorStopGeGG1_16`：
在 16 段前缀上第 1 层首切点为 `4`（对应底层坐标 `q₁ = 12`、`z1[0..4]` 向上离开、`GG₁ = 24`）；
在 22 段延长上从底层下标 `12` 起所有底层段低点均满足 `24 ≤ s.range.lo`（仅触及 `GG₁ = 24`），
第 1 层首切点即由 `4` 改写为 `7`。
结合 `zigzag_layer1_structural_stop_up_base_segs` 与 `zigzag_layer1_structural_stop_up_endpoints`，
严格高于 `GG₁` 是底层价格保护的精确最紧门槛。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order

@[expose] public section

/-- 被否证陈述（T2 价位锐度）：
将第 1 层底层结构保护条件放宽为「从 `q₁` 起所有底层段低点满足 `GG₁ ≤ s.range.lo`（允许触及 `GG₁`）」，
仍足以保持第 1 层首切点为 `j₁`。 -/
def Layer1StopWeakGeGG : Prop :=
  ∀ (xs ys : Zigzag Nat) (upX upY : Stage Nat) (seed1 j1 q : Nat) (z1 : Center Nat) (lv1 : Seg Nat),
    xs.toAltSeq.items <+: ys.toAltSeq.items →
    layer1StageOf xs.toAltSeq = some upX →
    layer1StageOf ys.toAltSeq = some upY →
    (walkRow (carryNineRule CarryNineParams.default) 1 upX.items [] 0).head? = some j1 →
    firstSeedFrom upX.items 0 = some seed1 →
    Center.window? upX.items seed1 j1 = some z1 →
    upX.items[j1]? = some lv1 →
    z1.leavesUp lv1 →
    upX.raw[j1]? = some q →
    (∀ t, q ≤ t → ∀ s, ys.toAltSeq.items[t]? = some s → z1.zZone.hull.hi ≤ s.range.lo) →
    (walkRow (carryNineRule CarryNineParams.default) 1 upY.items [] 0).head? = some j1

end

public section

/-- 内核否定证明：以 22 段反例 `tenorStopGeGG1_22` 否证 `Layer1StopWeakGeGG`。 -/
theorem Layer1StopWeakGeGG_refuted : ¬ Layer1StopWeakGeGG := by
  intro h
  have hwit := tenorStopGeGG1_22_kernel
  cases hupX : layer1StageOf tenorStopGeGG1_16.toAltSeq with
  | none =>
    have h1 := hwit.2.2.2.2.1; rw [hupX] at h1; cases h1
  | some upX =>
    cases hupY : layer1StageOf tenorStopGeGG1_22.toAltSeq with
    | none =>
      have h2 := hwit.2.2.2.2.2.1; rw [hupY] at h2; cases h2
    | some upY =>
      have h1 := hwit.2.2.2.2.1; rw [hupX] at h1; simp only [Option.bind_some] at h1
      have h2 := hwit.2.2.2.2.2.1; rw [hupY] at h2; simp only [Option.map_some, Option.some.injEq] at h2
      cases hz1 : Center.window? upX.items 0 4 with
      | none => rw [hz1] at h1; cases h1
      | some z1 =>
        cases hlv1 : upX.items[4]? with
        | none => rw [hz1, hlv1] at h1; cases h1
        | some lv1 =>
          rw [hz1, hlv1] at h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h1
          have hheadX : (walkRow (carryNineRule CarryNineParams.default) 1 upX.items [] 0).head? = some 4 := by
            rw [h1.1]; rfl
          have hseed1 : firstSeedFrom upX.items 0 = some 0 := by
            have hwf1 := window?_info hz1
            have hwin3 : (Center.window? upX.items 0 3).isSome = true := by
              have hex3 : upX.items.extract 0 3 = [z1.a, z1.b, z1.c] := by
                have htake3 : upX.items.extract 0 3 = (upX.items.extract 0 4).take 3 := by
                  simp [List.extract, List.take_take]
                rw [htake3, hwf1.2.2.2.2]
                rfl
              unfold Center.window?
              have hle3 : ¬ (3 > upX.items.length) := by omega
              simp [hle3, hex3, z1.seed]
            unfold firstSeedFrom
            cases hlen : upX.items.length with
            | zero => omega
            | succ n =>
              have hhead : ((List.range (n + 1 - 0)).map (0 + ·)) =
                  0 :: ((List.range n).map (fun x => x + 1)) := by
                simp [List.range_succ_eq_map]
              rw [hhead, List.find?_cons_of_pos (by simpa using hwin3)]
          have hup1 : z1.leavesUp lv1 := of_decide_eq_true h1.2.2.2
          have hguard : ∀ t, 12 ≤ t → ∀ s, tenorStopGeGG1_22.toAltSeq.items[t]? = some s →
              z1.zZone.hull.hi ≤ s.range.lo := by
            intro t ht s hget
            rw [h1.2.2.1]
            have hall := List.all_eq_true.mp hwit.2.2.2.2.2.2
            have hdrop : (tenorStopGeGG1_22.toAltSeq.items.drop 12)[t - 12]? = some s := by
              rw [List.getElem?_drop, show 12 + (t - 12) = t by omega]
              exact hget
            exact of_decide_eq_true (hall s (List.mem_of_getElem? hdrop))
          have hheadY := h tenorStopGeGG1_16 tenorStopGeGG1_22 upX upY 0 4 12 z1 lv1
            hwit.1 hupX hupY hheadX hseed1 hz1 hlv1 hup1 h1.2.1 hguard
          rw [h2] at hheadY
          simp at hheadY

end

end ChanLab.Tower
