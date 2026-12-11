module

public import ChanLab.Proved.Signal.NT17Reversal.Tape
public import Chan.Proofs.CanonicalTowerExistence

/-! # NT-17 的同塔坐标与认证起点
`rawCut? m k` 和 `stageBook? m o` 选择同一座塔上的层，包括顶层。 -/

@[expose] public section

namespace ChanLab.Signal.NT17Reversal

open Chan.Defs Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal
open ChanLab.Tower ChanLab.Signal Chan.Proofs.CanonicalTower
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def lowerCuts : List Nat := [0,9,18,27,34,43,52,61,71,80,89,98,105,114,123,132,141]
def cutRows := [lowerCuts,[0,71,141]]

-- 先给定同一行的实塔再用 canonicalCuts 与构造器等式识别，供各个观察起点共用。
def tower : LevelTower rule coarseDir base := ⟨⟨[⟨lowerCuts,by decide +kernel,by decide +kernel,by decide +kernel⟩,
    ⟨[0,71,141],by decide +kernel,by decide +kernel,by decide +kernel⟩],by decide +kernel⟩,
    by decide +kernel, by decide +kernel⟩

/-- 规范与确认两种行走均返回这两行；认证和取坐标可以共用同一座塔。 -/
theorem canonical_tower :
    canonicalTower? rule coarseDir zig.toAltSeq = some tower ∧ ValidDecomp tower = true ∧ IsLocalCanonical tower = true ∧
    canonicalCuts rule coarseDir base = cutRows ∧ confirmedCuts rule coarseDir base = cutRows := by
  have computed : canonicalCuts rule coarseDir base = cutRows := by decide +kernel
  obtain ⟨w,hw,hc,hcuts⟩ := canonicalTower?_isSome rule coarseDir carry_det carry_minThree base
  have eq : w = tower := levelTower_eq_of_sameCuts (hcuts.trans computed : w.cuts = tower.cuts)
  subst w
  exact ⟨hw,validDecomp_of_localCanonical _ hc,hc,computed,by decide +kernel⟩

abbrev decomposition? (m o : Nat) := decompAtDepth? centerPolicy rule coarseDir m o base
abbrev stageBook? (m o : Nat) := Decomposition.ofTowerStage? tower m (certifyStage centerPolicy rule m o)

/-- 将深度 m 的层内切点 k 映为底层已封摆的边界序号。与取账器采用同一层选择（含顶层）。
要定位原报价，另读相邻底摆的来源时标；本带每摆恰跨一拍，故底摆界 71 对应报价时标 71。 -/
def rawCut? (m k : Nat) : Option Nat := tower.stages?.bind fun (ls,top) =>
  (if m == ls.length then some (top,[0]) else ls[m]?).bind (fun x => x.1.raw[k]?)

def rawCuts (m : Nat) : List Nat :=
  match m with
  | 0 => List.range 142
  | 1 => lowerCuts
  | 2 => [0,71,141]
  | _ => []

/-- 每层全部切点的原坐标；深度 2 是顶层，再往上任何起点均取不到账。 -/
theorem stage_coordinates :
    (∀ m k, rawCut? m k = (rawCuts m)[k]?) ∧ (∀ m o, decomposition? (m+3) o = none) := by
  have layerFacts : tower.stages?.all (fun (ls,top) =>
      decide (ls.length = 2 ∧ top.raw = [0,71,141] ∧ top.items.length = 2 ∧
      ls.map (fun x => (x.1.raw,x.1.items.length,x.2)) =
          [(List.range 142,141,lowerCuts),(lowerCuts,16,[0,8,16])])) = true ∧ tower.stages?.isSome := by decide +kernel
  constructor
  · intro m k
    unfold rawCut?
    cases hs : tower.stages? with
    | none => simpa [hs] using layerFacts.2
    | some v =>
      obtain ⟨ls,top⟩ := v
      have f := layerFacts.1
      simp only [hs,Option.all_some,decide_eq_true_eq] at f
      obtain ⟨hlen,hraw,_,hmap⟩ := f
      cases ls with
      | nil => simp at hlen
      | cons a xs =>
        cases xs with
        | nil => simp at hlen
        | cons b xs =>
          have hn : xs = [] := by simpa using hlen
          subst xs
          simp only [List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq,and_true] at hmap
          rcases m with _ | _ | _ | m
          · simp [rawCuts, hmap.1.1]
          · simp [rawCuts, hmap.2.1]
          · simp [rawCuts,hraw]
          · simp [rawCuts]
  · intro m o
    have actual : canonicalTower? rule coarseDir base = some tower := canonical_tower.1
    have readBook (m o : Nat) : decomposition? m o = stageBook? m o := by simp [decompAtDepth?,actual]
    rw [readBook]
    unfold stageBook? Decomposition.ofTowerStage?
    split
    · rfl
    · rename_i ls top hs
      have f := layerFacts.1
      simp only [hs,Option.all_some,decide_eq_true_eq] at f
      have hlen : ls.length = 2 := f.1
      have hn : ¬ m+3 = ls.length := by omega
      have hidx : ls[m+3]? = none := List.getElem?_eq_none (by omega)
      split
      · rfl
      · rename_i s marks h
        simp [hn,hidx] at h

/-- 对任意同政策塔，实际认证的起点就是 d.origin；若各层段数有上界，成功的起点也有该界。 -/
theorem certifiedBookBounds {b : AltSeq ℚ} (w : LevelTower rule coarseDir b) {bound m o : Nat}
    (allLen : w.stages?.all (fun (ls,top) =>
      decide (top.items.length < bound) && ls.all (fun x => decide (x.1.items.length < bound))) = true)
    {d : Decomposition ℚ}
    (hd : Decomposition.ofTowerStage? w m (certifyStage centerPolicy rule m o) = some d) :
    (o ≤ d.steps.length ∧ d.origin = o) ∧ d.steps.length < bound := by
  constructor
  · unfold Decomposition.ofTowerStage? at hd
    split at hd
    · contradiction
    · split at hd
      · contradiction
      · rename_i stage marks hs
        split at hd
        · contradiction
        · rename_i ledger h
          unfold certifyStage at h
          split at h
          · rename_i ho
            split at h
            · split at h
              · cases h; cases hd; exact ⟨ho,rfl⟩
              · contradiction
            · contradiction
          · contradiction
  · unfold Decomposition.ofTowerStage? at hd
    split at hd
    · contradiction
    · rename_i ls top hs
      rw [hs] at allLen
      obtain ⟨ht,hl⟩ := Bool.and_eq_true_iff.mp allLen
      split at hd
      · contradiction
      · rename_i stage marks hsel
        split at hd
        · contradiction
        · cases hd
          split at hsel
          · cases hsel; exact of_decide_eq_true ht
          · exact of_decide_eq_true (List.all_eq_true.mp hl _ (List.mem_of_getElem? hsel))

/-- 成功观察不重编号：o 就是返回账的 origin，且不超过本层段数。 -/
theorem book_bounds {m o : Nat} {d : Decomposition ℚ} (hd : stageBook? m o = some d) :
    (o ≤ d.steps.length ∧ d.origin = o) ∧ d.steps.length < 142 :=
  certifiedBookBounds tower (by decide +kernel) hd

end ChanLab.Signal.NT17Reversal
