import ReversalTower
namespace Reversal
open Chan.Defs Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal
open ChanLab.Tower ChanLab.Signal
set_option maxRecDepth 200000
set_option maxHeartbeats 0

-- 逐字对应 ofTowerStage? 选择 (stage,marks) 的条件，取成功返回层的原坐标。
def coord (m k : Nat) : Option Nat := t.stages?.bind fun (ls,top) =>
  (if m == ls.length then some (top,[0]) else ls[m]?).bind (fun x => x.1.raw[k]?)

def expected (m : Nat) : List Nat :=
  match m with
  | 0 => List.range 142
  | 1 => row
  | 2 => [0,71,141]
  | _ => []
theorem layerFacts : t.stages?.all (fun (ls,top) =>
    decide (ls.length = 2 ∧ top.raw = [0,71,141] ∧ top.items.length = 2 ∧
    ls.map (fun x => (x.1.raw,x.1.items.length,x.2)) =
        [(List.range 142,141,row),(row,16,[0,8,16])])) = true ∧ t.stages?.isSome := by decide +kernel

theorem coordRead (m k : Nat) : coord m k = (expected m)[k]? := by
  unfold coord
  cases hs : t.stages? with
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
        · simp [expected, hmap.1.1]
        · simp [expected, hmap.2.1]
        · simp [expected,hraw]
        · simp [expected]

theorem locations {m k : Nat} (h : coord m k = some 71) :
    (m = 0 ∧ k = 71) ∨ (m = 1 ∧ k = 8) ∨ (m = 2 ∧ k = 1) := by
  rw [coordRead] at h
  obtain ⟨hb,hv⟩ := List.getElem?_eq_some_iff.mp h
  rcases m with _ | _ | _ | m
  · exact Or.inl ⟨rfl,by simpa [expected] using hv⟩
  · have chk : ∀ i : Fin row.length, row[i.val]? = some 71 → i.val = 8 := by decide +kernel
    exact Or.inr (Or.inl ⟨rfl,chk ⟨k,hb⟩ h⟩)
  · have chk : ∀ i : Fin 3, [0,71,141][i.val]? = some 71 → i.val = 1 := by decide +kernel
    exact Or.inr (Or.inr ⟨rfl,chk ⟨k,hb⟩ h⟩)
  · simp [expected] at hb

theorem certifiedBound {m o : Nat} {d : Decomposition ℚ} (hd : book m o = some d) :
    o ≤ d.steps.length ∧ d.origin = o := by
  unfold book Decomposition.ofTowerStage? at hd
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

theorem higher (m o : Nat) : dec (m+3) o = none := by
  rw [readBook]
  unfold book Decomposition.ofTowerStage?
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

theorem certifiedLength {m o : Nat} {d : Decomposition ℚ} (hd : book m o = some d) :
    d.steps.length < 142 := by
  have allLen : t.stages?.all (fun (ls,top) =>
      decide (top.items.length < 142) && ls.all (fun x => decide (x.1.items.length < 142))) = true := by decide +kernel
  unfold book Decomposition.ofTowerStage? at hd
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
end Reversal
