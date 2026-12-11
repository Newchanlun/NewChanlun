module

public import ChanLab.Proved.Signal.Certifier
public import Chan.Proofs.InterfaceLaws
public import ChanLab.Proved.Tower.Prefix

/-! # 固定完成块的原始段列前缀：延拓保留同一列完整中枢。 -/

@[expose] public section

namespace ChanLab.Signal.NT16Forward

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.InterfaceLaws ChanLab.Signal ChanLab.Tower
variable {P : Type} [LinearOrder P]

theorem seedPrefix {xs ys : List (Seg P)} (hp : xs <+: ys) {s : Nat} (h : s+3 ≤ xs.length) :
    CanSeedCenter ys s = CanSeedCenter xs s := by
  unfold CanSeedCenter
  rw [getElem?_of_prefix hp (show s < xs.length by omega),
      getElem?_of_prefix hp (show s+1 < xs.length by omega),
      getElem?_of_prefix hp (show s+2 < xs.length by omega)]

private theorem findCongr {α : Type} (xs : List α) (f g : α → Bool) (h : ∀ s ∈ xs, f s = g s) :
    xs.find? f = xs.find? g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.find?_cons, h a List.mem_cons_self]; rw [ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]

theorem firstSeedPrefix {xs ys : List (Seg P)} (hp : xs <+: ys) (pos hi : Nat) (hb : hi ≤ xs.length) :
    firstSeedIn ys pos hi = firstSeedIn xs pos hi := by
  unfold firstSeedIn
  split
  · apply findCongr
    intro s hs
    simp only [List.mem_map,List.mem_range] at hs
    obtain ⟨j,hj,rfl⟩ := hs
    exact seedPrefix hp (by omega)
  · rfl

theorem centerStopPrefix {xs ys : List (Seg P)} (hp : xs <+: ys) (pol : CenterPolicy) {s hi : Nat}
    (h : s+3 ≤ hi) (hb : hi ≤ xs.length) : centerStop pol ys s hi = centerStop pol xs s hi := by
  cases pol with
  | minSeed => rfl
  | maxExt =>
    obtain ⟨zs,rfl⟩ := hp
    simp only [centerStop,extRun,List.drop_append_of_le_length (show s ≤ xs.length by omega)]
    have hl : (xs.drop s).length = xs.length - s := by simp
    cases hd : xs.drop s with
    | nil => rw [hd] at hl; simp at hl; omega
    | cons a u =>
      cases u with
      | nil => rw [hd] at hl; simp at hl; omega
      | cons b v =>
        cases v with
        | nil => rw [hd] at hl; simp at hl; omega
        | cons c tail =>
          rw [hd] at hl; simp only [List.length_cons] at hl
          simp only [List.cons_append]
          split
          · simp only [List.takeWhile_append]
            split
            · rename_i he
              simp only [List.length_append]
              omega
            · rfl
          · rfl

theorem greedyCentersPrefix {xs ys : List (Seg P)} (hp : xs <+: ys) (pol : CenterPolicy)
    (pos hi : Nat) (hb : hi ≤ xs.length) : greedyCenters pol ys pos hi = greedyCenters pol xs pos hi := by
  rw [greedyCenters,greedyCenters,firstSeedPrefix hp pos hi hb]
  cases hs : firstSeedIn xs pos hi with
  | none => rfl
  | some s =>
    have hsle := (firstSeedIn_some_info hs).2.1
    dsimp only
    rw [centerStopPrefix hp pol hsle hb]
    have hstop : centerStop pol xs s hi ≤ hi := by cases pol <;> simp [centerStop,hsle]
    rw [window?_prefix hp (hstop.trans hb)]
    cases hw : Center.window? xs s (centerStop pol xs s hi) with
    | none => rfl
    | some z =>
      by_cases hp' : pos < centerStop pol xs s hi
      · simp only [hp',↓reduceDIte]
        exact congrArg (z :: ·) (greedyCentersPrefix hp pol _ _ hb)
      · simp [hp']
termination_by hi - pos
decreasing_by
  obtain ⟨_,a,_,_,_⟩ := win_fields_exact hw
  have hspos := (firstSeedIn_some_info hs).1
  omega

end ChanLab.Signal.NT16Forward
