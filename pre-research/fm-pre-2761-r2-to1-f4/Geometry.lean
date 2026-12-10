import Basic

namespace FinF4
open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower
open ChanLab.Option.Ratio ChanLab.Tower ChanLab.Signal
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

inductive Book | sa | oa | sb | ob
def Book.raw : Book → List ℚ | .sa => Sa | .oa => Oa | .sb => Sb | .ob => Ob
abbrev Book.xs (b : Book) := segs b.raw
theorem len (b : Book) : b.xs.length = 4 := by cases b <;> decide +kernel

def srcDir (b : Book) := b.xs.map fun s => (s.source.first,s.source.last,s.dir)
theorem indexed (b : Book) : srcDir b =
    [(0,1,.up),(1,2,.down),(2,3,.up),(3,4,.down)] := by cases b <;> decide +kernel

theorem dirEq (a b : Book) (i : Nat) :
    a.xs[i]?.map Seg.dir = b.xs[i]?.map Seg.dir := by
  by_cases h : i < 4
  · have hfin : ∀ j : Fin 4, a.xs[j.val]?.map Seg.dir = b.xs[j.val]?.map Seg.dir := by
      cases a <;> cases b <;> decide +kernel
    exact hfin ⟨i,h⟩
  · simp [List.getElem?_eq_none (by rw [len]; omega : a.xs.length ≤ i),
      List.getElem?_eq_none (by rw [len]; omega : b.xs.length ≤ i)]

private theorem wins (b : Book) (k : Nat) (p : List Nat) (i : Nat) :
    winners RRule.{0} k b.xs p i = if i=0 then [3] else [] := by
  by_cases h : i < 4
  · change winners RRule.{0} 0 b.xs [] i = _
    have hfin : ∀ j : Fin 4, winners RRule.{0} 0 b.xs [] j.val =
        if j.val = 0 then [3] else [] := by cases b <;> decide +kernel
    exact hfin ⟨i,h⟩
  · have he : RRule.{0}.ends k b.xs p i = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      rintro ⟨j,sc⟩ hm
      have hh := mem_ends RRule.{0} k b.xs hm
      have hl := len b
      omega
    have h0 : i ≠ 0 := by omega
    simp [winners, he, h0]

theorem row (b : Book) (k : Nat) (p : List Nat) (i : Nat) :
    walkRow RRule.{0} k b.xs p i = if i=0 then [3] else [] := by
  by_cases hi : i = 0
  · subst i
    have h3 : walkRow RRule.{0} k b.xs (0 :: p) 3 = [] := by
      rw [walkRow, wins]; rfl
    rw [walkRow, wins]; simpa using h3
  · rw [walkRow, wins]; simp [hi]

theorem confirmed (b : Book) (k : Nat) : confirmedRow RRule.{0} k b.xs = [] := by
  unfold confirmedRow
  rw [confirmedWalk, wins]
  have hh : RRule.{0}.confirmed k b.xs [] 0 3 = false := by
    change RRule.{0}.confirmed 0 b.xs [] 0 3 = false
    cases b <;> decide +kernel
  simp [hh]

theorem window (b : Book) (s j : Nat) :
    (Center.window? b.xs s j).isSome = decide (s=0 ∧ j=3) := by
  by_cases hb : s < 5 ∧ j < 5
  · have hf : ∀ x y : Fin 5, (Center.window? b.xs x.val y.val).isSome =
        decide (x.val=0 ∧ y.val=3) := by cases b <;> decide +kernel
    exact hf ⟨s,hb.1⟩ ⟨j,hb.2⟩
  · have hn : ¬(s=0 ∧ j=3) := by omega
    cases hw : Center.window? b.xs s j with
    | none => simp [hn]
    | some z =>
      have hz := win_fields_exact hw
      have hl := len b
      omega

private theorem seed (b : Book) (s : Nat) : CanSeedCenter b.xs s = true ↔ s=0 := by
  by_cases h : s < 4
  · have hf : ∀ i : Fin 4, CanSeedCenter b.xs i.val = true ↔ i.val=0 := by
      cases b <;> decide +kernel
    exact hf ⟨s,h⟩
  · have hx : b.xs[s]? = none := List.getElem?_eq_none (by rw [len]; omega)
    have hs : s ≠ 0 := by omega
    simp [CanSeedCenter, hx, hs]

private theorem firstSeed (b : Book) (pos hi : Nat) :
    firstSeedIn b.xs pos hi = if pos=0 ∧ 3 ≤ hi then some 0 else none := by
  cases h : firstSeedIn b.xs pos hi with
  | some s =>
    have ⟨hp,hh,hc,_⟩ := firstSeedIn_some_info h
    have hs := (seed b s).mp hc
    simp [hs, show pos=0 by omega, show 3≤hi by omega]
  | none =>
    split
    · rename_i hyp
      have hn := firstSeedIn_none_iff b.xs pos hi h 0 (by omega) (by omega)
      rw [(seed b 0).mpr rfl] at hn; contradiction
    · rfl

theorem centers (b : Book) (pol : CenterPolicy) (pos hi : Nat) :
    (greedyCenters pol b.xs pos hi).map (fun z => (z.start,z.stop)) =
    if pos=0 ∧ 3 ≤ hi then [(0,3)] else [] := by
  by_cases hy : pos = 0 ∧ 3 ≤ hi
  · obtain ⟨rfl,hh⟩ := hy
    have hs : firstSeedIn b.xs 0 hi = some 0 := by simp [firstSeed, hh]
    have hr : extRun b.xs 0 = 3 := by cases b <;> decide +kernel
    have hstop : centerStop pol b.xs 0 hi = 3 := by cases pol <;> simp [centerStop,hr,hh]
    have hs3 : firstSeedIn b.xs 3 hi = none := by simp [firstSeed]
    have tail0 : greedyCenters pol b.xs 3 hi = [] := by rw [greedyCenters.eq_def, hs3]
    rw [greedyCenters.eq_def]
    split
    · rename_i hn
      rw [hs] at hn; contradiction
    · rename_i s he
      rw [hs] at he
      obtain rfl : 0 = s := Option.some.inj he
      simp only [hstop,tail0, Nat.zero_lt_succ, ↓reduceDIte]
      cases hw : Center.window? b.xs 0 3 with
      | none =>
        have hp := window b 0 3; rw [hw] at hp; contradiction
      | some z =>
        have hz := win_fields_exact hw
        simp [hz.1,hz.2.1,hh]
  · have hfs : firstSeedIn b.xs pos hi = none := by rw [firstSeed]; simp [hy]
    rw [greedyCenters.eq_def,hfs]; simp [hy]
end FinF4
