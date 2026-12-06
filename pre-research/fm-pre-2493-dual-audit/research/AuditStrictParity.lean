import Chan.Defs.Level.Rule

import Chan.Audit.Separation.CenterChoice
namespace AuditStrictParity

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Center
open Chan.Audit.Separation.CenterChoice (Alternating Joined fixedFirstPairThirdControl B3 extract_get)

variable {P : Type _} [LinearOrder P]

structure CutRow (xs : List (Seg P)) (m : Nat) where
  cut : Nat → Nat
  anchored : cut 0 = 0
  strict : ∀ i < m, cut i < cut (i+1)
  bounded : ∀ i ≤ m, cut i ≤ xs.length
  upper : Fin m → Seg P
  coarsened : ∀ i : Fin m, BlockRule.coarsen xs (cut i) (cut (i+1)) .dualTrack = some (upper i)

variable {xs : List (Seg P)} {m : Nat}

def CutRow.items (r : CutRow xs m) : List (Seg P) := List.ofFn r.upper

def CutRow.first (r : CutRow xs m) (i : Fin m) : Seg P :=
  xs[r.cut i]'(lt_of_lt_of_le (r.strict i i.isLt) (r.bounded (i+1) (by omega)))

def CutRow.last (r : CutRow xs m) (i : Fin m) : Seg P :=
  xs[r.cut (i+1)-1]'(by
    have := r.strict i i.isLt
    have := r.bounded (i+1) (by omega)
    omega)

def OddNonfinal (r : CutRow xs m) : Prop :=
  ∀ i, i + 1 < m → (r.cut (i+1) - r.cut i) % 2 = 1

def HullAtEnds (r : CutRow xs m) : Prop :=
  ∀ i : Fin m, (r.upper i).zigStart = (r.first i).zigStart ∧
    (r.upper i).zigEnd = (r.last i).zigEnd

def AllOdd (r : CutRow xs m) : Prop :=
  ∀ i < m, (r.cut (i+1) - r.cut i) % 2 = 1

private theorem opposite {a b : Dir} (h : a ≠ b) : b = a.flip := by
  cases a <;> cases b <;> simp_all [Dir.flip]

private theorem flip_flip (d : Dir) : d.flip.flip = d := by cases d <;> rfl

private theorem not_flip (d : Dir) : d ≠ d.flip := by cases d <;> decide

private theorem dir_period (ha : Alternating xs) (i n : Nat) (h : i+n < xs.length) :
    xs[i+n].dir = if n % 2 = 0 then xs[i]'(by omega) |>.dir else xs[i]'(by omega) |>.dir.flip := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : i+n < xs.length := by omega
    have he : xs[i+n+1].dir = xs[i+n].dir.flip := opposite
      (ha (List.getElem?_eq_getElem hn) (List.getElem?_eq_getElem (by omega)))
    have hn' := ih hn
    have he' : xs[i+(n+1)].dir = xs[i+n].dir.flip := he
    rw [he', hn']
    by_cases hp : n % 2 = 0
    · have hs : (n+1)%2 ≠ 0 := by omega
      simp [hp, hs]
    · have hs : (n+1)%2 = 0 := by omega
      simp [hp, hs, flip_flip]

private theorem firstExtract {i j : Nat} (hij : i < j) (hj : j ≤ xs.length) :
    ∃ tail, xs.extract i j = xs[i]'(by omega) :: tail := by
  have h0 := extract_get (xs := xs) (i := i) (j := j) (k := i) (Nat.le_refl i) hij
  rw [Nat.sub_self, List.getElem?_eq_getElem (by omega : i < xs.length)] at h0
  cases hx : xs.extract i j with
  | nil => simp [hx] at h0
  | cons a t =>
    have he : a = xs[i]'(by omega) := by simpa [hx] using h0
    exact ⟨t, by rw [he]⟩

theorem coarsenExists {i j : Nat} (hij : i < j) (hj : j ≤ xs.length) :
    ∃ s, BlockRule.coarsen xs i j .dualTrack = some s := by
  obtain ⟨tail, ht⟩ := firstExtract (xs := xs) hij hj
  simp [BlockRule.coarsen, hij, hj, ht]

private theorem containsFirst (a : Bar P) (bs : List (Bar P)) :
    (hullInterval a bs).lo ≤ a.lo ∧ a.hi ≤ (hullInterval a bs).hi := by
  induction bs generalizing a with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons b bs ih =>
    let c : Bar P := ⟨min a.lo b.lo,max a.hi b.hi, le_trans (min_le_left _ _) (le_trans a.ordered (le_max_left _ _))⟩
    have h := ih c
    exact ⟨le_trans h.1 (min_le_left _ _),le_trans (le_max_left _ _) h.2⟩

def StrictFirst (r : CutRow xs m) : Prop := ∀ i, (r.first i).range.lo < (r.first i).range.hi

theorem CutRow.dir_first (r : CutRow xs m) (he : HullAtEnds r) (hn : StrictFirst r) (i : Fin m) :
    (r.upper i).dir = (r.first i).dir := by
  have hi := r.strict i i.isLt
  have hj := r.bounded (i+1) (by omega)
  obtain ⟨tail,ht⟩ := firstExtract (xs := xs) hi hj
  have hc := r.coarsened i
  rw [BlockRule.coarsen, ite_eq_left ⟨hi,hj⟩,ht] at hc
  have hbar := congrArg Seg.range (Option.some.inj hc)
  change hullInterval (r.first i).range (tail.map Seg.range) = (r.upper i).range at hbar
  have hb := containsFirst (r.first i).range (tail.map Seg.range)
  rw [hbar] at hb
  have hs := (he i).1
  have hlt := hn i
  cases hu : (r.upper i).dir <;> cases hf : (r.first i).dir <;> try rfl
  all_goals simp only [Seg.zigStart,hu,hf] at hs
  · exact False.elim ((not_le.mpr hlt) (hs ▸ hb.1))
  · exact False.elim ((not_le.mpr hlt) (hs ▸ hb.2))

private theorem upperGet (r : CutRow xs m) (i : Nat) (hi : i < m) :
    r.items[i]? = some (r.upper ⟨i,hi⟩) := by
  rw [List.getElem?_eq_getElem (by simpa [CutRow.items] using hi)]
  simp [CutRow.items]

private theorem paired (r : CutRow xs m) {R : Seg P → Seg P → Prop} :
    (∀ ⦃i a b⦄, r.items[i]? = some a → r.items[i+1]? = some b → R a b) ↔
    ∀ (i : Nat) (h : i+1 < m), R (r.upper ⟨i,by omega⟩) (r.upper ⟨i+1,h⟩) := by
  constructor
  · intro h i hi
    exact h (upperGet r i (by omega)) (upperGet r (i+1) hi)
  · intro h i a b ha hb
    obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hb
    have him : i+1 < m := by simpa [CutRow.items] using hi
    rw [upperGet r i (by omega)] at ha
    rw [upperGet r (i+1) him] at hb
    cases ha
    cases hb
    exact h i him

theorem O1 (r : CutRow xs m) (ha : Alternating xs) (he : HullAtEnds r) (hn : StrictFirst r) :
    Alternating r.items ↔ OddNonfinal r := by
  rw [Alternating, paired]
  constructor <;> intro h i hi
  all_goals
    have hlt := r.strict i (by omega)
    have ht : r.cut (i+1) < xs.length :=
      lt_of_lt_of_le (r.strict (i+1) hi) (r.bounded (i+2) (by omega))
    have hindex : r.cut i + (r.cut (i+1) - r.cut i) = r.cut (i+1) := by omega
    have hh := dir_period ha (r.cut i) (r.cut (i+1)-r.cut i) (by omega)
    have hd : (r.first ⟨i+1,hi⟩).dir =
        if (r.cut (i+1)-r.cut i)%2 = 0 then (r.first ⟨i,by omega⟩).dir
        else (r.first ⟨i,by omega⟩).dir.flip := by
      simpa [CutRow.first, hindex] using hh
  · have hpair := h i hi
    rw [r.dir_first he hn, r.dir_first he hn] at hpair
    have hne : (r.cut (i+1)-r.cut i)%2 ≠ 0 := by
      intro hz
      simp [hz] at hd
      exact hpair hd.symm
    omega
  · have hod := h i hi
    have hne : (r.cut (i+1)-r.cut i)%2 ≠ 0 := by omega
    rw [r.dir_first he hn, r.dir_first he hn, hd, ite_eq_right hne]
    exact not_flip _

theorem O2 (ha : Alternating xs) {i j : Nat} (hij : i < j) (hj : j ≤ xs.length)
    (hodd : (j-i)%2 = 1) :
    (xs[i]'(by omega)).dir = (xs[j-1]'(by omega)).dir := by
  have he : i + (j-i-1) = j-1 := by omega
  have hm : (j-i-1)%2 = 0 := by omega
  have hh := dir_period ha i (j-i-1) (by omega)
  simpa [he, hm] using hh.symm

theorem O3 (r : CutRow xs m) (hj : Joined xs) (i : Nat) (hi : i+1 < m) :
    (r.last ⟨i,by omega⟩).zigEnd = (r.first ⟨i+1,hi⟩).zigStart := by
  have hp := r.strict i (by omega)
  have hnext := r.strict (i+1) hi
  have hbound := r.bounded (i+1+1) (by omega)
  have he : r.cut (i+1)-1+1 = r.cut (i+1) := by omega
  apply hj (n := r.cut (i+1)-1)
  · exact List.getElem?_eq_getElem (by omega)
  · rw [he]
    exact List.getElem?_eq_getElem (by omega)

theorem O4Sufficient (r : CutRow xs m) (hj : Joined xs) (he : HullAtEnds r) :
    Joined r.items := by
  rw [Joined, paired]
  intro i hi
  rw [(he ⟨i,by omega⟩).2, (he ⟨i+1,hi⟩).1]
  exact O3 r hj i hi

theorem O5 (r : CutRow xs m) (ha : Alternating xs) (hj : Joined xs)
    (ho : OddNonfinal r) (he : HullAtEnds r) (hn : StrictFirst r) : Alternating r.items ∧ Joined r.items :=
  ⟨(O1 r ha he hn).mpr ho, O4Sufficient r hj he⟩

theorem O5B3 (r : CutRow xs m) (ha : Alternating xs) (hj : Joined xs)
    (ho : OddNonfinal r) (he : HullAtEnds r) (hn : StrictFirst r) (z : Center P) (d : Dir) (k : Nat) :
    fixedFirstPairThirdControl z d r.items k = z.thirdAt d r.items k :=
  B3 z d r.items k (O5 r ha hj ho he hn).1 (O5 r ha hj ho he hn).2


#print axioms CutRow.dir_first
#print axioms O1
#print axioms O5
#print axioms O5B3
end AuditStrictParity
