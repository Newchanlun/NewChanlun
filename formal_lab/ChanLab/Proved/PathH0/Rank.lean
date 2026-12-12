module

public import ChanLab.Proved.PathH0.Elder
public import ChanLab.Proved.PathH0.Word

/-! 先数删去上侧后仍含下侧点的块，再扣除从全局最低值出发的本质分量。 -/

@[expose] public section

namespace ChanLab.PathH0

variable {P : Type} [LinearOrder P]

/-- 下集和上集间允许有空隙、空侧、平价；两侧不能相交。 -/
structure Gap (P : Type) [LinearOrder P] where
  low : P → Bool
  high : P → Bool
  down : ∀ {x y}, x ≤ y → low y → low x
  up : ∀ {x y}, x ≤ y → high x → high y
  apart : ∀ {x}, low x → high x → False

namespace Gap

variable (g : Gap P)

def mark (x : P) : Option Bool :=
  if g.high x then some false else if g.low x then some true else none

def letters (xs : List P) := xs.filterMap g.mark
def word (xs : List P) := Word.squeeze none (g.letters xs)

def pass (bar : P × P) := g.low bar.1 && g.high bar.2

theorem low_mem (t : Tree P) : true ∈ g.letters t.path ↔ g.low t.lo := by
  rw [letters, List.mem_filterMap]
  constructor
  · rintro ⟨x, h, e⟩
    apply g.down (t.extrema.2.2 x h).1
    unfold mark at e
    split at e
    · contradiction
    · split at e
      · assumption
      · contradiction
  · intro h
    exact ⟨_, t.extrema.1, by simp [mark,h,Bool.eq_false_iff.mpr (g.apart h)]⟩

theorem no_high (t : Tree P) (h : ¬g.high t.hi) : false ∉ g.letters t.path := by
  rw [letters, List.mem_filterMap]
  rintro ⟨x,hx,e⟩
  have n : ¬g.high x := fun k => h (g.up (t.extrema.2.2 x hx).2 k)
  simp [mark, n] at e

theorem barrier (l r : Tree P) (h : g.high (max l.last r.first)) :
    Word.runs (g.letters (l.path ++ r.path)) =
    Word.runs (g.letters l.path) + Word.runs (g.letters r.path) := by
  rw [letters, List.filterMap_append]
  apply Word.separated
  rcases le_total l.last r.first with e|e
  · rw [max_eq_right e] at h
    obtain ⟨xs,f⟩ := List.head?_eq_some_iff.mp r.endpoints.1
    right; simp [f,mark,h]
  · rw [max_eq_left e] at h
    obtain ⟨xs,f⟩ := List.getLast?_eq_some_iff.mp l.endpoints.2
    left; simp [f,mark,h]

theorem monotone_pair (a b : P) :
    g.low (min a b) = (g.low a || g.low b) ∧
    g.low (max a b) = (g.low a && g.low b) := by
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [Bool.or_eq_true]
    constructor
    · intro h
      rcases le_total a b with e|e
      · left; rwa [min_eq_left e] at h
      · right; rwa [min_eq_right e] at h
    · rintro (h|h)
      · exact g.down (min_le_left _ _) h
      · exact g.down (min_le_right _ _) h
  · apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true]
    constructor
    · exact fun h => ⟨g.down (le_max_left _ _) h,g.down (le_max_right _ _) h⟩
    · rintro ⟨ha,hb⟩
      rcases le_total a b with e|e
      · rwa [max_eq_right e]
      · rwa [max_eq_left e]

theorem term (b d : P) : (if b < d then [(b,d)] else []).countP g.pass =
    (g.low b && g.high d).toNat := by
  split
  · simp [pass, Bool.toNat]
  · rename_i h
    have e : ¬(g.low b && g.high d) := by
      rw [Bool.and_eq_true]
      rintro ⟨u,v⟩
      exact g.apart (g.down (le_of_not_gt h) u) v
    simp [Bool.eq_false_iff.mpr e]

theorem quiet (t : Tree P) (h : ¬g.high t.hi) :
    Word.runs (g.letters t.path) = (g.low t.lo).toNat := by
  rw [Word.one _ (g.no_high t h)]
  simp [g.low_mem, Bool.toNat]

/-- 按上侧点切开后，数仍含下侧点的各段。除本质分量外，每段恰给出一条跨隙有限条。 -/
theorem rank (t : Tree P) (ht : t.Valid) :
    Word.runs (g.letters t.path) = t.bars.countP g.pass + (g.low t.lo).toNat := by
  induction t with
  | pt x =>
    by_cases h : g.high x
    · have n : ¬g.low x := fun u => g.apart u h
      simp [Tree.path,Tree.bars,Tree.lo,letters,mark,h,n,Word.runs,Word.squeeze]
    · rw [g.quiet (.pt x) h]
      simp [Tree.bars]
  | link l r hl hr =>
    obtain ⟨a,b,c⟩ := ht
    have u := hl a
    have v := hr b
    by_cases h : g.high (max l.hi r.hi)
    · rw [Tree.path, g.barrier l r (c ▸ h), u, v, Tree.bars, Tree.lo,
          List.countP_append, List.countP_append, term,
          (g.monotone_pair l.lo r.lo).1, (g.monotone_pair l.lo r.lo).2, h]
      cases g.low l.lo <;> cases g.low r.lo <;> simp <;> omega
    · rw [g.quiet (.link l r) h]
      rw [g.quiet l (fun e => h (g.up (le_max_left _ _) e))] at u
      rw [g.quiet r (fun e => h (g.up (le_max_right _ _) e))] at v
      rw [Tree.bars, List.countP_append, List.countP_append, term, Bool.eq_false_iff.mpr h]
      have ul : l.bars.countP g.pass = 0 := by omega
      have vr : r.bars.countP g.pass = 0 := by omega
      simp [ul, vr]

/-- 定向三连数与跨隙有限条数一致。首尾皆 H 且含 L 时，两向次数的较小者比它多一。 -/
theorem crossings (t : Tree P) (ht : t.Valid) :
    let w := g.word t.path
    Word.lhl w = t.bars.countP g.pass ∧
    min (Word.pairs true w) (Word.pairs false w) =
      t.bars.countP g.pass + Word.correction w := by
  intro w
  have ha : Word.alt w := (Word.reduced _ _).1
  have hc : w.count true = _ := g.rank t ht
  have e : Word.lhl w = t.bars.countP g.pass := by
    rw [(Word.read w ha).1,hc]
    by_cases h : g.low t.lo
    · simp [h]
    · have he : ¬true ∈ g.letters t.path := mt (g.low_mem t).mp h
      have hv : ∀ (xs : List Bool) (p : Option Bool), true ∉ xs → true ∉ Word.squeeze p xs := by
        intro xs
        induction xs with
        | nil => simp [Word.squeeze]
        | cons x xs ih =>
          intro p hx
          simp only [List.mem_cons,not_or] at hx
          rw [Word.squeeze]
          split
          · exact ih _ hx.2
          · simp [hx.1,ih _ hx.2]
      have hz : w.count true = 0 := List.count_eq_zero_of_not_mem (hv _ none he)
      omega
  rw [Word.undirected _ ha, e]
  simp

end Gap
end ChanLab.PathH0
