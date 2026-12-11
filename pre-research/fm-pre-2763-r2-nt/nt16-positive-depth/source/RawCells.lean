import Chan.Defs.Base.Instance
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order
namespace RawCover
universe u
variable {P : Type u} [LinearOrder P]
abbrev Cell (P : Type u) [LinearOrder P] := Bar P × Span
def cell (t : Tick P) : Cell P := (⟨t.price,t.price,le_rfl⟩,⟨t.time,t.time,le_rfl⟩)
def shape (s : Seg P) : Cell P := (s.range,s.source)
def merge (a b : Cell P) : Cell P := (hullInterval a.1 [b.1],a.2.join b.2)
def Inside (s : Span) (tm : Nat) := s.first ≤ tm ∧ tm ≤ s.last
def Seen (ts : List (Tick P)) (s : Span) (p : P) :=
  ∃ q ∈ ts, Inside s q.time ∧ q.price = p
structure Exact (ts : List (Tick P)) (a : Cell P) : Prop where
  contains : ∀ q ∈ ts, Inside a.2 q.time → a.1.lo ≤ q.price ∧ q.price ≤ a.1.hi
  lo : Seen ts a.2 a.1.lo
  hi : Seen ts a.2 a.1.hi

def SameTimeSamePrice (ts : List (Tick P)) :=
  ∀ x ∈ ts, ∀ y ∈ ts, x.time = y.time → x.price = y.price

theorem pointExact {ts : List (Tick P)} {x : Tick P} (hx : x ∈ ts)
    (unique : SameTimeSamePrice ts) : Exact ts (cell x) := by
  constructor
  · intro q hq h
    obtain ⟨h1,h2⟩ := h
    have he : q.time = x.time := le_antisymm h2 h1
    simpa only [cell,unique q hq x hx he] using (And.intro (le_refl x.price) (le_refl x.price))
  · exact ⟨x,hx,⟨le_rfl,le_rfl⟩,rfl⟩
  · exact ⟨x,hx,⟨le_rfl,le_rfl⟩,rfl⟩

def NoMiddle (ts : List (Tick P)) (l r : Nat) :=
  ∀ q ∈ ts, l < q.time → q.time < r → False

theorem exactMerge {ts : List (Tick P)} {a b : Cell P}
    (ea : Exact ts a) (eb : Exact ts b)
    (order : a.2.first ≤ b.2.first) (order' : a.2.last ≤ b.2.last)
    (gap : NoMiddle ts a.2.last b.2.first) : Exact ts (merge a b) := by
  have f : (merge a b).2.first = a.2.first := min_eq_left order
  have l : (merge a b).2.last = b.2.last := max_eq_right order'
  have left {p} (h : Seen ts a.2 p) : Seen ts (merge a b).2 p := by
    obtain ⟨q,hq,⟨h1,h2⟩,e⟩ := h
    exact ⟨q,hq,⟨f ▸ h1, l ▸ h2.trans order'⟩,e⟩
  have right {p} (h : Seen ts b.2 p) : Seen ts (merge a b).2 p := by
    obtain ⟨q,hq,⟨h1,h2⟩,e⟩ := h
    exact ⟨q,hq,⟨f ▸ order.trans h1, l ▸ h2⟩,e⟩
  constructor
  · intro q hq h
    obtain ⟨hf,hl⟩ := h
    rw [f] at hf
    rw [l] at hl
    by_cases inA : q.time ≤ a.2.last
    · have ab := ea.contains q hq ⟨hf,inA⟩
      exact ⟨(min_le_left _ _).trans ab.1, ab.2.trans (le_max_left _ _)⟩
    · have inB : b.2.first ≤ q.time := le_of_not_gt (fun h' => gap q hq (lt_of_not_ge inA) h')
      have ab := eb.contains q hq ⟨inB,hl⟩
      exact ⟨(min_le_right _ _).trans ab.1, ab.2.trans (le_max_right _ _)⟩
  · change Seen ts _ (min a.1.lo b.1.lo)
    rcases le_total a.1.lo b.1.lo with h|h
    · rw [min_eq_left h]; exact left ea.lo
    · rw [min_eq_right h]; exact right eb.lo
  · change Seen ts _ (max a.1.hi b.1.hi)
    rcases le_total a.1.hi b.1.hi with h|h
    · rw [max_eq_right h]; exact right eb.hi
    · rw [max_eq_left h]; exact left ea.hi

def Adj (a b : Cell P) := a.2.last = b.2.first
theorem mergedFirst {a b : Cell P} (h : a.2.first ≤ b.2.first) :
    (merge a b).2.first = a.2.first := min_eq_left h
theorem mergedLast {a b : Cell P} (h : a.2.last ≤ b.2.last) :
    (merge a b).2.last = b.2.last := max_eq_right h
end RawCover
