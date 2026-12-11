import RawCells
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order
namespace RawCover
universe u
variable {P : Type u} [LinearOrder P]
def Increasing (ts : List (Tick P)) := ts.IsChain (fun a b => a.time < b.time)
def Near (ts : List (Tick P)) (a b : Tick P) := a.time < b.time ∧ NoMiddle ts a.time b.time

omit [LinearOrder P] in
theorem strictAt {ts : List (Tick P)} (h : Increasing ts) :
    ∀ i j (hi : i < ts.length) (hj : j < ts.length), i < j → ts[i].time < ts[j].time := by
  let _ : Trans (fun (x y : Tick P) => x.time < y.time) (fun (x y : Tick P) => x.time < y.time)
    (fun (x y : Tick P) => x.time < y.time) := ⟨lt_trans⟩
  exact List.pairwise_iff_getElem.mp h.pairwise

omit [LinearOrder P] in
theorem uniquePrices {ts : List (Tick P)} (h : Increasing ts) : SameTimeSamePrice ts := by
  intro x hx y hy ht
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hy
  rcases lt_trichotomy i j with hh|hh|hh
  · exact False.elim ((strictAt h i j hi hj hh).ne ht)
  · subst j; rfl
  · exact False.elim ((strictAt h j i hj hi hh).ne ht.symm)

omit [LinearOrder P] in
theorem rawChain {ts : List (Tick P)} (h : Increasing ts) : ts.IsChain (Near ts) := by
  apply List.isChain_iff_getElem.mpr
  intro i hi
  refine ⟨strictAt h i (i+1) (by omega) hi (by omega), ?_⟩
  intro x hx low high
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
  by_cases hj' : j < i
  · exact (strictAt h j i hj (by omega) hj').asymm low
  by_cases he : j = i
  · subst j; exact low.false
  by_cases hj'' : i+1 < j
  · exact (strictAt h (i+1) j hi hj hj'').asymm high
  have he : j = i+1 := by omega
  subst j; exact high.false

def CellRow (ts : List (Tick P)) (l : List (Cell P)) :=
  (∀ x ∈ l, Exact ts x) ∧ l.IsChain Adj
def RevRow (ts : List (Tick P)) (l : List (Cell P)) :=
  (∀ x ∈ l, Exact ts x) ∧ l.IsChain (fun a b => Adj b a)

theorem revGood {ts : List (Tick P)} {l : List (Cell P)} (h : RevRow ts l) :
    CellRow ts l.reverse := ⟨fun x hx => h.1 x (List.mem_reverse.mp hx),List.isChain_reverse.mpr h.2⟩

theorem swapHead {ts : List (Tick P)} {a b : Cell P} {l : List (Cell P)}
    (h : RevRow ts (a::l)) (he : Exact ts b) (hf : b.2.first = a.2.first) :
    RevRow ts (b::l) := by
  constructor
  · intro x hx; rcases List.mem_cons.mp hx with rfl|ht
    · exact he
    · exact h.1 x (List.mem_cons_of_mem _ ht)
  · rcases List.isChain_cons.mp h.2 with ⟨hh,ht⟩
    exact List.isChain_cons.mpr ⟨fun x hx => (hh x hx).trans hf.symm,ht⟩

theorem pushHead {ts : List (Tick P)} {a b : Cell P} {l : List (Cell P)}
    (h : RevRow ts (a::l)) (he : Exact ts b) (hf : a.2.last = b.2.first) :
    RevRow ts (b::a::l) :=
  ⟨fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ he) (h.1 x), List.isChain_cons_cons.mpr ⟨hf,h.2⟩⟩

theorem walkRaw {ts : List (Tick P)} (ht : Increasing ts) (xs : List (Tick P))
    (prev : Tick P) (cur : Cell P) (first dir : Option Dir) (rev : List (Cell P))
    (members : ∀ q ∈ prev::xs, q ∈ ts) (chain : (prev::xs).IsChain (Near ts))
    (ends : cur.2.last = prev.time) (good : RevRow ts (cur::rev)) :
    RevRow ts (priceRuns.walk (cell prev) cur first dir rev (xs.map cell)).2 := by
  induction xs generalizing prev cur first dir rev with
  | nil => exact good
  | cons x xs ih =>
    obtain ⟨⟨lt,gap⟩,nxt⟩ := List.isChain_cons_cons.mp chain
    have mx : ∀ q ∈ x::xs, q ∈ ts := fun q hq => members q (List.mem_cons_of_mem _ hq)
    have xp := pointExact (mx x List.mem_cons_self) (uniquePrices ht)
    have pp := pointExact (members prev List.mem_cons_self) (uniquePrices ht)
    have ord : cur.2.last ≤ x.time := ends ▸ lt.le
    have go (f d : Option Dir) :
        RevRow ts (priceRuns.walk (cell x) (merge cur (cell x)) f d rev (xs.map cell)).2 := by
      apply ih x _ f d _ mx nxt (mergedLast ord)
      apply swapHead good _ (mergedFirst (cur.2.ordered.trans ord))
      apply exactMerge (good.1 cur List.mem_cons_self) xp (cur.2.ordered.trans ord) ord
      change NoMiddle ts cur.2.last x.time
      rw [ends]; exact gap
    have turn (d : Dir) :
        RevRow ts (priceRuns.walk (cell x) (merge (cell prev) (cell x)) first (some d)
          (cur::rev) (xs.map cell)).2 := by
      apply ih x _ first (some d) _ mx nxt (mergedLast lt.le)
      apply pushHead good (exactMerge pp xp lt.le lt.le gap)
      exact ends.trans (mergedFirst (a:=cell prev) (b:=cell x) lt.le).symm
    simp only [List.map_cons, priceRuns.walk]
    split
    · apply go
    · split
      · apply turn
      · apply go

theorem shapes_alt (l : List (Cell P)) (d : Dir) :
    ((alternateRanges d l).val.items.map shape) = l := by
  induction l generalizing d with
  | nil => rfl
  | cons a l ih => rcases a with ⟨r,s⟩; simp [alternateRanges,shape,ih]

theorem allTicks (ts : List (Tick P)) (ht : Increasing ts) :
    CellRow ts ((tickBase.build ⟨ts,ht⟩).seq.items.map shape) := by
  change CellRow ts ((priceRuns (ts.map cell)).items.map shape)
  cases ts with
  | nil => exact ⟨by simp [priceRuns], .nil⟩
  | cons p tail =>
    let ts := p::tail
    have g : RevRow ts [cell p] := ⟨by simpa using pointExact (ts:=ts) (x:=p) List.mem_cons_self (uniquePrices ht),List.isChain_singleton _⟩
    have walk := walkRaw ht tail p (cell p) none none [] (fun _ h => h) (rawChain ht) rfl g
    simp only [List.map_cons, priceRuns]
    cases hp : (priceRuns.walk (cell p) (cell p) none none [] (tail.map cell)).1 with
    | none => exact ⟨by simp, .nil⟩
    | some d =>
      simp only [shapes_alt]
      exact revGood walk
end RawCover
