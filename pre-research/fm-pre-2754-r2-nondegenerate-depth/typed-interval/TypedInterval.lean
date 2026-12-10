import IntervalWindows
import IntervalDP

namespace R2.Interval
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.TrendTypeBasics
variable {P : Type _} [LinearOrder P]
def many : TrendKind → Bool | .consolidation => false | _ => true
def rel (k : TrendKind) (x y : Center P) : Prop :=
  match k with
  | .consolidation => True
  | .uptrend => gapUp x.zZone.hull y.zZone.hull
  | .downtrend => gapDown x.zZone.hull y.zZone.hull
instance (k : TrendKind) (x y : Center P) : Decidable (rel k x y) := by
  cases k <;> unfold rel <;> infer_instance

def edge (xs : List (Seg P)) (k : TrendKind) (z w : Center P) : Bool :=
  decide (z.stop ≤ w.start) && quiet xs z.stop w.start && decide (rel k z w)

theorem edge_iff (xs : List (Seg P)) (k : TrendKind) (z w : Center P) :
    edge xs k z w = true ↔ z.stop ≤ w.start ∧ quiet xs z.stop w.start = true ∧ rel k z w := by
  simp [edge,and_assoc]

abbrev Route (xs : List (Seg P)) (a b : Nat) (k : TrendKind) :=
  DP.Path (vertices xs a b) (edge xs k) (fun z => quiet xs z.stop b)

theorem route_iff {xs : List (Seg P)} {a b : Nat} (hb : b ≤ xs.length) (k : TrendKind)
    (z : Center P) (cs : List (Center P)) :
    Route xs a b k z cs ↔ Inside xs a b z ∧ Layout xs b z.stop cs ∧ (z::cs).IsChain (rel k) := by
  induction cs generalizing z with
  | nil =>
    constructor
    · intro path; cases path with
      | last hz endok => exact ⟨(mem_vertices hb z).mp hz,endok,by simp⟩
    · rintro ⟨iz,q,_⟩; exact .last ((mem_vertices hb z).mpr iz) q
  | cons w ws ih =>
    constructor
    · intro route; cases route with
      | next hz he path =>
        obtain ⟨ord,q,g⟩ := (edge_iff _ _ _ _).mp he
        obtain ⟨iw,rest,chain⟩ := (ih w).mp path
        exact ⟨(mem_vertices hb z).mp hz,⟨⟨ord,iw.2⟩,q,rest⟩,List.isChain_cons_cons.mpr ⟨g,chain⟩⟩
    · rintro ⟨iz,⟨iw,q,rest⟩,chain⟩
      obtain ⟨g,chain⟩ := List.isChain_cons_cons.mp chain
      have order := iw.1
      have left := iz.1
      have thick := three z
      have start : a ≤ w.start := by omega
      exact .next ((mem_vertices hb z).mpr iz) ((edge_iff _ _ _ _).mpr ⟨order,q,g⟩)
        ((ih w).mpr ⟨⟨start,iw.2⟩,rest,chain⟩)

abbrev Good (xs : List (Seg P)) (a b : Nat) (k : TrendKind) (z : Center P) (cs : List (Center P)) :=
  DP.Good (many k) (vertices xs a b) (edge xs k) (fun w => quiet xs a w.start)
    (fun w => quiet xs w.stop b) z cs

theorem good_iff {xs : List (Seg P)} {a b : Nat} (hb : b ≤ xs.length) (k : TrendKind)
    (z : Center P) (cs : List (Center P)) :
    Good xs a b k z cs ↔
    Layout xs b a (z::cs) ∧ (z::cs).IsChain (rel k) ∧ (!cs.isEmpty) = many k := by
  change (_ ∧ Route xs a b k z cs ∧ _) ↔ _
  rw [route_iff hb]
  change _ ↔ (Inside xs a b z ∧ _ ∧ _) ∧ _ ∧ _
  tauto

theorem classified_iff {xs : List (Seg P)} (f : Finished xs) (k : TrendKind)
    {z : Center P} {cs : List (Center P)} (e : f.centers = z::cs) :
    classifyTrend f = some k ↔ (z::cs).IsChain (rel k) ∧ (!cs.isEmpty) = many k := by
  cases k with
  | consolidation =>
    rw [classifyTrend_eq_consolidation_iff]; unfold IsConsolidation
    cases cs <;> simp [e,many,rel]
  | uptrend =>
    rw [classifyTrend_eq_uptrend_iff]; unfold IsUptrend
    cases cs <;> simp [e,many,rel]; intros; rfl
  | downtrend =>
    rw [classifyTrend_eq_downtrend_iff]; unfold IsDowntrend
    cases cs <;> simp [e,many,rel]; intros; rfl

theorem finishedLayout {xs : List (Seg P)} (f : Finished xs) :
    Layout xs f.stop f.first f.centers := by
  apply (layout_iff _ _ _ _).2
  refine ⟨f.inside,f.ordered,?_⟩
  intro i lo hi seed
  have acc := f.accounted i (List.mem_range.mpr (by omega)) lo hi seed
  simpa [Touch] using acc

def answer (xs : List (Seg P)) (a b : Nat) (k : TrendKind) :=
  DP.answer (many k) (vertices xs a b) (edge xs k) (fun z => quiet xs a z.start)
    (fun z => quiet xs z.stop b) ((b-a)/3)

theorem answer_sound {xs : List (Seg P)} {a b : Nat} {k : TrendKind} {w : DP.Entry (Center P)}
    (hr : answer xs a b k = some w) : Good xs a b k w.1 w.2 := DP.answer_sound hr

theorem answer_complete {xs : List (Seg P)} {a b : Nat} {k : TrendKind}
    (f : Finished xs) (l : f.first = a) (r : f.stop = b) (h : classifyTrend f = some k) :
    (answer xs a b k).isSome = true := by
  have hb := r ▸ f.bounded.2
  have ha : a ≤ b := le_of_lt (l ▸ r ▸ f.bounded.1)
  have raw := finishedLayout f
  rw [l,r] at raw
  cases e : f.centers with
  | nil => simp [classifyTrend,e] at h
  | cons z cs =>
    rw [e] at raw
    have good := (good_iff hb k z cs).2 ⟨raw,(classified_iff f k e).1 h⟩
    have len := layoutLen ha raw
    simp only [List.length_cons] at len
    exact DP.answer_complete good (by omega)

def certified {xs : List (Seg P)} {a b : Nat} {k : TrendKind} (hab : a < b ∧ b ≤ xs.length)
    (w : DP.Entry (Center P)) (g : Good xs a b k w.1 w.2) : Finished xs where
  first := a
  stop := b
  bounded := hab
  centers := DP.listOf w
  inside := ((layout_iff _ _ _ _).mp ((good_iff hab.2 k w.1 w.2).mp g).1).1
  ordered := ((layout_iff _ _ _ _).mp ((good_iff hab.2 k w.1 w.2).mp g).1).2.1
  accounted := by
    intro i _ lo hi seed
    have acc := ((layout_iff _ _ _ _).mp ((good_iff hab.2 k w.1 w.2).mp g).1).2.2 i lo hi seed
    simpa [Touch] using acc

/-- 逐账对照：一条图路径（含首尾、种子照账及类型条件）恰是一份可复核的同账证书。 -/
theorem fixedBook_iff {xs : List (Seg P)} {a b : Nat} (hab : a < b ∧ b ≤ xs.length)
    (k : TrendKind) (z : Center P) (cs : List (Center P)) :
    Good xs a b k z cs ↔ ∃ f : Finished xs,
      f.first = a ∧ f.stop = b ∧ f.centers = z::cs ∧ classifyTrend f = some k := by
  constructor
  · intro g
    let f := certified hab (z,cs) g
    exact ⟨f,rfl,rfl,rfl,(classified_iff f k (z:=z) (cs:=cs) rfl).2 ((good_iff hab.2 k z cs).mp g).2⟩
  · rintro ⟨f,ha,hb,e,kind⟩
    have layout := finishedLayout f
    rw [ha,hb,e] at layout
    exact (good_iff hab.2 k z cs).2 ⟨layout,(classified_iff f k e).1 kind⟩

def search (xs : List (Seg P)) (a b : Nat) (k : TrendKind) : Option (Finished xs) :=
  if hab : a < b ∧ b ≤ xs.length then
    match h : answer xs a b k with
    | none => none
    | some w => some (certified hab w (answer_sound h))
  else none

theorem search_sound {xs : List (Seg P)} {a b : Nat} {k : TrendKind} {f : Finished xs}
    (hr : search xs a b k = some f) : f.first = a ∧ f.stop = b ∧ classifyTrend f = some k := by
  unfold search at hr
  split at hr
  · rename_i hab
    split at hr
    · contradiction
    · rename_i w he
      obtain rfl := Option.some.inj hr
      exact ⟨rfl,rfl,(classified_iff _ k (z:=w.1) (cs:=w.2) rfl).2
        ((good_iff hab.2 k w.1 w.2).1 (answer_sound he)).2⟩
  · contradiction

/-- 任意给定端点与指定形态，求出一本真实的完成账，当且仅当有这样的账（无界端点也不例外）。 -/
theorem search_iff (xs : List (Seg P)) (a b : Nat) (k : TrendKind) :
    (search xs a b k).isSome = true ↔
    ∃ f : Finished xs, f.first = a ∧ f.stop = b ∧ classifyTrend f = some k := by
  constructor
  · intro h
    obtain ⟨f,hf⟩ := Option.isSome_iff_exists.mp h
    exact ⟨f,search_sound hf⟩
  · rintro ⟨f,hl,hr,hk⟩
    have hab : a < b ∧ b ≤ xs.length := by simpa [← hl,← hr] using f.bounded
    have someW := answer_complete f hl hr hk
    unfold search
    rw [dite_eq_left hab]
    split
    · rename_i hn; simp [hn] at someW
    · rfl

theorem search_none_iff (xs : List (Seg P)) (a b : Nat) (k : TrendKind) :
    search xs a b k = none ↔ ¬∃ f : Finished xs, f.first = a ∧ f.stop = b ∧ classifyTrend f = some k := by
  rw [← search_iff]
  cases search xs a b k <;> simp

end R2.Interval
