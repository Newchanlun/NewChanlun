import ChanExplore.Units2493.WitnessEval
open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level Chan.Proofs.CanonicalTower
open ChanExplore.Units2493 ChanExplore.Units2493.Design1
namespace UnitsAudit
universe u
variable {P : Type u} [LinearOrder P]
def pureConn (es : List UnitEdge) := ∀ e ∈ es, e.kind = .conn
def Room (r : UnitRule.{u}) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A)) (p : List UnitEdge)
    (i j sc : Nat), pureConn p → r.rank k xs p i j .conn = some sc → i+3 ≤ xs.length

private theorem pureRoom {r : UnitRule.{u}} (h : Room r) {k} {xs : List (Seg P)}
    {p i es} (w : WalkUnit r k xs p i es) (hp : pureConn p) (he : pureConn es) (hn : es ≠ []) :
    i + es.length + 2 ≤ xs.length := by
  induction w with
  | stop => contradiction
  | @step p i j kd rest hw _ ih =>
    have hk := he _ (List.mem_cons_self ..)
    change kd = .conn at hk
    subst kd
    obtain ⟨sc,hm⟩ := winner_mem_unit r hw
    obtain ⟨hij,_,hr⟩ := mem_ends_unit r hm
    have ha := h k xs p i j sc hp hr
    cases rest with
    | nil => simp; omega
    | cons e tl =>
      have ht := ih (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; rfl; exact hp _ hx)
        (by intro x hx; exact he _ (List.mem_cons_of_mem _ hx)) (by simp)
      simp only [List.length_cons] at ht ⊢
      omega

theorem shrinks {r : UnitRule.{u}} (hmin : UnitMinBounds r) (room : Room r)
    {xs : List (Seg P)} {k e es} (w : WalkUnit r k xs [] 0 (e::es)) :
    (e::es).length < xs.length := by
  by_cases hc : (e::es).any (fun x => x.kind == .center) = true
  · have h := walkUnit_size_center r k xs hmin w (Nat.zero_le _)
    simp [hc] at h; simp; omega
  · have he : pureConn (e::es) := by
      intro x hx
      cases hh : x.kind with
      | conn => rfl
      | center => exact False.elim (hc (List.any_eq_true.mpr ⟨x,hx,by simp [hh]⟩))
    have hh := pureRoom room w (by simp [pureConn]) he (by simp)
    omega

private theorem histories {xs : List (Seg P)} (p : List UnitEdge) (hp : pureConn p) :
    evalD1CarryState xs p = .fresh ∨ evalD1CarryState xs p = .invalid := by
  induction p with
  | nil => exact Or.inl rfl
  | cons e tl ih =>
    have hk := hp e (List.mem_cons_self ..)
    have hh := ih (by intro x hx; exact hp x (List.mem_cons_of_mem _ hx))
    simp only [evalD1CarryState,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change stepD1CarryHistory xs (evalD1CarryState xs tl) e = .fresh ∨ stepD1CarryHistory xs (evalD1CarryState xs tl) e = .invalid
    rcases hh with h | h <;> rw [h] <;> simp [stepD1CarryHistory,d1CarryStep,hk]; split_ifs <;> simp_all; omega

theorem roomCarry : Room d1CarryRule.{u} := by
  intro A _ k xs p i j sc hp hr
  rcases histories (xs := xs) p hp with h | h <;>
    by_contra bad <;> simp [d1CarryRule,h,d1CarryStep,bad] at hr

private theorem historiesN {A : Type} [LinearOrder A] {xs : List (Seg A)} (p : List UnitEdge) (hp : pureConn p) :
    evalD1NoCapState xs p = .fresh ∨ evalD1NoCapState xs p = .invalid := by
  induction p with
  | nil => exact Or.inl rfl
  | cons e tl ih =>
    have hk := hp e (List.mem_cons_self ..)
    have hh := ih (by intro x hx; exact hp x (List.mem_cons_of_mem _ hx))
    simp only [evalD1NoCapState,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change stepD1NoCapHistory xs (evalD1NoCapState xs tl) e = .fresh ∨ stepD1NoCapHistory xs (evalD1NoCapState xs tl) e = .invalid
    rcases hh with h | h
    · rw [h]
      cases hb : firstOnlineBreakOrExpand? xs e.start false with
      | none => simp [stepD1NoCapHistory,d1NoCapStep,hk,hb]; split_ifs <;> simp_all; omega
      | some z =>
        rcases z with ⟨j,v⟩
        simp [stepD1NoCapHistory,d1NoCapStep,hk,hb]; split_ifs <;> simp_all; omega
    · simp [h,stepD1NoCapHistory,d1NoCapStep]
theorem roomNoCap : Room d1NoCapRule := by
  intro A _ k xs p i j sc hp hr
  rcases historiesN (xs := xs) p hp with h | h <;>
    by_contra bad <;> simp [d1NoCapRule,h,d1NoCapStep,bad] at hr
theorem roomSame (sub : UnitRule.{u}) : Room (d1SameLevelRule 0 sub) := by
  intro A _ k xs p i j sc hp hr
  by_contra bad
  by_cases h : k = 0 <;> simp [d1SameLevelRule,h,d1SameLevelStep,bad] at hr

variable {r : UnitRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}

private theorem constructByShrink {n : Nat} (s : Stage P) (k : Nat) (g : Good n s)
    (hd : DeterministicUnitRule r) (hmin : UnitMinBounds r) (hroom : Room r) :
    ∃ (rows : List (UnitChain n)) (lv : List (Stage P × (List Nat × List UnitKind))) (top : Stage P),
      UnitFit s.raw rows ∧
      realizeUnits dir s (rows.map fun row => (row.marks, row.kinds)) = some (lv, top) ∧
      (lv.zipIdx k).all (fun entry =>
        DeterministicUnits r entry.2 entry.1.1.items entry.1.2.1 entry.1.2.2) = true ∧
      (lv.zipIdx k).all (fun entry =>
        let es := edgesOfMarksKinds entry.1.2.1 entry.1.2.2
        es.zipIdx.all fun (e, idx) =>
          (r.rank entry.2 entry.1.1.items (es.take idx).reverse e.start e.stop e.kind).isSome) = true ∧
      r.ends (k + lv.length) top.items [] 0 = [] := by
  obtain ⟨es, w⟩ := walkUnit_exists r k s.items hd [] 0
  cases es with
  | nil =>
    cases w with
    | stop he => exact ⟨[], [], s, .nil, rfl, rfl, rfl, he⟩
  | cons e rest =>
    obtain ⟨row, up, anch, sub, asc, good, raw, len⟩ := lift_unit_row r k dir g w
    have smaller : up.items.length < s.items.length := by
      rw [len]
      exact shrinks hmin hroom w
    obtain ⟨rows, lv, top, fit, real, det, valid, done⟩ :=
      constructByShrink up (k + 1) good hd hmin hroom
    have hchk := deterministicUnits_of_walk r k s.items w
    refine ⟨row :: rows, (s, (marksOfEdges 0 (e :: rest), kindsOfEdges (e :: rest))) :: lv, top,
      .cons anch sub (raw ▸ fit), ?_, ?_, ?_, ?_⟩
    · simp [realizeUnits, asc, real]
    · simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true_iff]
      exact ⟨hchk, det⟩
    · simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true_iff]
      exact ⟨rank_valid_unit r k s.items hchk, valid⟩
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using done
termination_by s.items.length

/-- 口径二（由严格缩长）总存在唯一性定理（沿用主干顶层只查起点 0，含塔对象相等）。 -/
theorem existsUniqueByRoom (hd : DeterministicUnitRule r)
    (hmin : UnitMinBounds r) (hroom : Room r) :
    ∃ a : LocalCanonicalDecompD2 r dir base,
      ∀ b : LocalCanonicalDecompD2 r dir base, a = b := by
  have gb : Good base.items.length (Stage.bottom base) := by
    constructor <;> simp [Stage.bottom, List.pairwise_lt_range]; omega
  obtain ⟨rows, lv, top, fit, he, det, valid, htop⟩ :=
    constructByShrink (dir := dir) (Stage.bottom base) 0 gb hd hmin hroom
  let t : UnitLevelTower r dir base := ⟨⟨rows, fit.nest⟩, fit.anch, by simp [he]⟩
  have st : t.stages? = some (lv, top) := he
  have vt : ValidUnitDecomp t = true := by simpa [ValidUnitDecomp, st] using valid
  have ct : IsLocalCanonicalD2 t = true := by
    simp only [IsLocalCanonicalD2, st, Bool.and_eq_true_iff]
    exact ⟨det, by simpa using htop⟩
  exact ⟨⟨t, vt, ct⟩, fun b =>
    Subtype.ext (unitTower_eq_of_sameUnits (sameUnits_of_localCanonicalD2 _ _ ct b.property.2))⟩

theorem sameTop (sub : UnitRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P) :
  ∃ a : LocalCanonicalDecompD2 (d1SameLevelRule 0 sub) dir base, ∀ b, a = b :=
  existsUniqueByRoom (d1SameLevel_zero_det sub) (d1SameLevel_zero_minBounds sub) (roomSame sub)
theorem carryTop  (dir : CoarseDirPolicy) (base : AltSeq P) :
  ∃ a : LocalCanonicalDecompD2 d1CarryRule dir base, ∀ b, a = b :=
  existsUniqueByRoom d1Carry_det d1Carry_minBounds roomCarry
theorem nocapTop {A : Type} [LinearOrder A] (dir : CoarseDirPolicy) (base : AltSeq A) :
  ∃ a : LocalCanonicalDecompD2 d1NoCapRule dir base, ∀ b, a = b :=
  existsUniqueByRoom d1NoCap_det d1NoCap_minBounds roomNoCap

theorem mixedTop (d : Nat) (dir : CoarseDirPolicy) (base : AltSeq P) :
    ∃ a : LocalCanonicalDecompD2 (d1SameLevelRule d d1CarryRule) dir base, ∀ b, a = b := by
  apply existsUniqueByRoom (d1SameLevel_det d d1CarryRule d1Carry_det)
    (unitMinBounds_of_kindValid (d1SameLevel_kindValid d d1CarryRule d1Carry_kindValid))
  intro A _ k xs p i j sc hp hr
  by_cases low : k < d
  · exact roomCarry k xs p i j sc hp (by simpa [d1SameLevelRule,low] using hr)
  · by_contra bad
    by_cases eq : k = d <;> simp [d1SameLevelRule,low,eq,d1SameLevelStep,bad] at hr

#print axioms mixedTop
#print axioms sameTop
#print axioms carryTop
#print axioms nocapTop
end UnitsAudit
