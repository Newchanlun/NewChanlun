module
public import NineBridge
@[expose] public section
namespace Nine
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Path Chan.Defs.Order
open Chan.Proofs.CanonicalTower
open Scratch.WF1M9Rev ChanLab.Tower
universe u
variable {P : Type u} [LinearOrder P]

inductive Steps (len : Nat) : Nat → List (Nat × Bool) → Prop where
  | nil {i} : Steps len i []
  | cons {i j b tail} : i+3≤j → j≤len → Steps len j tail → Steps len i ((j,b)::tail)

theorem bingSteps (k : Nat) (xs : List (Seg P)) (q : List Nat) (i : Nat) :
    Steps xs.length i (subWalk bingRule1 k xs q i) := by
  rw [subWalk]
  split
  · rename_i j h
    change winners bingRule1 k xs q i = [j] at h
    obtain ⟨sc,hm⟩ := winner_mem _ _ _ h
    have ⟨lt,le,hr⟩ := mem_ends _ _ _ hm
    simp only [lt,le,and_self,↓reduceDIte]
    exact .cons (sameLevel_minThree 1 _ (sameLevel_zero_minThree nullRule) k xs q i j sc hr)
      le (bingSteps k xs (i::q) j)
  · exact .nil
termination_by xs.length-i
decreasing_by omega

theorem afterSteps {len i a : Nat} {w w' : List (Nat × Bool)} {pre : Bool}
    (s : Steps len a w) (h : afterStart i a w = some (w',pre)) :
    Steps len i w' := by
  induction s generalizing w' pre with
  | nil =>
    rw [afterStart] at h; split at h
    · simp_all
      exact .nil
    · contradiction
  | @cons a j b tail lo hi next ih =>
    rw [afterStart] at h; split at h
    · simp only [Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h; subst i;exact .cons lo hi next
    · cases hh : afterStart i j tail with
      | none => simp [hh] at h
      | some v => obtain ⟨w1,b1⟩:=v; simp [hh] at h; obtain ⟨rfl,rfl⟩:= h; exact ih hh

theorem runSteps {k i : Nat} {xs : List (Seg P)} {q : List Nat} {p : TrendTypeParams}
    {w : List (Nat × Bool)} {pre : Bool} (h : subRun p bingRule1 k xs q i = some (w,pre)) :
    Steps xs.length i w := by
  unfold subRun at h; cases hp : p.past with
  | relay =>
    simp only [hp,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h; exact bingSteps _ _ _ _
  | ownRow =>
    rw [hp] at h; exact afterSteps (bingSteps _ _ _ _) h

theorem stepBounds {len i n j : Nat} {w : List (Nat × Bool)} {b : Bool}
    (s : Steps len i w) (h : w[n]?=some (j,b)) :
    i+3≤j ∧ j≤len ∧ (n+1 < w.length → j+3≤len) := by
  induction s generalizing n with
  | nil => simp at h
  | @cons i e b' tail lo hi next ih =>
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      refine ⟨lo,hi,?_⟩;intro hlen
      cases next with
      | nil => simp at hlen
      | cons a b _ => omega
    | succ n =>
      have ⟨lo',hi',next'⟩ := ih (n:=n) (by simpa using h)
      exact ⟨by omega,hi',fun z => next' (by simp at z;omega)⟩

theorem witnessSpace {k i j sc : Nat} {xs : List (Seg P)} {q : List Nat} {p : TrendTypeParams}
    (hr : (trendTypeRuleWith p bingRule1).rank k xs q i j=some sc)
    (hc : (trendTypeRuleWith p bingRule1).confirmed k xs q i j=true) :
    i+3≤j ∧ j+3≤xs.length := by
  cases hg : ttGroup? p bingRule1 k xs q i with
  | none => simp [trendTypeRuleWith,hg] at hr
  | some v =>
    obtain ⟨e,w,c⟩:=v
    simp [trendTypeRuleWith,hg] at hc
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hc
    unfold ttGroup? at hg
    cases hs : subRun p bingRule1 k xs q i with
    | none => simp [hs] at hg
    | some v =>
      obtain ⟨ws,pr⟩ := v
      simp only [hs] at hg
      let m := groupLen (subCenterLists xs i ws)
      cases hh : ws[m-1]? with
      | none => change (match ws[m-1]? with | none => none | some (j,_) => some (j,decide (m<ws.length),_)) = _ at hg; simp [hh] at hg
      | some v =>
        obtain ⟨j,b⟩:=v
        change (match ws[m-1]? with | none => none | some (j,_) => some (j,decide (m<ws.length),_)) = _ at hg
        simp [hh] at hg
        obtain ⟨rfl,hm,_⟩ := hg
        obtain ⟨lo,_,le⟩ := stepBounds (runSteps hs) hh
        have pos : 1≤m := by dsimp [m,groupLen];omega
        exact ⟨lo,le (by omega)⟩

/-- 每个已确认归并块至少三段；末块还需要一个真实见证子块。 -/
theorem confirmedLength (p : TrendTypeParams) (k : Nat) (xs : List (Seg P)) (q : List Nat) (i : Nat)
    (ne : confirmedWalk (trendTypeRuleWith p bingRule1) k xs q i ≠ []) :
    i + 3*(confirmedWalk (trendTypeRuleWith p bingRule1) k xs q i).length + 3 ≤ xs.length := by
  obtain h | ⟨j,hw,hc,eq⟩ := confirmedWalk_cases (trendTypeRuleWith p bingRule1) k xs q i
  · exact False.elim (ne h)
  obtain ⟨sc,hm⟩ := winner_mem _ _ _ hw
  have hb := mem_ends _ _ _ hm
  have ⟨lo,hi⟩ := witnessSpace hb.2.2 hc
  rw [eq,List.length_cons]
  by_cases e : confirmedWalk (trendTypeRuleWith p bingRule1) k xs (i::q) j = []
  · simp [e];omega
  · have h' := confirmedLength p k xs (i::q) j e;omega
termination_by xs.length-i
decreasing_by omega

private theorem mapLen {A B : Type*} {f : A → Option B} {xs : List A} {ys : List B}
    (h : xs.mapM f = some ys) : ys.length=xs.length := by
  induction xs generalizing ys with
  | nil => simp_all
  | cons a l ih =>
    cases ha : f a with
    | none => simp [List.mapM_cons,ha] at h
    | some x =>
      cases hl : l.mapM f with
      | none => simp [List.mapM_cons,ha,hl] at h
      | some t => simp [List.mapM_cons,ha,hl] at h;subst ys;simp [ih hl]

theorem ascendLength {s up : Stage P} {dir : CoarseDirPolicy} {raw loc : List Nat}
    (h : s.ascend dir raw = some (loc,up)) : up.items.length = raw.length-1 := by
  unfold Stage.ascend at h
  split at h
  · contradiction
  · simp only [Option.bind_eq_bind] at h
    obtain ⟨bs,hh,eq⟩:=Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq,Prod.mk.injEq] at eq
    rw [←eq.2]; change bs.length=_
    rw [mapLen hh]; simp

theorem nonemptyInput (r : BlockRule.{u}) (dir : CoarseDirPolicy) (k : Nat) (s : Stage P) (f : Nat)
    (h : (confirmedCutsGo r dir k s f).length > 0) : confirmedRow r k s.items ≠ [] := by
  intro hn;cases f with
  | zero => simp [confirmedCutsGo] at h
  | succ f => simp [confirmedCutsGo,hn] at h

/-- 两层均按真实已确认行升层时，第二行可见至少需要 21 个底层段。 -/
theorem secondNeeds21 (p : TrendTypeParams) (dir : CoarseDirPolicy) (k : Nat) (s : Stage P) (f : Nat)
    (h : 2 ≤ (confirmedCutsGo (trendTypeRuleWith p bingRule1) dir k s f).length) :
    21 ≤ s.items.length := by
  let r := trendTypeRuleWith p bingRule1
  cases f with
  | zero => simp [confirmedCutsGo] at h
  | succ f =>
    change 2 ≤ (confirmedCutsGo r dir k s (f+1)).length at h
    rw [confirmedCutsGo] at h
    cases hc : confirmedRow r k s.items with
    | nil => simp [hc] at h
    | cons j js =>
      simp only [hc] at h
      let raw := (0::j::js).map fun idx => s.raw[idx]?.getD 0
      change 2 ≤ (match s.ascend dir raw with
        | some (_,up) => raw :: confirmedCutsGo r dir (k+1) up f
        | none => []).length at h
      cases ha : s.ascend dir raw with
      | none => simp only [ha] at h;contradiction
      | some v =>
        obtain ⟨loc,up⟩:=v
        simp only [ha,List.length_cons] at h
        have hn := nonemptyInput r dir (k+1) up f (by omega)
        have hu := confirmedLength p (k+1) up.items [] 0 hn
        have pos : 0 < (confirmedRow r (k+1) up.items).length := List.length_pos_iff.mpr hn
        change 0 < (confirmedWalk r (k+1) up.items [] 0).length at pos
        have lc := ascendLength ha
        have flen : raw.length=js.length+2 := by simp [raw]
        have h0 := confirmedLength p k s.items [] 0 (show confirmedRow r k s.items ≠ [] by simp [hc])
        change 0+3*(confirmedRow r k s.items).length+3 ≤ _ at h0
        rw [hc,List.length_cons] at h0
        dsimp [r] at pos
        omega
end Nine
