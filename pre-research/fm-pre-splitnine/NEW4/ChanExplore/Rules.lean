import ChanExplore.Greedy

namespace PreTower
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order
universe u
variable {P : Type u} [LinearOrder P]
theorem ranked_mem (r : BlockRule) {k p i j sc} {xs : List (Seg P)} (a : i<j) (b : j≤xs.length)
    (h : r.rank k xs p i j = some sc) : (j,sc) ∈ r.ends k xs p i :=
  List.mem_filterMap.mpr ⟨j,List.mem_range.mpr (by omega),by simp [a,h]⟩

theorem det_at (r : BlockRule) (k : Nat) (xs : List (Seg P)) (p : List Nat) (i : Nat)
    (hu : ∀ j l, r.preferred k xs p i j = true → r.preferred k xs p i l = true → j=l)
    (hn : r.ends k xs p i ≠ []) :
    ((r.ends k xs p i).filter fun e => r.preferred k xs p i e.1).length=1 := by
  let es := r.ends k xs p i
  let ws := es.filter fun e => r.preferred k xs p i e.1
  have sn : (es.map Prod.snd) ≠ [] := by simpa [es] using hn
  let mx := (es.map Prod.snd).max sn
  have hm : mx∈es.map Prod.snd := List.max_mem sn
  obtain ⟨⟨j,sc⟩,he,hsc⟩ := List.mem_map.mp hm
  change sc=mx at hsc
  obtain ⟨lo,hi,hr⟩ := mem_ends r k xs he
  have pref : r.preferred k xs p i j = true := by
    simp only [BlockRule.preferred,hr,lo,hi,and_self,decide_true,Bool.true_and]
    apply List.all_eq_true.mpr
    intro e h
    exact decide_eq_true (hsc ▸ List.le_max_of_mem (List.mem_map_of_mem (f:=Prod.snd) h))
  have non : (j,sc) ∈ ws := List.mem_filter.mpr ⟨he,pref⟩
  have ord : es.Pairwise (fun a b => a.1<b.1) := by
    apply List.pairwise_filterMap.mpr
    apply (List.pairwise_lt_range).imp
    intro a b lt v hv w hw
    split at hv <;> split at hw <;> simp_all
    obtain ⟨_,_,rfl⟩ := hv
    obtain ⟨_,_,rfl⟩ := hw
    exact lt
  have ow := ord.filter (fun e => r.preferred k xs p i e.1)
  change ws.Pairwise _ at ow
  change ws.length=1
  cases ew : ws with
  | nil => simp [ew] at non
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b rest =>
      have ha : a ∈ ws := by simp [ew]
      have hb : b ∈ ws := by simp [ew]
      have eq := hu _ _ (List.mem_filter.mp ha).2 (List.mem_filter.mp hb).2
      rw [ew] at ow
      have lt := (List.pairwise_cons.mp ow).1 b (by simp)
      omega

theorem pref_info (r : BlockRule) {k xs p i j} (h : r.preferred (P:=P) k xs p i j = true) :
    ∃ sc, r.rank k xs p i j = some sc ∧ i<j ∧ j≤xs.length ∧ ∀ e∈r.ends k xs p i, e.2≤sc := by
  unfold BlockRule.preferred at h
  split at h
  · contradiction
  · rename_i sc hr
    simp at h
    exact ⟨sc,hr,h.1.1,h.1.2,fun ⟨a,b⟩ => h.2 a b⟩

theorem nocap_det : DeterministicRule noCapRule := by
  intro P inst k xs p i
  apply det_at
  intro j l h g
  obtain ⟨_,hr,_⟩ := pref_info _ h
  obtain ⟨_,hs,_⟩ := pref_info _ g
  change (if completesUncapped xs i j then _ else none) = some _ at hr
  change (if completesUncapped xs i l then _ else none) = some _ at hs
  split at hr <;> split at hs <;> try contradiction
  rename_i hj hl
  cases he : firstSeedFrom xs i with
  | none => simp [completesUncapped,he] at hj
  | some t =>
    simp only [completesUncapped,he,beq_iff_eq] at hj hl
    exact Option.some.inj (hj.symm.trans hl)

def BadTop (r : BlockRule) (b : AltSeq P) (i : Nat) : Prop :=
  r.ends 0 b.items [] 0 = [] ∧ i<b.items.length ∧ r.ends 0 b.items [] i ≠ []

theorem badTop_empty {r : BlockRule} {b : AltSeq P} {i} (h : BadTop r b i) (dir : CoarseDirPolicy) :
    ¬ Nonempty (LocalCanonicalDecomp r dir b) := by
  rintro ⟨t⟩
  have tr := (g2 r dir t.val.cuts).mp ⟨t,rfl⟩
  generalize t.val.cuts = rows at tr
  cases tr with
  | top e => exact h.2.2 (e _ h.2.1)
  | next w _ _ =>
    cases w with
    | step hw _ => simp [winners,Stage.bottom,h.1] at hw
theorem win_fields {xs : List (Seg P)} {s j} {z : Center P} (h : Center.window? xs s j = some z) :
    xs.extract s j = z.cover ∧ s+3≤j ∧ j≤xs.length := by
  unfold Center.window? at h
  split at h
  · contradiction
  · rename_i hj
    split at h
    · rename_i a b c tail he
      split at h
      · split at h
        · simp at h
          subst z
          have hl := congrArg List.length he
          simp [List.extract] at hl
          exact ⟨he,by omega,by omega⟩
        · contradiction
      · contradiction
    · contradiction

theorem before_longer {xs : List (Seg P)} {s j l} {a b : Center P} {v}
    (ha : Center.window? xs s j = some a) (hb : Center.window? xs s l = some b)
    (hj : j<l) (hv : xs[j]? = some v) : a.extendsWith v := by
  obtain ⟨ea,low,high⟩ := win_fields ha
  obtain ⟨eb,low',high'⟩ := win_fields hb
  have pref : xs.extract s j <+: xs.extract s l := by
    simpa [List.extract] using List.take_prefix_take_left (l:=xs.drop s) (show j-s≤l-s by omega)
  rw [ea,eb] at pref
  rcases pref with ⟨t,ht⟩
  simp [Center.cover] at ht
  obtain ⟨aa,bb,cc,_⟩ := ht
  have core : a.core=b.core := by cases a; cases b; simp_all [Center.core]
  have eq : (xs.extract s l)[j-s]? = some v := by
    simp [List.extract,show j-s<l-s by omega,show s+(j-s)=j by omega,hv]
  rw [eb] at eq
  obtain ⟨m,hm⟩ : ∃ m,j-s=m+3 := ⟨j-s-3,by omega⟩
  rw [hm] at eq
  simp [Center.cover] at eq
  rw [Center.extendsWith,core]
  exact b.extension v (List.mem_of_getElem? eq)
abbrev C {A : Type u} [LinearOrder A] (xs : List (Seg A)) (p : List Nat) (i j : Nat) :=
  carryClass CarryNineParams.default xs p i j
-- An ordinary end is either a valid cap or the first failed extension strictly before it.
theorem class_zero {A : Type u} [LinearOrder A] {xs : List (Seg A)} {p i j}
    (h : C xs p i j = some 0) :
    ∃ s, firstSeedFrom xs i = some s ∧
      ((j=s+9 ∧ (Center.window? xs s j).isSome) ∨
       (j<s+9 ∧ ∃ (z : Center A) (v : Seg A), Center.window? xs s j = some z ∧ xs[j]?=some v ∧ ¬ z.extendsWith v)) := by
  unfold C carryClass at h
  cases he : firstSeedFrom xs i with
  | none => simp [carrySeed?,carryStart,CarryNineParams.default,he] at h
  | some s =>
    refine ⟨s,rfl,?_⟩
    simp [carrySeed?,carryStart,CarryNineParams.default,he] at h
    obtain ⟨_,h⟩ := h
    split at h
    · rename_i cap
      split at h <;> try contradiction
      exact Or.inl ⟨by assumption,by simp_all⟩
    · split at h <;> try contradiction
      split at h <;> try contradiction
      right
      split at h <;> try contradiction
      split at h <;> try contradiction
      exact ⟨by omega,_,_,by assumption,by assumption,by simp; grind⟩

theorem zero_unique {A : Type u} [LinearOrder A] {xs : List (Seg A)} {p i j l}
    (a : C xs p i j=some 0) (b : C xs p i l=some 0) : j=l := by
  wlog le : j≤l generalizing j l
  · exact (this b a (by omega)).symm
  by_contra ne
  obtain ⟨s,hs,h⟩ := class_zero a
  obtain ⟨q,hq,t⟩ := class_zero b
  rw [hs] at hq
  cases hq
  rcases h with ⟨hj,_⟩ | ⟨hj,z,v,hz,hv,notext⟩
  · rcases t with ⟨hl,_⟩ | ⟨hl,_⟩ <;> omega
  · rcases t with ⟨hl,win⟩ | ⟨hl,z',_,hw,_,_⟩
    · obtain ⟨z',hw⟩ := Option.isSome_iff_exists.mp win
      exact notext (before_longer hz hw (by omega) hv)
    · exact notext (before_longer hz hw (by omega) hv)
theorem class_bounds {A : Type u} [LinearOrder A] {xs : List (Seg A)} {p i j v}
    (h : C xs p i j = some v) : i<j ∧ j≤xs.length := by
  unfold C carryClass at h
  cases he : firstSeedFrom xs i with
  | none => simp [carrySeed?,carryStart,CarryNineParams.default,he] at h
  | some s =>
    simp [carrySeed?,carryStart,CarryNineParams.default,he] at h
    have mem := List.mem_of_find?_eq_some (by exact he)
    change s ∈ (List.range (xs.length-i)).map (i+·) at mem
    obtain ⟨a,_,ea⟩ := List.mem_map.mp mem
    exact ⟨by omega,h.1.1⟩

abbrev D : BlockRule.{u} := carryNineRule CarryNineParams.default
theorem upgraded_score {A : Type u} [LinearOrder A] {xs : List (Seg A)} {p i j}
    (h : C xs p i j=some 1) :
    ∃ t, t≤j ∧ C xs p i t=some 1 ∧ carryScore CarryNineParams.default xs p i t=some 2 := by
  classical
  let S := fun t => C xs p i t=some 1
  have ex : ∃ t,S t := ⟨j,h⟩
  let t := Nat.find ex
  have ht : C xs p i t=some 1 := Nat.find_spec ex
  have no : ∀ l<t, ¬ S l := fun l hl => Nat.find_min ex hl
  refine ⟨t,Nat.find_min' ex h,ht,?_⟩
  simp only [carryScore,ht]
  have fail : ((List.range t).any fun l => C xs p i l == some 1) = false := by simpa [S] using no
  rw [show ((List.range t).any _) = false from fail]
  rfl

theorem score_info {A : Type u} [LinearOrder A] {xs : List (Seg A)} {p i j sc}
    (h : carryScore CarryNineParams.default xs p i j=some sc) :
    (C xs p i j=some 0 ∧ sc=0) ∨
    (C xs p i j=some 1 ∧ (sc=1 ∨ (sc=2 ∧ ∀ t<j, C xs p i t≠some 1))) := by
  unfold carryScore at h
  split at h
  · rename_i hc
    right; refine ⟨hc,?_⟩
    split at h
    · left; simpa using h.symm
    · right; constructor
      · simpa using h.symm
      · intro t ht hct
        have yes : ((List.range j).any fun q => carryClass CarryNineParams.default xs p i q == some 1) = true :=
          List.any_eq_true.mpr ⟨t,List.mem_range.mpr ht,by simp [← hct]⟩
        contradiction
  · left; exact ⟨by assumption,by simpa using h.symm⟩
  · contradiction

theorem carry_det : DeterministicRule D := by
  intro A inst k xs p i
  apply det_at
  intro j l h g
  obtain ⟨a,ha,ij,bj,maxj⟩ := pref_info _ h
  obtain ⟨b,hb,il,bl,maxl⟩ := pref_info _ g
  have mj := ranked_mem D ij bj ha
  have ml := ranked_mem D il bl hb
  have same : a=b := Nat.le_antisymm (maxl _ mj) (maxj _ ml)
  subst b
  change carryScore CarryNineParams.default xs p i j = some a at ha
  change carryScore CarryNineParams.default xs p i l = some a at hb
  rcases score_info ha with ⟨cj,rfl⟩ | ⟨cj,aa⟩
  · rcases score_info hb with ⟨cl,_⟩ | ⟨_,h'⟩
    · exact zero_unique cj cl
    · omega
  · rcases score_info hb with ⟨_,h0⟩ | ⟨cl,bb⟩
    · omega
    · rcases aa with rfl | ⟨rfl,nj⟩
      · obtain ⟨t,_,ct,st⟩ := upgraded_score cj
        have ⟨it,bt⟩ := class_bounds ct
        have h2 : (t,2)∈D.ends k xs p i := ranked_mem D it bt st
        exact False.elim (by have := maxj _ h2; omega)
      · rcases bb with bad | ⟨_,nl⟩
        · omega
        · by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hj|hl
          · exact nl _ hj cj
          · exact nj _ hl cl

#print axioms carry_det
#print axioms nocap_det
theorem sameLevel_det (d : Nat) (sub : BlockRule.{u}) (hs : DeterministicRule sub) :
    DeterministicRule (sameLevelRule d sub) := by
  intro A inst k xs p i
  by_cases hk : k<d
  · simpa only [BlockRule.ends,BlockRule.preferred,sameLevelRule,hk,↓reduceIte] using hs k xs p i
  · apply det_at
    intro j l h g
    have bound (b : Nat) (q : (sameLevelRule d sub).preferred k xs p i b=true) : b=i+3 := by
      obtain ⟨sc,hr,_⟩ := pref_info _ q
      simp [sameLevelRule,hk] at hr
      exact hr.1.1.2
    exact (bound _ h).trans (bound _ g).symm

def prices (ps : List Nat) : List (Seg Nat) :=
  (ps.zip ps.tail).zipIdx.map fun ((a,b),i) =>
    ⟨if a<b then .up else .down,⟨min a b,max a b,(min_le_left _ _).trans (le_max_left _ _)⟩,⟨i,i+1,by omega⟩⟩

def bS : AltSeq Nat := ⟨prices [1,0,3,2,3],by decide⟩
def bC : AltSeq Nat := ⟨prices [0,2,0,3,2,3,0,1],by decide⟩
def bN : AltSeq Nat := ⟨prices [0,1,0,3,2,3,0,1],by decide⟩
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
theorem missing_S (d : CoarseDirPolicy) : ¬ Nonempty (LocalCanonicalDecomp (sameLevelRule 0 noCapRule) d bS) :=
  badTop_empty (i:=1) (by unfold BadTop; decide) d
theorem missing_C (d : CoarseDirPolicy) : ¬ Nonempty (LocalCanonicalDecomp D d bC) :=
  badTop_empty (i:=1) (by unfold BadTop; decide) d
theorem missing_N (d : CoarseDirPolicy) : ¬ Nonempty (LocalCanonicalDecomp noCapRule d bN) :=
  badTop_empty (i:=1) (by unfold BadTop; decide) d

#print axioms sameLevel_det
#print axioms missing_S
#print axioms missing_C
#print axioms missing_N
#eval [D.ends 0 bC.items [] 0,D.ends 0 bC.items [] 1, noCapRule.ends 0 bN.items [] 0,noCapRule.ends 0 bN.items [] 1,(sameLevelRule 0 D).ends 0 bS.items [] 0,(sameLevelRule 0 D).ends 0 bS.items [] 1]
end PreTower
