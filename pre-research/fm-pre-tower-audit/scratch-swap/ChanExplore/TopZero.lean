import ChanExplore.Rules

namespace PreTower.TopZero

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Limits Chan.Defs.Path
universe u
variable {P : Type u} [LinearOrder P] {r : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}

/-- 只检查塔顶的局部起点 0；逐层切点检查不变。 -/
def IsTopZeroCanonical (t : LevelTower r dir base) : Bool :=
  match t.stages? with
  | none => false
  | some (levels, top) =>
    levels.zipIdx.all (fun entry =>
      DeterministicBlocks r entry.2 entry.1.1.items entry.1.2) &&
      (r.ends levels.length top.items [] 0).isEmpty

abbrev TopZeroDecomp (r : BlockRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P) :=
  CanonicalDecomp r dir base (fun t => IsTopZeroCanonical t = true)

/-- Z1：原规范塔满足新规范。 -/
theorem z1 (t : LevelTower r dir base) (h : IsLocalCanonical t = true) :
    IsTopZeroCanonical t = true := by
  unfold IsLocalCanonical at h
  unfold IsTopZeroCanonical
  cases e : t.stages? with
  | none => simp [e] at h
  | some pair =>
    obtain ⟨levels,top⟩ := pair
    rw [e] at h
    obtain ⟨hrows,htop⟩ := Bool.and_eq_true_iff.mp h
    refine Bool.and_eq_true_iff.mpr ⟨hrows,?_⟩
    by_cases hlen : 0 < top.items.length
    · exact List.all_eq_true.mp htop 0 (List.mem_range.mpr hlen)
    · have empty : r.ends levels.length top.items [] 0 = [] := by
        by_contra hn
        obtain ⟨⟨j,sc⟩,hm⟩ := List.exists_mem_of_ne_nil _ hn
        obtain ⟨hj,hb,_⟩ := mem_ends r levels.length top.items hm
        omega
      simp [empty]

private theorem run_of_realize_zero {k : Nat} {s top : Stage P}
    {rows : List (List Nat)} {lv : List (Stage P × List Nat)}
    (hr : realize dir s rows = some (lv,top))
    (hrows : (lv.zipIdx k).all (okR r) = true)
    (htop : r.ends (k+lv.length) top.items [] 0 = []) :
    Run r dir k s rows := by
  induction rows generalizing k s lv with
  | nil =>
    simp [realize] at hr
    obtain ⟨rfl,rfl⟩ := hr
    exact .top (by simpa using htop)
  | cons row rows ih =>
    cases hs : s.ascend dir row with
    | none => simp [realize,hs] at hr
    | some pair =>
      obtain ⟨lc,up⟩ := pair
      cases er : realize dir up rows with
      | none => simp [realize,hs,er] at hr
      | some pair =>
        obtain ⟨lv',top'⟩ := pair
        simp [realize,hs,er] at hr
        obtain ⟨rfl,rfl⟩ := hr
        simp only [List.zipIdx_cons,List.all_cons,Bool.and_eq_true_iff] at hrows
        exact .next hs hrows.1
          (ih er hrows.2 (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using htop))

private theorem run_of_topZero (t : LevelTower r dir base) (hc : IsTopZeroCanonical t = true) :
    Run r dir 0 (Stage.bottom base) t.cuts := by
  unfold IsTopZeroCanonical LevelTower.stages? at hc
  split at hc
  · contradiction
  · rename_i lv top he
    exact run_of_realize_zero he (Bool.and_eq_true_iff.mp hc).1
      (by simpa using (Bool.and_eq_true_iff.mp hc).2)

/-- Z2：同一底层、规则和粗化方向策略下，切点唯一；不需要规则级确定性或合法性前提。 -/
theorem z2 (a b : LevelTower r dir base)
    (ha : IsTopZeroCanonical a = true) (hb : IsTopZeroCanonical b = true) :
    a.sameCuts b :=
  run_unique r (run_of_topZero a ha) (run_of_topZero b hb)

/-- 量化所有层深、一般段列、历史和候选边界。 -/
def MinThree (r : BlockRule.{u}) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A)) (past : List Nat)
    (i j sc : Nat), r.rank k xs past i j = some sc → i+3 ≤ j

private theorem construct_zero {n : Nat} (s : Stage P) (k : Nat) (g : Good n s)
    (hd : DeterministicRule r)
    (hmin : ∀ (k : Nat) (xs : List (Seg P)) p i j sc, r.rank k xs p i j = some sc → i+3 ≤ j) :
    ∃ (rows : List (CutChain n)) (lv : List (Stage P × List Nat)) (top : Stage P),
      Fit s.raw rows ∧ realize dir s (rows.map CutChain.marks) = some (lv,top) ∧
      (lv.zipIdx k).all (okR r) = true ∧ (lv.zipIdx k).all (okV r) = true ∧
      r.ends (k+lv.length) top.items [] 0 = [] := by
  obtain ⟨tail,w⟩ := walk_exists r k s.items hd [] 0
  cases tail with
  | nil =>
    cases w with
    | stop he => exact ⟨[],[],s,.nil,rfl,rfl,rfl,he⟩
  | cons j js =>
    obtain ⟨row,up,anch,sub,asc,good,raw,len⟩ := lift_row r k dir g w
    have sz := walk_size r k s.items w (hmin k s.items) (Nat.zero_le _)
    have smaller : up.items.length < s.items.length := by
      rw [len]; simp at sz ⊢; omega
    obtain ⟨rows,lv,top,fit,real,det,valid,done⟩ := construct_zero up (k+1) good hd hmin
    have chk := blocks_of_walk r k s.items w
    refine ⟨row::rows,(s,0::j::js)::lv,top,.cons anch sub (raw ▸ fit),?_,?_,?_,?_⟩
    · simp [realize,asc,real]
    · exact Bool.and_eq_true_iff.mpr ⟨chk,det⟩
    · exact Bool.and_eq_true_iff.mpr ⟨rank_valid r k s.items chk,valid⟩
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using done
termination_by s.items.length

/-- Z3：相对当前价格类型的三段下界足够，不要求顶层的其他起点穷尽。 -/
theorem z3 (hd : DeterministicRule r)
    (hmin : ∀ (k : Nat) (xs : List (Seg P)) p i j sc, r.rank k xs p i j = some sc → i+3 ≤ j) :
    ∃ a : TopZeroDecomp r dir base, ∀ b : TopZeroDecomp r dir base, a.val.sameCuts b.val := by
  have gb : Good base.items.length (Stage.bottom base) := by
    constructor <;> simp [Stage.bottom,List.pairwise_lt_range]; omega
  obtain ⟨rows,lv,top,fit,he,det,valid,htop⟩ := construct_zero (dir:=dir) (Stage.bottom base) 0 gb hd hmin
  let t : LevelTower r dir base := ⟨⟨rows,fit.nest⟩,fit.anch,by simp [he]⟩
  have st : t.stages? = some (lv,top) := he
  have vt : ValidDecomp t = true := by simpa [ValidDecomp,st] using valid
  have ct : IsTopZeroCanonical t = true := by
    simp only [IsTopZeroCanonical,st,Bool.and_eq_true_iff]
    exact ⟨det,by simpa using htop⟩
  exact ⟨⟨t,vt,ct⟩,fun b => z2 _ _ ct b.property.2⟩

private theorem firstSeed_ge {xs : List (Seg P)} {i seed : Nat}
    (h : firstSeedFrom xs i = some seed) : i ≤ seed := by
  obtain ⟨a,_,eq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
  omega

theorem carry_minThree : MinThree (carryNineRule CarryNineParams.default) := by
  intro A inst k xs p i j sc h
  change carryScore CarryNineParams.default xs p i j = some sc at h
  rcases score_info h with ⟨hc,_⟩ | ⟨hc,_⟩ <;>
    (unfold C carryClass at hc
     cases he : firstSeedFrom xs i with
     | none => simp [carrySeed?,carryStart,CarryNineParams.default,he] at hc
     | some seed =>
       simp [carrySeed?,carryStart,CarryNineParams.default,he] at hc
       exact Nat.le_trans (Nat.add_le_add_right (firstSeed_ge he) 3) hc.1.2)

private theorem window_start {xs : List (Seg P)} {i j : Nat} {z : Center P}
    (h : Center.window? xs i j = some z) : z.start = i := by
  unfold Center.window? at h
  repeat' (first | split at h | contradiction)
  simp at h
  subst z
  rfl

private theorem scan_minThree {A : Type} [LinearOrder A] {xs : List (Seg A)} {seed : Nat} {requireThird : Bool}
    {j : Nat} {tag : Bool} (h : firstBreakOrExpand? xs seed requireThird = some (j,tag)) :
    seed+3 ≤ j := by
  unfold firstBreakOrExpand? at h
  simp only [Option.bind_eq_bind] at h
  obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨next,_,h⟩ := Option.bind_eq_some_iff.mp h
  have hstart := window_start hz
  split at h
  · contradiction
  · obtain ⟨k,_,hk⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨leave,_,hk⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨back,_,hk⟩ := Option.bind_eq_some_iff.mp hk
    cases ed : back.dir.flip <;> simp only [ed] at hk <;>
      (split at hk
       · rename_i ht
         have hbound : z.start+3 ≤ k :=
           of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1
         rw [hstart] at hbound
         split at hk <;> (simp at hk; omega)
       · split at hk
         · rename_i he
           have hbound : z.start+3 ≤ k :=
             of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
               (Bool.and_eq_true_iff.mp he).1).1).2
           rw [hstart] at hbound
           split at hk <;> (simp at hk; omega)
         · contradiction)

theorem nocap_minThree : MinThree noCapRule := by
  intro A inst k xs p i j sc h
  change (if completesUncapped xs i j then some 0 else none) = some sc at h
  split at h
  · rename_i completed
    cases he : firstSeedFrom xs i with
    | none => simp [completesUncapped,he] at completed
    | some seed =>
      simp only [completesUncapped,he,beq_iff_eq] at completed
      obtain ⟨⟨tail,tag⟩,ev,htail⟩ := Option.map_eq_some_iff.mp completed
      change tail = j at htail
      subst tail
      unfold firstOnlineBreakOrExpand? at ev
      obtain ⟨t,_,hit⟩ := List.exists_of_findSome?_eq_some ev
      exact Nat.le_trans (Nat.add_le_add_right (firstSeed_ge he) 3) (scan_minThree hit)
  · contradiction

theorem sameLevel_minThree (d : Nat) (sub : BlockRule.{u}) (hs : MinThree sub) :
    MinThree (sameLevelRule d sub) := by
  intro A inst k xs p i j sc h
  by_cases hk : k<d
  · exact hs k xs p i j sc (by simpa only [sameLevelRule,hk,↓reduceIte] using h)
  · simp [sameLevelRule,hk] at h
    omega

/-- 与 `CanonicalUniqueSpec` 使用同一切点唯一性结论，不加历史抽取或接口律前件。 -/
abbrev TopZeroUnique (r : BlockRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P) :=
  ∃ a : TopZeroDecomp r dir base, ∀ b : TopZeroDecomp r dir base, a.val.sameCuts b.val

theorem z4_carry_all : TopZeroUnique (carryNineRule CarryNineParams.default) dir base :=
  z3 carry_det (carry_minThree (A:=P))

theorem z4_nocap_all {A : Type} [LinearOrder A] {b : AltSeq A} :
    TopZeroUnique noCapRule dir b :=
  z3 nocap_det (nocap_minThree (A:=A))

theorem z4_sameLevel_carry_all (d : Nat) :
    TopZeroUnique (sameLevelRule d (carryNineRule CarryNineParams.default)) dir base :=
  z3 (sameLevel_det d _ carry_det) (sameLevel_minThree d _ carry_minThree (A:=P))

theorem z4_sameLevel_nocap_all {A : Type} [LinearOrder A] {b : AltSeq A} (d : Nat) :
    TopZeroUnique (sameLevelRule d noCapRule) dir b :=
  z3 (sameLevel_det d _ nocap_det) (sameLevel_minThree d _ nocap_minThree (A:=A))

/-- 任意历史抽取器均可用；此构造不需要完整的接口律。 -/
theorem spec_topZero (extract : History P → AltSeq P)
    (hd : DeterministicRule r) (hm : MinThree r) :
    CanonicalUniqueSpec r dir extract (fun _ t => IsTopZeroCanonical t = true) := by
  intro _laws h
  exact z3 hd (hm (A:=P))

theorem z4_carry (extract : History P → AltSeq P) :
    CanonicalUniqueSpec (carryNineRule CarryNineParams.default) dir extract
      (fun _ t => IsTopZeroCanonical t = true) :=
  spec_topZero extract carry_det carry_minThree

theorem z4_nocap {A : Type} [LinearOrder A] (extract : History A → AltSeq A) :
    CanonicalUniqueSpec noCapRule dir extract (fun _ t => IsTopZeroCanonical t = true) :=
  spec_topZero extract nocap_det nocap_minThree

theorem z4_sameLevel (extract : History P → AltSeq P) (d : Nat) (sub : BlockRule.{u})
    (hd : DeterministicRule sub) (hm : MinThree sub) :
    CanonicalUniqueSpec (sameLevelRule d sub) dir extract (fun _ t => IsTopZeroCanonical t = true) :=
  spec_topZero extract (sameLevel_det d sub hd) (sameLevel_minThree d sub hm)

theorem z4_sameLevel_carry (extract : History P → AltSeq P) (d : Nat) :
    CanonicalUniqueSpec (sameLevelRule d (carryNineRule CarryNineParams.default)) dir extract
      (fun _ t => IsTopZeroCanonical t = true) :=
  z4_sameLevel extract d _ carry_det carry_minThree

theorem z4_sameLevel_nocap {A : Type} [LinearOrder A] (extract : History A → AltSeq A) (d : Nat) :
    CanonicalUniqueSpec (sameLevelRule d noCapRule) dir extract (fun _ t => IsTopZeroCanonical t = true) :=
  z4_sameLevel extract d _ nocap_det nocap_minThree

/-- Z5：如果旧规范塔存在，它与任何新规范塔的切点相同。 -/
theorem z5 (old new : LevelTower r dir base)
    (ho : IsLocalCanonical old = true) (hn : IsTopZeroCanonical new = true) :
    old.sameCuts new :=
  z2 old new (z1 old ho) hn

/-- 零行塔：没有切点行，也不做任何粗化。 -/
def emptyTower (r : BlockRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P) : LevelTower r dir base :=
  ⟨⟨[],by simp⟩,by simp,rfl⟩

private theorem emptyTower_checks (h : r.ends 0 base.items [] 0 = []) :
    ValidDecomp (emptyTower r dir base) = true ∧ IsTopZeroCanonical (emptyTower r dir base) = true := by
  simp [emptyTower,ValidDecomp,IsTopZeroCanonical,LevelTower.stages?,LevelTower.cuts,realize,Stage.bottom,h]

private theorem emptyTower_unique (h : r.ends 0 base.items [] 0 = []) :
    ∃ a : TopZeroDecomp r dir base, a.val.cuts = [] ∧ ∀ b : TopZeroDecomp r dir base, b.val.cuts = [] := by
  let a := emptyTower r dir base
  have ha := emptyTower_checks (dir:=dir) h
  exact ⟨⟨a,ha.1,ha.2⟩,rfl,fun b => z2 b.val a b.property.2 ha.2⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem z6_carry (dir : CoarseDirPolicy) :
    ∃ a : TopZeroDecomp (carryNineRule CarryNineParams.default) dir bC, a.val.cuts = [] ∧
      ∀ b : TopZeroDecomp (carryNineRule CarryNineParams.default) dir bC, b.val.cuts = [] :=
  emptyTower_unique (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem z6_nocap (dir : CoarseDirPolicy) :
    ∃ a : TopZeroDecomp noCapRule dir bN, a.val.cuts = [] ∧
      ∀ b : TopZeroDecomp noCapRule dir bN, b.val.cuts = [] :=
  emptyTower_unique (by decide)

theorem z6_sameLevel (dir : CoarseDirPolicy) (sub : BlockRule.{0}) :
    ∃ a : TopZeroDecomp (sameLevelRule 0 sub) dir bS, a.val.cuts = [] ∧
      ∀ b : TopZeroDecomp (sameLevelRule 0 sub) dir bS, b.val.cuts = [] :=
  emptyTower_unique (show (sameLevelRule 0 noCapRule).ends 0 bS.items [] 0 = [] by decide)

private def readWitness (r : BlockRule.{0}) (b : AltSeq Nat) :
    List (List Nat) × Bool × Bool × Bool × List (Nat × Nat) × List (Nat × Nat) :=
  let t := emptyTower r .firstSegment b
  (t.cuts, ValidDecomp t, IsLocalCanonical t, IsTopZeroCanonical t,
    r.ends 0 b.items [] 0, r.ends 0 b.items [] 1)

-- (切点行表, 合法, 旧规范, 新规范, ends(0), ends(1))
#eval ("默认九段", readWitness (carryNineRule CarryNineParams.default) bC)
#eval ("无上限", readWitness noCapRule bN)
#eval ("同级别 0（委托无上限）", readWitness (sameLevelRule 0 noCapRule) bS)
#eval ("同级别 0（委托默认九段）", readWitness (sameLevelRule 0 (carryNineRule CarryNineParams.default)) bS)

#print axioms z1
#print axioms run_of_realize_zero
#print axioms run_of_topZero
#print axioms z2
#print axioms construct_zero
#print axioms z3
#print axioms firstSeed_ge
#print axioms carry_minThree
#print axioms window_start
#print axioms scan_minThree
#print axioms nocap_minThree
#print axioms sameLevel_minThree
#print axioms z4_carry_all
#print axioms z4_nocap_all
#print axioms z4_sameLevel_carry_all
#print axioms z4_sameLevel_nocap_all
#print axioms spec_topZero
#print axioms z4_carry
#print axioms z4_nocap
#print axioms z4_sameLevel
#print axioms z4_sameLevel_carry
#print axioms z4_sameLevel_nocap
#print axioms z5
#print axioms emptyTower_checks
#print axioms emptyTower_unique
#print axioms z6_carry
#print axioms z6_nocap
#print axioms z6_sameLevel

end PreTower.TopZero
