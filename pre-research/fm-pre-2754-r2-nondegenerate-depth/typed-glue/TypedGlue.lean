import Chan.Proofs.TrendTypeBasics
import Mathlib.Data.List.Chain

namespace R2.TypedGlue
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.TrendTypeBasics
variable {P : Type _} [LinearOrder P] {xs : List (Seg P)}

abbrev Touch (i : Nat) (z : Center P) := i < z.stop ∧ z.start < i+3
abbrev Had (cs : List (Center P)) (i : Nat) := cs.any (fun z => decide (Touch i z))
abbrev sameData (b : Finished xs) (s t : Nat) (cs : List (Center P)) :=
  b.first = s ∧ b.stop = t ∧ b.centers = cs
abbrev Matches (p l r : Finished xs) := sameData p l.first r.stop (l.centers ++ r.centers)

private theorem covered {cs : List (Center P)} {i : Nat} :
    Had cs i = true ↔ ∃ z ∈ cs, Touch i z := by simp

/-- 若跨缝，旧账中能相交的某个枢存在，当且仅当左末或右首能相交。 -/
theorem near_iff (l r : Finished xs) (adj : l.stop = r.first) (i : Nat)
    (h1 : i < l.stop) (h2 : l.stop < i+3) :
    (∃ z ∈ l.centers ++ r.centers, Touch i z) ↔
    ((∃ z, l.centers.getLast? = some z ∧ i < z.stop) ∨
     (∃ z, r.centers.head? = some z ∧ z.start < i+3)) := by
  constructor
  · rintro ⟨z,hz,hit⟩
    rcases List.mem_append.mp hz with hz | hz
    · left
      cases hh : l.centers.getLast? with
      | none => simp [List.getLast?_eq_none_iff.mp hh] at hz
      | some a =>
        refine ⟨a,rfl,?_⟩
        obtain ⟨cs,he⟩ := List.getLast?_eq_some_iff.mp hh
        have ord := l.ordered
        rw [he,List.pairwise_append] at ord
        rw [he,List.mem_append] at hz
        rcases hz with hz | hz
        · have h := ord.2.2 z hz a (by simp)
          exact lt_of_lt_of_le hit.1 (le_trans h (Nat.le_add_right _ _))
        · have h : z = a := by simpa using hz
          simpa [← h] using hit.1
    · right
      cases hh : r.centers.head? with
      | none => simp [List.head?_eq_none_iff.mp hh] at hz
      | some a =>
        refine ⟨a,rfl,?_⟩
        obtain ⟨cs,he⟩ := List.head?_eq_some_iff.mp hh
        have ord := r.ordered
        rw [he,List.pairwise_cons] at ord
        rw [he,List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hit.2
        · have h := ord.1 z hz
          exact lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) h) hit.2
  · rintro (⟨z,hz,hit⟩|⟨z,hz,hit⟩)
    · obtain ⟨cs,he⟩ := List.getLast?_eq_some_iff.mp hz
      have hm : z ∈ l.centers := by simp [he]
      have hl := (l.inside z hm).2.1
      have ho : z.start ≤ z.stop := Nat.le_add_right _ _
      exact ⟨z,List.mem_append_left _ hm,hit,by omega⟩
    · obtain ⟨cs,he⟩ := List.head?_eq_some_iff.mp hz
      have hm : z ∈ r.centers := by simp [he]
      have hs := (r.inside z hm).1
      have ho : z.start ≤ z.stop := Nat.le_add_right _ _
      exact ⟨z,List.mem_append_right _ hm,by omega,hit⟩

/-- 越界、非跨缝或不能成核的三段不产生义务。只读取左右账的边缘枢。 -/
def slot (l r : Finished xs) (i : Nat) : Bool :=
  if l.first ≤ i ∧ i < l.stop ∧ l.stop < i+3 ∧ i+3 ≤ r.stop ∧ CanSeedCenter xs i = true then
    (l.centers.getLast?.any (fun z => decide (i < z.stop))) ||
    (r.centers.head?.any (fun z => decide (z.start < i+3)))
  else true

def seam (l r : Finished xs) : Bool :=
  slot l r (l.stop-2) && slot l r (l.stop-1)

theorem slot_iff (l r : Finished xs) (adj : l.stop = r.first) (i : Nat) :
    slot l r i = true ↔
      (l.first ≤ i → i < l.stop → l.stop < i+3 → i+3 ≤ r.stop → CanSeedCenter xs i = true →
      Had (l.centers ++ r.centers) i = true) := by
  unfold slot
  split
  · rename_i cond
    obtain ⟨a,b,c,d,e⟩ := cond
    simp only [a,b,c,d,e,true_implies,covered,near_iff l r adj i b c]
    cases l.centers.getLast? <;> cases r.centers.head? <;> simp
  · rename_i n
    exact ⟨fun _ a b c d e => False.elim (n ⟨a,b,c,d,e⟩),fun _ => rfl⟩

theorem accounted_of_seam (l r : Finished xs) (adj : l.stop = r.first) (ok : seam l r = true)
    (i : Nat) (lo : l.first ≤ i) (hi : i+3 ≤ r.stop) (s : CanSeedCenter xs i = true) :
    Had (l.centers ++ r.centers) i = true := by
  by_cases left : i+3 ≤ l.stop
  · have h := l.accounted i (List.mem_range.mpr (by omega)) lo left s
    simp only [Had,List.any_append,h,Bool.true_or] 
  by_cases right : r.first ≤ i
  · have h := r.accounted i (List.mem_range.mpr (by omega)) right hi s
    simp only [Had,List.any_append,h,Bool.or_true]
  have hc : i = l.stop - 2 ∨ i = l.stop - 1 := by omega
  have a := Bool.and_eq_true_iff.mp ok
  rcases hc with h | h
  · exact (slot_iff l r adj i).mp (h ▸ a.1) lo (by omega) (by omega) hi s
  · exact (slot_iff l r adj i).mp (h ▸ a.2) lo (by omega) (by omega) hi s

/-- 保留两本账原来的每个枢、原顺序及两端。 -/
def glue (l r : Finished xs) (adj : l.stop = r.first) (ok : seam l r = true) : Finished xs where
  first := l.first
  stop := r.stop
  centers := l.centers ++ r.centers
  bounded := ⟨by have := l.bounded.1; have := r.bounded.1; omega,r.bounded.2⟩
  inside := by
    intro z hm
    rcases List.mem_append.mp hm with a | b
    · obtain ⟨h1,h2,h3⟩ := l.inside z a
      exact ⟨h1,by have := r.bounded.1; omega,h3⟩
    · obtain ⟨h1,h2,h3⟩ := r.inside z b
      exact ⟨by have := l.bounded.1; omega,h2,h3⟩
  ordered := List.pairwise_append.mpr ⟨l.ordered,r.ordered,fun z hz w hw =>
    le_trans (l.inside z hz).2.1 (adj ▸ (r.inside w hw).1)⟩
  accounted := fun i _ lo hi seed => accounted_of_seam l r adj ok i lo hi seed

theorem exact_seam (l r : Finished xs) (adj : l.stop = r.first) :
    (∃ p : Finished xs, Matches p l r) ↔ seam l r = true := by
  constructor
  · rintro ⟨p,hl,hr,hc⟩
    have every (i : Nat) : slot l r i = true := by
      apply (slot_iff l r adj i).2
      intro a _ _ d e
      rw [← hc]
      exact p.accounted i (List.mem_range.mpr (by omega)) (by omega) (by omega) e
    exact Bool.and_eq_true_iff.mpr ⟨every _,every _⟩
  · intro ok; exact ⟨glue l r adj ok,rfl,rfl,rfl⟩

def kind : Dir → TrendKind | .up => .uptrend | .down => .downtrend
def gap (d : Dir) (a b : Center P) : Prop :=
  match d with
  | .up => gapUp a.zZone.hull b.zZone.hull
  | .down => gapDown a.zZone.hull b.zZone.hull
instance (d : Dir) (a b : Center P) : Decidable (gap d a b) := by
  cases d <;> unfold gap <;> infer_instance

private theorem dir_iff (d : Dir) (b : Finished xs) :
    classifyTrend b = some (kind d) ↔ 2 ≤ b.centers.length ∧ b.centers.IsChain (gap d) := by
  cases d
  · exact classifyTrend_eq_uptrend_iff _
  · exact classifyTrend_eq_downtrend_iff _

theorem chain_iff (d : Dir) (b : Finished xs) :
    b.centers.IsChain (gap d) ↔ b.centers.length ≤ 1 ∨ classifyTrend b = some (kind d) := by
  rw [dir_iff]
  constructor
  · intro h; by_cases hh : b.centers.length ≤ 1
    · exact Or.inl hh
    · exact Or.inr ⟨by omega,h⟩
  · rintro (h | h)
    · cases e : b.centers with
      | nil => simp
      | cons a tail =>
        cases tail with
        | nil => simp
        | cons b cs => simp [e] at h
    · exact h.2

/-- 合账方向的充要条件：原块内部沿该方向（零/单枢免验），以及唯一的新增相邻外缘比较。 -/
theorem direction_join (d : Dir) (p l r : Finished xs) (h : Matches p l r) :
    classifyTrend p = some (kind d) ↔
      2 ≤ l.centers.length + r.centers.length ∧
      (l.centers.length ≤ 1 ∨ classifyTrend l = some (kind d)) ∧
      (r.centers.length ≤ 1 ∨ classifyTrend r = some (kind d)) ∧
      ∀ x ∈ l.centers.getLast?, ∀ y ∈ r.centers.head?, gap d x y := by
  rw [dir_iff,h.2.2,List.length_append,List.isChain_append,chain_iff,chain_iff]

theorem consolidation_join (p l r : Finished xs) (h : Matches p l r) :
    classifyTrend p = some .consolidation ↔ l.centers.length + r.centers.length = 1 := by
  rw [classifyTrend_eq_consolidation_iff]; simp [IsConsolidation,h.2.2]

/-- 返回可下游使用的真实 Finished。本函数不把合法但无法分类的账丢成 none。 -/
def glue? (l r : Finished xs) : Option (Finished xs) :=
  if adj : l.stop = r.first then
    if ok : seam l r = true then some (glue l r adj ok) else none
  else none

/-- 切分保留原账：左侧见证种子若仅与右账相交，将违反“右枢始于缝右”及半开相交。 -/
def splitLeft (p : Finished xs) (c : Nat) (as bs : List (Center P)) (e : p.centers = as ++ bs)
    (low : p.first < c) (high : c < p.stop)
    (la : ∀ z ∈ as, z.stop ≤ c) (rb : ∀ z ∈ bs, c ≤ z.start) : Finished xs where
  first := p.first
  stop := c
  centers := as
  bounded := ⟨low,le_trans (Nat.le_of_lt high) p.bounded.2⟩
  inside := by
    intro z hz
    obtain ⟨lo,_,cv⟩ := p.inside z (e ▸ List.mem_append_left _ hz)
    exact ⟨lo,la z hz,cv⟩
  ordered := (List.pairwise_append.mp (e ▸ p.ordered)).1
  accounted := by
    intro i _ lo hi seed
    have h := p.accounted i (List.mem_range.mpr (by omega)) lo (by omega) seed
    rw [e] at h
    obtain ⟨z,hz,k⟩ := covered.mp h
    rcases List.mem_append.mp hz with hz | hz
    · exact covered.mpr ⟨z,hz,k⟩
    · have := rb z hz; exact False.elim (by have := k.2; omega)

def splitRight (p : Finished xs) (c : Nat) (as bs : List (Center P)) (e : p.centers = as ++ bs)
    (low : p.first < c) (high : c < p.stop)
    (la : ∀ z ∈ as, z.stop ≤ c) (rb : ∀ z ∈ bs, c ≤ z.start) : Finished xs where
  first := c
  stop := p.stop
  centers := bs
  bounded := ⟨high,p.bounded.2⟩
  inside := by
    intro z hz
    obtain ⟨_,hi,cv⟩ := p.inside z (e ▸ List.mem_append_right _ hz)
    exact ⟨rb z hz,hi,cv⟩
  ordered := (List.pairwise_append.mp (e ▸ p.ordered)).2.1
  accounted := by
    intro i hi lo h3 seed
    have h := p.accounted i hi (by omega) h3 seed
    rw [e] at h
    obtain ⟨z,hz,k⟩ := covered.mp h
    rcases List.mem_append.mp hz with hz | hz
    · have := la z hz; exact False.elim (by have := k.1; omega)
    · exact covered.mpr ⟨z,hz,k⟩

/-- 指定原账的前后两列及缝时，能原样拆为两个 Finished 的充要条件。 -/
theorem exact_split (p : Finished xs) (c : Nat) (as bs : List (Center P)) (e : p.centers = as ++ bs) :
    (∃ l r : Finished xs, sameData l p.first c as ∧ sameData r c p.stop bs) ↔
    p.first < c ∧ c < p.stop ∧ (∀ z ∈ as, z.stop ≤ c) ∧ (∀ z ∈ bs, c ≤ z.start) := by
  constructor
  · rintro ⟨l,r,⟨hl,ht,ha⟩,⟨hr,he,hb⟩⟩
    refine ⟨by have := l.bounded.1; omega, by have := r.bounded.1; omega, ?_, ?_⟩
    · intro z hz; simpa [ht] using (l.inside z (ha ▸ hz)).2.1
    · intro z hz; simpa [hr] using (r.inside z (hb ▸ hz)).1
  · rintro ⟨lo,hi,la,rb⟩
    exact ⟨splitLeft p c as bs e lo hi la rb,splitRight p c as bs e lo hi la rb,
      ⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩

/-- 父趋势沿合法的原账界拆开时，每一非空子账都仍是同向趋势或盘整。
    空账没有类型，不能从父块趋势推出两个子块都是趋势。 -/
theorem split_trend (d : Dir) (p l r : Finished xs) (h : Matches p l r)
    (hp : classifyTrend p = some (kind d)) :
    ∀ b ∈ [l,r], b.centers ≠ [] →
    classifyTrend b = some .consolidation ∨ classifyTrend b = some (kind d) := by
  obtain ⟨_,hl,hr,_⟩ := (direction_join d p l r h).mp hp
  intro b hb ne
  have a : b.centers.length ≤ 1 ∨ classifyTrend b = some (kind d) := by
    simp at hb; rcases hb with rfl|rfl
    · exact hl
    · exact hr
  rcases a with a|a
  · left; apply (classifyTrend_eq_consolidation_iff b).2
    change b.centers.length = 1
    have nz := List.length_pos_iff.mpr ne
    omega
  · exact Or.inr a

/-- 时间不交保证分割的两项全称只须检查紧邻的左末、右首；等于端点允许分割。 -/
theorem cutFence (p : Finished xs) (c : Nat) (as bs : List (Center P)) (e : p.centers = as ++ bs) :
    ((∀ z ∈ as, z.stop ≤ c) ∧ (∀ z ∈ bs, c ≤ z.start)) ↔
    ((∀ z ∈ as.getLast?, z.stop ≤ c) ∧ (∀ z ∈ bs.head?, c ≤ z.start)) := by
  constructor
  · rintro ⟨hl,hr⟩; constructor
    · intro z hz; obtain ⟨t,ht⟩ := List.getLast?_eq_some_iff.mp hz; exact hl z (by simp [ht])
    · intro z hz; obtain ⟨t,ht⟩ := List.head?_eq_some_iff.mp hz; exact hr z (by simp [ht])
  · rintro ⟨hl,hr⟩
    have ord := List.pairwise_append.mp (e ▸ p.ordered)
    constructor
    · intro z hz
      cases hh : as.getLast? with
      | none => simp [List.getLast?_eq_none_iff.mp hh] at hz
      | some a =>
        have bound := hl a hh
        obtain ⟨ts,he⟩ := List.getLast?_eq_some_iff.mp hh
        have ho := ord.1
        rw [he,List.pairwise_append] at ho
        rw [he,List.mem_append] at hz
        rcases hz with hz|hz
        · have hh := ho.2.2 z hz a (by simp)
          exact le_trans hh (le_trans (Nat.le_add_right _ _) bound)
        · have eq : z = a := by simpa using hz
          simpa [eq] using bound
    · intro z hz
      cases hh : bs.head? with
      | none => simp [List.head?_eq_none_iff.mp hh] at hz
      | some a =>
        have bound := hr a hh
        obtain ⟨ts,he⟩ := List.head?_eq_some_iff.mp hh
        have ho := ord.2.1
        rw [he,List.pairwise_cons] at ho
        rw [he,List.mem_cons] at hz
        rcases hz with rfl|hz
        · exact bound
        · exact le_trans bound (le_trans (Nat.le_add_right _ _) (ho.1 z hz))

/-- 按第 n 个枢后分账、以 c 作段切点。不调用成核判定，也不重扫原段。 -/
def split? (p : Finished xs) (c n : Nat) : Option (Finished xs × Finished xs) := Id.run do
  let a := p.centers.take n
  let b := p.centers.drop n
  have e : p.centers = a ++ b := (List.take_append_drop n _).symm
  if h : p.first < c ∧ c < p.stop ∧ (∀ z ∈ a.getLast?, z.stop ≤ c) ∧ (∀ z ∈ b.head?, c ≤ z.start) then
    let f := (cutFence p c a b e).mpr h.2.2
    return some (splitLeft p c a b e h.1 h.2.1 f.1 f.2,splitRight p c a b e h.1 h.2.1 f.1 f.2)
  else return none

theorem split?_iff (p : Finished xs) (c n : Nat) :
    (split? p c n).isSome = true ↔ ∃ l r : Finished xs,
    sameData l p.first c (p.centers.take n) ∧ sameData r c p.stop (p.centers.drop n) := by
  let a := p.centers.take n
  let b := p.centers.drop n
  have e : p.centers = a ++ b := (List.take_append_drop n _).symm
  rw [exact_split p c a b e]
  change _ ↔ p.first < c ∧ c < p.stop ∧ ((∀ z ∈ a, z.stop ≤ c) ∧ (∀ z ∈ b, c ≤ z.start))
  rw [cutFence p c a b e]
  unfold split?
  dsimp only
  split
  · rename_i h
    exact ⟨fun _ => h,fun _ => rfl⟩
  · rename_i h
    exact ⟨fun no => by contradiction,fun yes => False.elim (h yes)⟩

private theorem center_three (z : Center P) : z.start + 3 ≤ z.stop := by
  simp [Center.stop,Center.cover]

/-- 两边均有枢而仅因漏掉跨缝三段不能拼账，整段至少长九段。 -/
theorem nine_of_missed (l r : Finished xs) (adj : l.stop = r.first)
    (cl : l.centers ≠ []) (cr : r.centers ≠ []) (miss : seam l r = false) :
    l.first+9 ≤ r.stop := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ cl
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ cr
  by_contra brief
  have cross (i : Nat) : slot l r i = true := by
    apply (slot_iff l r adj i).2
    intro _ a b _ _
    apply covered.mpr
    have xl := l.inside x hx
    have yr := r.inside y hy
    have dx := center_three x
    have dy := center_three y
    by_cases t : i < x.stop
    · exact ⟨x,List.mem_append_left _ hx,t,by omega⟩
    · exact ⟨y,List.mem_append_right _ hy,by omega,by omega⟩
  have ok : seam l r = true := Bool.and_eq_true_iff.mpr ⟨cross _,cross _⟩
  simp [ok] at miss
/-- 两侧均已有类型时，用两枚类型与两端枢预测父账形态，不再扫描原账。 -/
def fit (d : Dir) (u v : TrendKind) (x y : Center P) : Prop :=
  (u = .consolidation ∨ u = kind d) ∧ (v = .consolidation ∨ v = kind d) ∧ gap d x y

instance (d : Dir) (u v : TrendKind) (x y : Center P) : Decidable (fit d u v x y) := by
  unfold fit; infer_instance

def cachedKind (u v : TrendKind) (x y : Center P) : Option TrendKind :=
  if fit .up u v x y then some .uptrend
  else if fit .down u v x y then some .downtrend
  else none

private theorem one_iff (b : Finished xs) {u : TrendKind} (hu : classifyTrend b = some u)
    (ne : b.centers ≠ []) : b.centers.length ≤ 1 ↔ u = .consolidation := by
  have pos := List.length_pos_iff.mpr ne
  constructor
  · intro h
    have con := (classifyTrend_eq_consolidation_iff b).mpr (by change b.centers.length = 1; omega)
    exact Option.some.inj (hu.symm.trans con)
  · rintro rfl
    exact Nat.le_of_eq ((classifyTrend_eq_consolidation_iff b).mp hu)

theorem cachedKind_correct (p l r : Finished xs) (hm : Matches p l r) {u v : TrendKind}
    (hl : classifyTrend l = some u) (hr : classifyTrend r = some v) {x y : Center P}
    (hx : l.centers.getLast? = some x) (hy : r.centers.head? = some y) :
    classifyTrend p = cachedKind u v x y := by
  have nl : l.centers ≠ [] := by intro e; simp [e] at hx
  have nr : r.centers ≠ [] := by intro e; simp [e] at hy
  have size : 2 ≤ l.centers.length + r.centers.length := by
    have := List.length_pos_iff.mpr nl; have := List.length_pos_iff.mpr nr; omega
  have test (d : Dir) : classifyTrend p = some (kind d) ↔ fit d u v x y := by
    rw [direction_join d p l r hm,one_iff l hl nl,one_iff r hr nr,hl,hr,hx,hy]
    simp [size,fit]
  unfold cachedKind
  split
  · rename_i hu; exact (test .up).2 hu
  split
  · rename_i hd; exact (test .down).2 hd
  rename_i hu hd
  cases h : classifyTrend p with
  | none => rfl
  | some k =>
    cases k with
    | uptrend => exact False.elim (hu ((test .up).1 h))
    | downtrend => exact False.elim (hd ((test .down).1 h))
    | consolidation =>
      have one := (consolidation_join p l r hm).1 h
      omega

theorem glue?_some_iff (l r : Finished xs) :
    (glue? l r).isSome = true ↔ l.stop = r.first ∧ ∃ p : Finished xs, Matches p l r := by
  unfold glue?
  split
  · rename_i adj
    rw [exact_seam l r adj]
    split
    · rename_i h; exact ⟨fun _ => ⟨adj,h⟩,fun _ => rfl⟩
    · rename_i h; exact ⟨fun a => by contradiction,fun a => False.elim (h a.2)⟩
  · rename_i h; exact ⟨fun a => by contradiction,fun a => False.elim (h a.1)⟩

#print axioms cachedKind_correct
#print axioms glue?_some_iff
#print axioms exact_seam
#print axioms direction_join
#print axioms split?_iff
#print axioms split_trend
#print axioms nine_of_missed
end R2.TypedGlue
