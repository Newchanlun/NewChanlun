import ExecutableAtoms
import TypedInterval
namespace R2.Directional
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Order
open Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower Chan.Proofs.TrendTypeBasics
open ChanLab.Tower ChanLab.Signal R2.Interval R2.Atomize
universe u
variable {P : Type u} [LinearOrder P]

inductive Mode | directed | oneCenter | split deriving DecidableEq, Repr
structure Choice (xs : List (Seg P)) where
  mode : Mode
  parts : List (Finished xs)

/-- 只读真正粗段的进出价；首段方向不能代替净方向；平端没有趋势目标。 -/
def target (xs : List (Seg P)) (a b : Nat) : Option TrendKind :=
  (BlockRule.coarsen xs a b .firstSegment).bind fun s => s.priceDir?.map fun
    | .up => .uptrend | .down => .downtrend

def sameTrend (xs : List (Seg P)) (a b : Nat) : Option (Finished xs) :=
  (target xs a b).bind (search xs a b)

/-- 本函数接受合法区间；若输入块内无枢而且两次整块搜索都失败，返回 none 而不发布空链。 -/
def choose (pol : CenterPolicy) (xs : List (Seg P)) (a b : Nat) : Option (Choice xs) :=
  if h : a < b ∧ b ≤ xs.length then
    match sameTrend xs a b with
    | some f => some ⟨.directed,[f]⟩
    | none => match search xs a b .consolidation with
      | some f => some ⟨.oneCenter,[f]⟩
      | none =>
        let f := mkFinished pol xs a b h
        if f.centers.isEmpty then none else some ⟨.split,atoms f⟩
  else none

/-- 固定原确认块的右端作输入窗口；因此后续新增行情不会改变旧块证书。 -/
def readBlock (pol : CenterPolicy) (xs : List (Seg P)) (a b : Nat) :=
  choose pol (xs.take b) a b

theorem clip_eq {xs ys : List (Seg P)} (h : xs <+: ys) {b : Nat} (hb : b ≤ xs.length) :
    xs.take b = ys.take b := by
  obtain ⟨tail,rfl⟩ := h
  simp [List.take_append_of_le_length hb]

theorem target_clip (xs : List (Seg P)) (a b : Nat) (hb : b ≤ xs.length) :
    target (xs.take b) a b = target xs a b := by
  have h := coarsen_prefix (List.take_prefix b xs) (i:=a) (j:=b)
    (by simp [List.length_take,hb]) CoarseDirPolicy.firstSegment
  exact congrArg (fun q => q.bind fun s => s.priceDir?.map fun d =>
    match d with | .up => TrendKind.uptrend | .down => .downtrend) h.symm

theorem whole_directed (pol : CenterPolicy) {xs : List (Seg P)} (f : Finished xs)
    {a b : Nat} {k : TrendKind} (ha : f.first=a) (hb : f.stop=b)
    (hg : target xs a b = some k) (hk : classifyTrend f = some k) :
    ∃ g : Finished (xs.take b), readBlock pol xs a b = some ⟨.directed,[g]⟩ ∧
      g.first = a ∧ g.stop = b ∧ classifyTrend g = some k := by
  have endOK : b ≤ xs.length := hb ▸ f.bounded.2
  have valid : a < b ∧ b ≤ (xs.take b).length :=
    ⟨ha ▸ hb ▸ f.bounded.1,by simp [List.length_take,endOK]⟩
  let old := restrictPrefix f b (Nat.le_of_eq hb) endOK
  have eq : classifyTrend old = classifyTrend f := rfl
  have found := (search_iff (xs.take b) a b k).2 ⟨old,ha,hb,eq.trans hk⟩
  obtain ⟨g,hg'⟩ := Option.isSome_iff_exists.mp found
  refine ⟨g,?_,search_sound hg'⟩
  simp [readBlock,choose,valid,sameTrend,target_clip _ _ _ endOK,hg,hg',endOK]

/-- 选择器无缺口：评分所保证的种子足以让兜底可用。每条分支都给真实证书。 -/
def Valid (pol : CenterPolicy) (xs : List (Seg P)) (a b : Nat) (q : Choice xs) : Prop :=
  match q.mode with
  | .directed => ∃ g k, q.parts = [g] ∧ g.first=a ∧ g.stop=b ∧ classifyTrend g=some k ∧ target xs a b=some k
  | .oneCenter => sameTrend xs a b=none ∧ ∃ g, q.parts=[g] ∧ g.first=a ∧ g.stop=b ∧ classifyTrend g=some .consolidation
  | .split => sameTrend xs a b=none ∧ search xs a b .consolidation=none ∧
      Pieces a b (greedyCenters pol xs a b) q.parts

theorem choose_total (pol : CenterPolicy) (xs : List (Seg P)) (a b : Nat)
    (v : a<b ∧ b ≤ xs.length) (seed : ∃ i, a ≤ i ∧ i+3 ≤ b ∧ CanSeedCenter xs i = true) :
    ∃ q, choose pol xs a b = some q ∧ Valid pol xs a b q := by
  unfold choose; rw [dite_eq_left v]
  cases h : sameTrend xs a b with
  | some g =>
    have hbind := h; unfold sameTrend at hbind
    cases hk : target xs a b with
    | none => simp [hk] at hbind
    | some k =>
      simp only [hk,Option.bind_some] at hbind
      obtain ⟨ha,hb,hc⟩ := search_sound hbind
      exact ⟨_,rfl,g,k,rfl,ha,hb,hc,hk⟩
  | none =>
    cases hc : search xs a b .consolidation with
    | some g =>
      obtain ⟨ha,hb,hk⟩ := search_sound hc
      exact ⟨_,rfl,h,g,rfl,ha,hb,hk⟩
    | none =>
      let f := mkFinished pol xs a b v
      obtain ⟨i,lo,hi,yes⟩ := seed
      have ne : f.centers ≠ [] := by
        intro empty
        have ac := f.accounted i (List.mem_range.mpr (by change i<b; omega)) lo hi yes
        simp [empty] at ac
      have ie : f.centers.isEmpty = false := List.isEmpty_eq_false_iff.mpr ne
      refine ⟨⟨.split,atoms f⟩,?_,h,hc,atoms_spec f ne⟩
      change (if f.centers.isEmpty = true then none else _) = _
      simp [ie]
      rfl

theorem ranked_read_total (pol : CenterPolicy) (xs : List (Seg P)) (a b : Nat) {k : Nat} {past : List Nat}
    (hr : ((carryNineRule CarryNineParams.default).rank k xs past a b).isSome = true) :
    ∃ q, readBlock pol xs a b = some q ∧ Valid pol (xs.take b) a b q := by
  obtain ⟨hi,hl⟩ := carryNine_contracts CarryNineParams.default k xs past a b hr
  obtain ⟨_,hs⟩ := carryNine_seeded CarryNineParams.default k xs past a b hr
  obtain ⟨d,hd,hy⟩ := List.any_eq_true.mp hs
  have hl' : b ≤ (xs.take b).length := by simp [List.length_take,hl]
  apply choose_total _ _ _ _ ⟨hi,hl'⟩
  have bound := List.mem_range.mp hd
  refine ⟨a+d,by omega,by omega,?_⟩
  unfold CanSeedCenter at hy ⊢
  rw [List.getElem?_take_of_lt (by omega : a+d<b),List.getElem?_take_of_lt (by omega : a+d+1<b),
    List.getElem?_take_of_lt (by omega : a+d+2<b)]
  exact hy

structure Part where
  first : Nat
  stop : Nat
  centers : List (Nat × Nat)
  tag : Option TrendKind
  deriving DecidableEq

def view {xs : List (Seg P)} (f : Finished xs) : Part :=
  ⟨f.first,f.stop,f.centers.map (fun z => (z.start,z.stop)),classifyTrend f⟩

structure Marked where
  oldFirst : Nat
  oldStop : Nat
  mode : Mode
  parts : List Part
  deriving DecidableEq

def mark (pol : CenterPolicy) (xs : List (Seg P)) (a b : Nat) : Option Marked :=
  (readBlock pol xs a b).map fun q => ⟨a,b,q.mode,q.parts.map view⟩

/-- 强于只保留类型：整个对外结果含旧界、补切、所选全枢坐标、类型逐字相等。 -/
theorem stableMark (pol : CenterPolicy) {xs ys : List (Seg P)} (pre : xs <+: ys) (a b : Nat)
    (bound : b ≤ xs.length) : mark pol xs a b = mark pol ys a b := by
  unfold mark readBlock
  rw [clip_eq pre bound]

end R2.Directional
