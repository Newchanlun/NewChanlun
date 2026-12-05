import ChanExplore.ComboVariants
import ChanExplore.ComboStable
import ChanExplore.ComboWellFormed

namespace FM33.Combo.Variants.Agree

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open FM33 (elem links geometry near far)
open FM33.Absorb (Cut Row Win sizes cutAt openRow splice? dir_next other_dir)
open FM33.Absorb.B (sweep edit reduceB shift rowAt splice_ends sweep_bound)
open FM33.Combo (observeBreakFractal81 breakPure81 atTime81 winner81 walkB81 traceB81)
open FM33.Combo.Variants
open FM33.Combo.Stable (observeBreakFractal81_noGap_eq)
open FM33.Combo.WellFormed (cutAt_bounds)
variable {P : Type _} [LinearOrder P]

/-!
# 组合候选与三处变体（D1 / D2 / D3）的一致域定理

每处变体给出：
1. 局部算子层面尽量贴近充要的一致定理（其中 D3 的 `sweep_eq_sweep1_iff` 为精确充要）；
2. 提升至整条线段轨迹 `traceDᵢ pens start = traceB81 pens start` 的充分条件定理；
3. 纯原始输入层面的短链下界推论（D1 与 D3 为 `≤ 9` 笔恒等，D2 为 `≤ 7` 笔恒等），
   与枚举找到的最短分歧见证精确吻合。
-/

/-! ## 零、通用轨迹提升引理 -/

def LocalBrkAgree (brk₁ brk₂ : Dir → List (Pen P) → List (Pen P) → Option SegTermKind)
    (ps : List (Pen P)) : Prop :=
  ∀ pre ∈ ps.inits, ∀ a, pre.head? = some a → ∀ n ∈ sizes pre.length,
    brk₁ a.dir (pre.take n) (pre.drop n) = brk₂ a.dir (pre.take n) (pre.drop n)

private theorem findSome?_congr {α β : Type _} {xs : List α} {f g : α → Option β}
    (h : ∀ x ∈ xs, f x = g x) : xs.findSome? f = xs.findSome? g := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.findSome?_cons, h a List.mem_cons_self]
    cases g a with
    | none => exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    | some b => rfl

theorem atTimeWith_congr_mem {brk₁ brk₂ : Dir → List (Pen P) → List (Pen P) → Option SegTermKind}
    (i carry : Nat) (ps : List (Pen P))
    (h : ∀ a, ps.head? = some a → ∀ n ∈ sizes ps.length,
      brk₁ a.dir (ps.take n) (ps.drop n) = brk₂ a.dir (ps.take n) (ps.drop n)) :
    atTimeWith brk₁ i carry ps = atTimeWith brk₂ i carry ps := by
  unfold atTimeWith
  cases hh : ps.head? with
  | none => rfl
  | some a =>
    simp only [Bind.bind, Option.bind_some]
    apply findSome?_congr
    intro n hn
    rw [h a hh n hn]

theorem winnerWith_congr {brk₁ brk₂ : Dir → List (Pen P) → List (Pen P) → Option SegTermKind}
    (ps : List (Pen P)) (h : LocalBrkAgree brk₁ brk₂ ps) :
    winnerWith brk₁ 0 0 ps = winnerWith brk₂ 0 0 ps := by
  unfold winnerWith
  apply findSome?_congr
  intro pre hpre
  exact atTimeWith_congr_mem 0 0 pre (h pre hpre)

def TraceBrkAgree (brk₁ brk₂ : Dir → List (Pen P) → List (Pen P) → Option SegTermKind)
    (red : Cut P → Option SegTermKind → Nat → List (Pen P) → List (Pen P) × Nat)
    (ps : List (Pen P)) : Nat → Prop
  | 0 => True
  | f + 1 =>
    LocalBrkAgree brk₁ brk₂ ps ∧
    match winnerWith brk₁ 0 0 ps with
    | none => True
    | some w =>
      let k := w.row.confirmIdx.getD 0
      TraceBrkAgree brk₁ brk₂ red (red w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))).1 f

theorem walkBWith_congr_brk
    {brk₁ brk₂ : Dir → List (Pen P) → List (Pen P) → Option SegTermKind}
    {red : Cut P → Option SegTermKind → Nat → List (Pen P) → List (Pen P) × Nat}
    (pos : Nat → Nat) (ps : List (Pen P)) (fuel : Nat)
    (h : TraceBrkAgree brk₁ brk₂ red ps fuel) :
    walkBWith brk₁ red pos ps fuel = walkBWith brk₂ red pos ps fuel := by
  induction fuel generalizing pos ps with
  | zero => rfl
  | succ f ih =>
    obtain ⟨hloc, hrest⟩ := h
    have hw := winnerWith_congr ps hloc
    simp only [walkBWith, hw]
    cases hwin : winnerWith brk₂ 0 0 ps with
    | none => rfl
    | some w =>
      rw [hwin] at hw
      rw [hw] at hrest
      dsimp only at hrest ⊢
      congr 1
      exact ih _ _ hrest

def TraceRedAgree (brk : Dir → List (Pen P) → List (Pen P) → Option SegTermKind)
    (red₁ red₂ : Cut P → Option SegTermKind → Nat → List (Pen P) → List (Pen P) × Nat)
    (ps : List (Pen P)) : Nat → Prop
  | 0 => True
  | f + 1 =>
    match winnerWith brk 0 0 ps with
    | none => True
    | some w =>
      let k := w.row.confirmIdx.getD 0
      red₁ w.cut w.row.seg.endedBy k (ps.drop (w.size + 1)) =
        red₂ w.cut w.row.seg.endedBy k (ps.drop (w.size + 1)) ∧
      TraceRedAgree brk red₁ red₂ (red₁ w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))).1 f

theorem walkBWith_congr_red
    {brk : Dir → List (Pen P) → List (Pen P) → Option SegTermKind}
    {red₁ red₂ : Cut P → Option SegTermKind → Nat → List (Pen P) → List (Pen P) × Nat}
    (pos : Nat → Nat) (ps : List (Pen P)) (fuel : Nat)
    (h : TraceRedAgree brk red₁ red₂ ps fuel) :
    walkBWith brk red₁ pos ps fuel = walkBWith brk red₂ pos ps fuel := by
  induction fuel generalizing pos ps with
  | zero => rfl
  | succ f ih =>
    simp only [walkBWith]
    cases hwin : winnerWith brk 0 0 ps with
    | none => rfl
    | some w =>
      simp only [TraceRedAgree, hwin] at h
      obtain ⟨heq, hrest⟩ := h
      dsimp only
      rw [heq]
      congr 1
      exact ih _ _ (heq ▸ hrest)

/-! ## 一、D1（分界前特征序列：固定方向带回溯 vs K 线式方向） -/

/-- 沿方向 `d` 的严格单调步：向上为 `strictUp`，向下为 `strictDown`。 -/
def strictStep (d : Dir) (a b : Bar P) : Prop :=
  if d = .up then a.strictUp b else a.strictDown b

private theorem strictStep_not_incl (d : Dir) {a b : Bar P} (h : strictStep d a b) :
    ¬ hasInclusion a b := by
  cases d <;> simp only [strictStep, ite_true, ite_false, reduceCtorEq,
    Bar.strictUp, Bar.strictDown, hasInclusion, Bar.contains] at h ⊢ <;> grind

private theorem strictStep_of_nonincl (d : Dir) {a b : Bar P}
    (hni : ¬ hasInclusion a b)
    (hd : (if a.hi < b.hi then Dir.up else Dir.down) = d) :
    strictStep d a b := by
  cases d <;> simp only [strictStep, hasInclusion, Bar.contains,
    Bar.strictUp, Bar.strictDown] at hni hd ⊢ <;> grind [a.ordered, b.ordered]

private theorem strictStep_merge (d : Dir) {a b c : FeatureElem P}
    (h : strictStep d a.range b.range) :
    strictStep d a.range (mergeFeaturePair d b c).range := by
  cases d <;> simp only [strictStep, mergeFeaturePair, mergePair,
    Bar.strictUp, Bar.strictDown, ite_true, ite_false, reduceCtorEq] at h ⊢ <;> grind

/-- D1 无回溯无反折条件：在 K 线式顺序遍历中，一旦出现逆向非包含步（`flipped = true`），
此后不再出现包含合并。该条件自动涵括：长度 ≤ 2、全程无包含、以及 K 线式结果沿 `d` 严格单调。 -/
def D1SafeLoop (d : Dir) (flipped : Bool) (a : FeatureElem P) : List (FeatureElem P) → Prop
  | [] => True
  | b :: bs =>
    if hasInclusion a.range b.range then
      flipped = false ∧ D1SafeLoop d false (mergeFeaturePair d a b) bs
    else
      let nextDir := if a.range.hi < b.range.hi then Dir.up else Dir.down
      D1SafeLoop d (flipped || decide (nextDir ≠ d)) b bs

def D1SafeSeq (d : Dir) : List (FeatureElem P) → Prop
  | [] => True
  | x :: xs => D1SafeLoop d false x xs

private theorem pushFeature_eq_merge_cons (d : Dir) (a b : FeatureElem P) (rest : List (FeatureElem P))
    (hinc : hasInclusion a.range b.range)
    (hno : ∀ h ∈ rest.head?, ¬ hasInclusion h.range (mergeFeaturePair d a b).range) :
    pushFeature d b (a :: rest) = mergeFeaturePair d a b :: rest := by
  simp only [pushFeature, ite_eq_left hinc]
  change pushFeature d (mergeFeaturePair d a b) rest = _
  cases rest with
  | nil => rfl
  | cons h t =>
    simp only [pushFeature, ite_eq_right (hno h (by simp))]

private theorem std_eq_kline_loop (d : Dir) (dir : Dir) (flipped : Bool)
    (doneRev : List (FeatureElem P)) (a : FeatureElem P) (xs : List (FeatureElem P))
    (hdir : flipped = false → dir = d)
    (hmono : flipped = false → ∀ h ∈ doneRev.head?, strictStep d h.range a.range)
    (hsafe : D1SafeLoop d flipped a xs) :
    (xs.foldl (fun stack e => pushFeature d e stack) (a :: doneRev)).reverse =
      klineFeatureSeq.loop dir doneRev a xs := by
  induction xs generalizing dir flipped doneRev a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons, klineFeatureSeq.loop]
    simp only [D1SafeLoop] at hsafe
    by_cases hinc : hasInclusion a.range b.range
    · rw [ite_eq_left hinc] at hsafe ⊢
      obtain ⟨hfl, hsafe'⟩ := hsafe
      have hdir_eq : dir = d := hdir hfl
      subst hdir_eq
      have hno : ∀ h ∈ doneRev.head?, ¬ hasInclusion h.range (mergeFeaturePair dir a b).range := by
        intro h hh
        exact strictStep_not_incl dir (strictStep_merge dir (hmono hfl h hh))
      rw [pushFeature_eq_merge_cons dir a b doneRev hinc hno]
      apply ih dir false doneRev (mergeFeaturePair dir a b) (fun _ => rfl)
      · intro _ h hh
        exact strictStep_merge dir (hmono hfl h hh)
      · exact hsafe'
    · rw [ite_eq_right hinc] at hsafe ⊢
      have hpush : pushFeature d b (a :: doneRev) = b :: a :: doneRev := by
        simp [pushFeature, hinc]
      rw [hpush]
      set nextDir := if a.range.hi < b.range.hi then Dir.up else Dir.down
      apply ih nextDir (flipped || decide (nextDir ≠ d)) (a :: doneRev) b
      · intro hfl'
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not] at hfl'
        exact hfl'.2
      · intro hfl' h hh
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not] at hfl'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hh
        subst hh
        exact strictStep_of_nonincl d hinc hfl'.2
      · exact hsafe

/-- D1 局部一致定理：满足 `D1SafeSeq d xs`（逆向非包含步之后不再出现包含）时，
固定方向带回溯标准化与 K 线式标准化输出逐元素相等。 -/
theorem stdFeatureSeq_eq_klineFeatureSeq (d : Dir) (xs : List (FeatureElem P))
    (hsafe : D1SafeSeq d xs) :
    stdFeatureSeq d xs = klineFeatureSeq d xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [stdFeatureSeq, klineFeatureSeq, List.foldl_cons, pushFeature]
    exact std_eq_kline_loop d d false [] x xs (fun _ => rfl) (fun _ _ h => by simp at h) hsafe

/-- 推论 1：长度不超过 2 的特征序列恒满足 `D1SafeSeq`。 -/
theorem D1SafeSeq_of_len_le_two (d : Dir) (xs : List (FeatureElem P)) (hlen : xs.length ≤ 2) :
    D1SafeSeq d xs := by
  cases xs with
  | nil => trivial
  | cons a xs =>
    cases xs with
    | nil => trivial
    | cons b xs =>
      cases xs with
      | nil =>
        by_cases hinc : hasInclusion a.range b.range
        · simp [D1SafeSeq, D1SafeLoop, hinc]
        · simp [D1SafeSeq, D1SafeLoop, hinc]
      | cons _ _ => simp at hlen

/-- 推论 2：相邻无包含的特征序列恒满足 `D1SafeSeq`。 -/
theorem D1SafeSeq_of_inclusionFree (d : Dir) (xs : List (FeatureElem P))
    (hfree : xs.IsChain (fun a b => ¬ hasInclusion a.range b.range)) :
    D1SafeSeq d xs := by
  cases xs with
  | nil => trivial
  | cons a xs =>
    suffices ∀ fl, D1SafeLoop d fl a xs from this false
    induction xs generalizing a with
    | nil => intro _; trivial
    | cons b bs ih =>
      intro fl
      obtain ⟨hni, htail⟩ := List.isChain_cons_cons.mp hfree
      simp only [D1SafeLoop, ite_eq_right hni]
      exact ih b htail _

theorem breakPure81_short_after (d : Dir) (before after : List (Pen P)) (h : after.length < 3) :
    breakPure81 d before after = none ∧ breakPure81_D1 d before after = none ∧ breakPure81_D2 d before after = none := by
  cases after with
  | nil => simp [breakPure81, breakPure81_D1, breakPure81_D2]
  | cons a r1 =>
    cases r1 with
    | nil => simp [breakPure81, breakPure81_D1, breakPure81_D2]
    | cons b r2 =>
      cases r2 with
      | nil => simp [breakPure81, breakPure81_D1, breakPure81_D2]
      | cons c rest => simp at h; omega

theorem breakPure81_D1_eq_of_safe (d : Dir) (before after : List (Pen P))
    (hsafe : 3 ≤ after.length → D1SafeSeq d (featureSeq d before)) :
    breakPure81_D1 d before after = breakPure81 d before after := by
  by_cases h3 : 3 ≤ after.length
  · unfold breakPure81_D1 breakPure81
    rw [← stdFeatureSeq_eq_klineFeatureSeq d (featureSeq d before) (hsafe h3)]
    congr 1
  · obtain ⟨h0, h1, _⟩ := breakPure81_short_after d before after (by omega)
    rw [h0, h1]

/-- D1 轨迹一致条件：沿组合候选轨迹的每一步有效候选块（余尾 ≥ 3 笔），其分界前特征序列均满足 `D1SafeSeq`。 -/
def D1SafeTrace (ps : List (Pen P)) : Nat → Prop
  | 0 => True
  | f + 1 =>
    (∀ pre ∈ ps.inits, ∀ a, pre.head? = some a → ∀ n ∈ sizes pre.length,
      3 ≤ (pre.drop n).length → D1SafeSeq a.dir (featureSeq a.dir (pre.take n))) ∧
    match winner81 0 0 ps with
    | none => True
    | some w =>
      let k := w.row.confirmIdx.getD 0
      D1SafeTrace (reduceB w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))).1 f

theorem traceD1_eq_combo (pens : List (Pen P)) (start : Nat)
    (hsafe : D1SafeTrace (pens.drop start) (pens.drop start).length) :
    traceD1 pens start = traceB81 pens start := by
  rw [← traceBWith_combo]
  unfold traceD1 traceBWith
  apply walkBWith_congr_brk
  suffices ∀ (fuel : Nat) (ps : List (Pen P)), D1SafeTrace ps fuel →
      TraceBrkAgree breakPure81_D1 breakPure81 reduceB ps fuel from
    this (pens.drop start).length (pens.drop start) hsafe
  intro fuel
  induction fuel with
  | zero => intro _ _; trivial
  | succ f ih =>
    intro ps hsafe'
    obtain ⟨hloc, hrest⟩ := hsafe'
    have hagree : LocalBrkAgree breakPure81_D1 breakPure81 ps := by
      intro pre hpre a ha n hn
      exact breakPure81_D1_eq_of_safe a.dir (pre.take n) (pre.drop n) (hloc pre hpre a ha n hn)
    refine ⟨hagree, ?_⟩
    rw [winnerWith_congr ps hagree, winnerWith_combo]
    cases hw : winner81 0 0 ps with
    | none => trivial
    | some w =>
      rw [hw] at hrest
      exact ih _ hrest

/-- 辅助引理：共端链上长度为 `n`（首笔方向为 `d`）的切片内，特征元素数至多 `n / 2`。 -/
private theorem featureSeq_len_le_half (d : Dir) (xs : List (Pen P)) (offset : Nat)
    (ch : xs.IsChain links) (hhead : ∀ a ∈ xs.head?, a.dir = d) :
    (featureSeq d xs offset).length ≤ xs.length / 2 := by
  induction xs using List.twoStepInduction generalizing offset with
  | nil => simp [featureSeq]
  | singleton a =>
    have ha : a.dir = d := hhead a (by simp)
    simp [featureSeq, ha]
  | cons_cons a b bs ih _ =>
    obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp ch
    have ha : a.dir = d := hhead a (by simp)
    have hb : b.dir ≠ d := by rw [← ha]; exact (dir_next hab).symm
    have hbs_head : ∀ c ∈ bs.head?, c.dir = d := by
      cases bs with
      | nil => simp
      | cons c cs =>
        intro x hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        subst hx
        have hbc := (List.isChain_cons_cons.mp htail).1
        exact other_dir (dir_next hbc) hb
    have hrec := ih (offset + 2) htail.tail hbs_head
    have hstep : (featureSeq d (a :: b :: bs) offset).length = (featureSeq d bs (offset + 2)).length + 1 := by
      simp [featureSeq, List.zipIdx_cons, ha, hb, Nat.add_assoc]
    simp only [hstep, List.length_cons]
    omega

/-- 辅助引理：单步 `reduceB` 保持共端链（无需几何前提）。 -/
private theorem reduceB_chain_step (ps : List (Pen P)) (w : Win P)
    (ch : ps.IsChain links) (hw : winner81 0 0 ps = some w) :
    (reduceB w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (ps.drop (w.size + 1))).1.IsChain links := by
  obtain ⟨t, ht_le, hat, _⟩ := (FM33.Stable.inits_clock ps (atTime81 0 0) w).mp hw
  unfold atTime81 at hat
  simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure] at hat
  obtain ⟨a, _, hfind⟩ := hat
  obtain ⟨n, hn_mem, hcand⟩ := List.exists_of_findSome?_eq_some hfind
  simp only [sizes, List.mem_map, List.mem_range] at hn_mem
  obtain ⟨m, _, rfl⟩ := hn_mem
  simp only [Option.bind_eq_some_iff] at hcand
  obtain ⟨r, hbrk, seg, hseg, f, hafter_h, hcut_all⟩ := hcand
  have hseg_end : seg.endedBy = some r := FM33.Absorb.B.segmentOfPens_endedBy 0 (some r) _ seg hseg
  have hbrk_copy := hbrk
  unfold breakPure81 at hbrk_copy
  cases hlast : (stdFeatureSeq a.dir (featureSeq a.dir ((ps.take t).take (3 + 2 * m)))).getLast? with
  | none => simp [hlast] at hbrk_copy
  | some l =>
    rw [hlast] at hbrk_copy
    cases hdrop_t : (ps.take t).drop (3 + 2 * m) with
    | nil => simp [hdrop_t] at hbrk_copy
    | cons f' r1 =>
      rw [hdrop_t] at hafter_h; cases hafter_h
      cases r1 with
      | nil => simp [hdrop_t] at hbrk_copy
      | cons s0 r2 =>
        cases r2 with
        | nil => simp [hdrop_t] at hbrk_copy
        | cons t0 rest =>
          rw [hdrop_t] at hbrk_copy
          dsimp only at hbrk_copy
          by_cases hg1 : (f.dir = a.dir || s0.dir ≠ a.dir || t0.dir = a.dir ||
              !decide (overlapsList f.range [s0.range, t0.range])) = true
          · rw [ite_eq_left hg1] at hbrk_copy; contradiction
          have hf_dir : f.dir ≠ a.dir := by intro heq; apply hg1; simp [heq]
          have hnt_le : (3 + 2 * m) + 3 ≤ t := by
            have : ((ps.take t).drop (3 + 2 * m)).length = rest.length + 3 := by rw [hdrop_t]; simp
            simp [List.length_drop, List.length_take_of_le ht_le] at this; omega
          have hdrop_ps : ps.drop (3 + 2 * m) = f :: ps.drop ((3 + 2 * m) + 1) := by
            have h1 : (ps.drop (3 + 2 * m)).take (t - (3 + 2 * m)) = f :: s0 :: t0 :: rest := by
              simpa [List.drop_take] using hdrop_t
            cases hd : ps.drop (3 + 2 * m) with
            | nil => simp [hd] at h1
            | cons f0 rest0 =>
              rw [hd] at h1
              have hsub : t - (3 + 2 * m) = (t - (3 + 2 * m) - 1) + 1 := by omega
              rw [hsub, List.take_succ_cons] at h1
              have hf0 : f0 = f := (List.cons.inj h1).1
              subst hf0
              have hrest0 : rest0 = ps.drop ((3 + 2 * m) + 1) := by
                have := congrArg List.tail hd
                simpa [List.tail_drop] using this.symm
              rw [hrest0]
          have hch_f : (f :: ps.drop ((3 + 2 * m) + 1)).IsChain links := hdrop_ps ▸ ch.drop (3 + 2 * m)
          by_cases hr_ng : r = .noGap
          · subst hr_ng
            rw [ite_eq_left rfl] at hcut_all
            simp only [Option.bind_eq_some_iff] at hcut_all
            obtain ⟨c, hc, hw_eq⟩ := hcut_all
            cases hw_eq
            have htail_take : ((ps.take t).drop (3 + 2 * m)).tail =
                (ps.drop ((3 + 2 * m) + 1)).take (((ps.take t).drop (3 + 2 * m)).length - 1) := by
              rw [List.tail_drop, List.drop_take]; congr 1
              simp [List.length_drop, List.length_take_of_le ht_le]; omega
            have hc_full := FM33.Absorb.B.cutAt_take_eq a.dir f (ps.drop ((3 + 2 * m) + 1)) _ c (htail_take ▸ hc)
            have hch_app := (FM33.Combo.WellFormed.cutAt_even_chain a.dir f _ _ c hch_f hf_dir hc_full).2
            simp only [Option.getD_some, reduceB, hseg_end, ite_true]
            exact (FM33.Combo.WellFormed.edit_chain _ _ hch_app).1
          · rw [ite_eq_right hr_ng] at hcut_all
            simp only [Option.bind_eq_some_iff] at hcut_all
            obtain ⟨c, hc, hw_eq⟩ := hcut_all
            cases hc; cases hw_eq
            have hne : some r ≠ some .noGap := fun h => hr_ng (Option.some.inj h)
            simp only [Option.getD_some, reduceB, hseg_end, ite_eq_right hne, Cut.apply, List.drop_zero]
            exact hch_f

/-- D1 纯原始输入短链下界推论：任意不超过 9 笔的共端链上，D1 与组合候选完全一致
（因而 D1 任何分歧在共端链上至少需要 10 笔）。 -/
theorem traceD1_eq_combo_short (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hlen : pens.length ≤ 9) :
    traceD1 pens start = traceB81 pens start := by
  apply traceD1_eq_combo
  suffices ∀ (fuel : Nat) (ps : List (Pen P)), ps.length ≤ 9 → ps.IsChain links → D1SafeTrace ps fuel from
    this (pens.drop start).length (pens.drop start) (by simp; omega) (ch.drop start)
  intro fuel
  induction fuel with
  | zero => intro _ _ _; trivial
  | succ f ih =>
    intro ps hps_len hps_ch
    refine ⟨?_, ?_⟩
    · intro pre hpre a ha n hn hdrop3
      obtain ⟨z, hz⟩ := (List.mem_inits _ _).mp hpre
      have hpre_len : pre.length ≤ 9 := by
        have := congrArg List.length hz; simp only [List.length_append] at this; omega
      have hpre_ch : pre.IsChain links := (List.isChain_append.mp (hz ▸ hps_ch)).1
      simp only [sizes, List.mem_map, List.mem_range] at hn
      obtain ⟨m, _, rfl⟩ := hn
      simp only [List.length_drop] at hdrop3
      have h5 : 3 + 2 * m ≤ 5 := by omega
      have htk_ch : (pre.take (3 + 2 * m)).IsChain links := hpre_ch.take _
      have htk_hd : ∀ x ∈ (pre.take (3 + 2 * m)).head?, x.dir = a.dir := by
        cases pre with
        | nil => simp at ha
        | cons p0 ps0 =>
          simp only [List.head?_cons, Option.some.injEq] at ha
          cases ha
          intro x hx
          have hsub : 3 + 2 * m = (2 + 2 * m) + 1 := by omega
          rw [hsub, List.take_succ_cons] at hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
          subst hx; rfl
      apply D1SafeSeq_of_len_le_two
      have hfeat := featureSeq_len_le_half a.dir (pre.take (3 + 2 * m)) 0 htk_ch htk_hd
      have htk_len : (pre.take (3 + 2 * m)).length ≤ 5 := by simp; omega
      omega
    · cases hw : winner81 0 0 ps with
      | none => trivial
      | some w =>
        have hstep := (FM33.Combo.WellFormed.reduceB_len_step ps w hw).2
        have hch' := reduceB_chain_step ps w hps_ch hw
        exact ih _ (by omega) hch'

/-! ## 二、D2（有无缺口按原始首笔判 vs 按并入之后的元素判） -/

/-- 已锁定为第二种情况时，D2 观察器与组合观察器完全相同。 -/
theorem observeBreakFractal81_D2_locked_second (d : Dir) (l : FeatureElem P) (tip base : P)
    (i : Nat) (u v : List (FeatureElem P)) (b : Bool) (xs : List (Pen P)) :
    observeBreakFractal81_D2 d l tip base i u v (some .secondFractal) b xs =
      observeBreakFractal81 d .secondFractal tip base i u v true b xs := by
  induction xs generalizing i u v b with
  | nil => rfl
  | cons p ps ih =>
    simp only [observeBreakFractal81_D2, observeBreakFractal81,
      show decide (SegTermKind.secondFractal = SegTermKind.noGap) = false from rfl,
      Bool.false_and, Bool.false_eq_true, ite_false, Bool.true_or, Bool.true_and]
    by_cases hc : (b || recentFeatureTurn d.flip
        (if p.dir = d then pushFeature d.flip ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ v else v)) = true
    · rw [ite_eq_left hc, ite_eq_left hc]
    · rw [ite_eq_right hc, ite_eq_right hc]
      by_cases ha : advances d tip p.stop.pivot.extreme = true
      · rw [ite_eq_left ha, ite_eq_left ha]
      · rw [ite_eq_right ha, ite_eq_right ha]
        exact ih _ _ _ _

/-- 已锁定为第一种情况时，D2 观察器与组合观察器完全相同。 -/
theorem observeBreakFractal81_D2_locked_noGap (d : Dir) (l : FeatureElem P) (tip base : P)
    (i : Nat) (u v : List (FeatureElem P)) (b : Bool) (xs : List (Pen P)) :
    observeBreakFractal81_D2 d l tip base i u v (some .noGap) b xs =
      observeBreakFractal81 d .noGap tip base i u v true b xs := by
  induction xs generalizing i u v b with
  | nil => rfl
  | cons p ps ih =>
    simp only [observeBreakFractal81_D2, observeBreakFractal81, decide_true, Bool.true_and,
      Bool.true_or, Bool.and_true]
    by_cases ha : advances d tip p.stop.pivot.extreme = true
    · rw [ite_eq_left ha, ite_eq_left ha]
    · rw [ite_eq_right ha, ite_eq_right ha]
      by_cases hrev : p.dir ≠ d
      · simp [hrev]
      · simp only [hrev, decide_false, Bool.false_eq_true, ite_false]
        exact ih _ _ _ _

/-- D2 局部缺口保持条件：沿同侧特征栈演进，在首次形成第一分型右转时，
并入后的中心元素 `m` 与分界前末元素 `l` 的缺口判定与原始首笔一致（`decide (hasFeatureGap l m) = hasGap₀`）。 -/
def D2GapUnchanged (d : Dir) (l : FeatureElem P) (hasGap₀ : Bool) (tip : P) (i : Nat)
    (sameSide : List (FeatureElem P)) : List (Pen P) → Prop
  | [] => True
  | p :: ps =>
    let e : FeatureElem P := ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩
    let u := if p.dir ≠ d then pushFeature d e sameSide else sameSide
    match u.reverse with
    | m :: r :: _ =>
      if (if d = .up then m.range.strictDown r.range else m.range.strictUp r.range) then
        decide (hasFeatureGap l m) = hasGap₀
      else if advances d tip p.stop.pivot.extreme then True
      else D2GapUnchanged d l hasGap₀ tip (i + 1) u ps
    | _ =>
      if advances d tip p.stop.pivot.extreme then True
      else D2GapUnchanged d l hasGap₀ tip (i + 1) u ps

/-- D2 单候选观察器一致定理：满足 `D2GapUnchanged` 时，按并入后判缺口与按原始首笔判缺口逐笔等价。 -/
theorem observeBreakFractal81_D2_eq (d : Dir) (l : FeatureElem P) (hasGap₀ : Bool)
    (tip base : P) (i : Nat) (u v : List (FeatureElem P)) (b : Bool) (xs : List (Pen P))
    (hgap : D2GapUnchanged d l hasGap₀ tip i u xs) :
    observeBreakFractal81_D2 d l tip base i u v none b xs =
      observeBreakFractal81 d (if hasGap₀ then .secondFractal else .noGap) tip base i u v false b xs := by
  induction xs generalizing i u v b with
  | nil => rfl
  | cons p ps ih =>
    simp only [observeBreakFractal81_D2, observeBreakFractal81, Bool.false_or]
    simp only [D2GapUnchanged] at hgap
    set e : FeatureElem P := ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩
    set u' := if p.dir ≠ d then pushFeature d e u else u
    set v' := if p.dir = d then pushFeature d.flip e v else v
    set cnt := b || recentFeatureTurn d.flip v'
    cases hu : u'.reverse with
    | nil =>
      rw [hu] at hgap
      dsimp only at hgap ⊢
      cases hasGap₀
      · simp only [Bool.false_eq_true, ite_false, decide_true, Bool.true_and, Bool.and_false]
        by_cases ha : advances d tip p.stop.pivot.extreme = true
        · rw [ite_eq_left ha, ite_eq_left ha]
        · rw [ite_eq_right ha] at hgap ⊢
          rw [ite_eq_right ha]
          exact ih (i + 1) u' v' cnt hgap
      · simp only [ite_true, show decide (SegTermKind.secondFractal = SegTermKind.noGap) = false from rfl,
          Bool.false_and, Bool.false_eq_true, ite_false]
        by_cases ha : advances d tip p.stop.pivot.extreme = true
        · rw [ite_eq_left ha, ite_eq_left ha]
        · rw [ite_eq_right ha] at hgap ⊢
          rw [ite_eq_right ha]
          exact ih (i + 1) u' v' cnt hgap
    | cons m rest =>
      cases rest with
      | nil =>
        rw [hu] at hgap
        dsimp only at hgap ⊢
        cases hasGap₀
        · simp only [Bool.false_eq_true, ite_false, decide_true, Bool.true_and, Bool.and_false]
          by_cases ha : advances d tip p.stop.pivot.extreme = true
          · rw [ite_eq_left ha, ite_eq_left ha]
          · rw [ite_eq_right ha] at hgap ⊢
            rw [ite_eq_right ha]
            exact ih (i + 1) u' v' cnt hgap
        · simp only [ite_true, show decide (SegTermKind.secondFractal = SegTermKind.noGap) = false from rfl,
            Bool.false_and, Bool.false_eq_true, ite_false]
          by_cases ha : advances d tip p.stop.pivot.extreme = true
          · rw [ite_eq_left ha, ite_eq_left ha]
          · rw [ite_eq_right ha] at hgap ⊢
            rw [ite_eq_right ha]
            exact ih (i + 1) u' v' cnt hgap
      | cons r tail =>
        rw [hu] at hgap
        dsimp only at hgap ⊢
        by_cases hturn : (if d = .up then decide (m.range.strictDown r.range) else decide (m.range.strictUp r.range)) = true
        · have hturn_prop : (if d = .up then m.range.strictDown r.range else m.range.strictUp r.range) := by
            cases d <;> simp_all [Bar.strictDown, Bar.strictUp]
          rw [ite_eq_left hturn_prop] at hgap ⊢
          dsimp only
          have hgap_eq : decide (hasFeatureGap l m) = hasGap₀ := hgap
          cases hasGap₀
          · have hng : ¬ hasFeatureGap l m := by simpa using hgap_eq
            rw [ite_eq_right hng]
            simp only [Bool.false_eq_true, ite_false, decide_true, Bool.true_and, hturn, Bool.and_true]
            by_cases ha : advances d tip p.stop.pivot.extreme = true
            · rw [ite_eq_left ha, ite_eq_left ha]
            · rw [ite_eq_right ha, ite_eq_right ha]
              by_cases hrev : p.dir ≠ d
              · simp [hrev]
              · simp only [hrev, decide_false, Bool.false_eq_true, ite_false]
                exact observeBreakFractal81_D2_locked_noGap d l tip base (i + 1) u' v' cnt ps
          · have hgp : hasFeatureGap l m := by simpa using hgap_eq
            rw [ite_eq_left hgp]
            simp only [ite_true, show decide (SegTermKind.secondFractal = SegTermKind.noGap) = false from rfl,
              Bool.false_and, Bool.false_eq_true, ite_false, hturn, Bool.true_and]
            by_cases hc : cnt = true
            · rw [ite_eq_left hc, ite_eq_left hc]
            · rw [ite_eq_right hc, ite_eq_right hc]
              by_cases ha : advances d tip p.stop.pivot.extreme = true
              · rw [ite_eq_left ha, ite_eq_left ha]
              · rw [ite_eq_right ha, ite_eq_right ha]
                exact observeBreakFractal81_D2_locked_second d l tip base (i + 1) u' v' cnt ps
        · have hturn_not : ¬ (if d = .up then m.range.strictDown r.range else m.range.strictUp r.range) := by
            cases d <;> simp_all
          have hturn_f : (if d = .up then decide (m.range.strictDown r.range) else decide (m.range.strictUp r.range)) = false :=
            Bool.eq_false_iff.mpr hturn
          rw [ite_eq_right hturn_not] at hgap ⊢
          dsimp only
          cases hasGap₀
          · simp only [Bool.false_eq_true, ite_false, decide_true, Bool.true_and, hturn_f, Bool.and_false]
            by_cases ha : advances d tip p.stop.pivot.extreme = true
            · rw [ite_eq_left ha, ite_eq_left ha]
            · rw [ite_eq_right ha] at hgap ⊢
              rw [ite_eq_right ha]
              exact ih (i + 1) u' v' cnt hgap
          · simp only [ite_true, show decide (SegTermKind.secondFractal = SegTermKind.noGap) = false from rfl,
              Bool.false_and, Bool.false_eq_true, ite_false, hturn_f, Bool.false_and]
            by_cases ha : advances d tip p.stop.pivot.extreme = true
            · rw [ite_eq_left ha, ite_eq_left ha]
            · rw [ite_eq_right ha] at hgap ⊢
              rw [ite_eq_right ha]
              exact ih (i + 1) u' v' cnt hgap

/-- D2 局部缺口不变条件：对给定分界前末元素 `l` 与分界后笔列，首次形成右转时缺口判定与原始首笔一致。 -/
def D2NoSpuriousGap (d : Dir) (before after : List (Pen P)) : Prop :=
  match (stdFeatureSeq d (featureSeq d before)).getLast?, after with
  | some l, f :: s :: t :: rest =>
    let m₀ := elem f before.length
    D2GapUnchanged d l (decide (hasFeatureGap l m₀)) f.start.pivot.extreme (before.length + 1) [m₀] (s :: t :: rest)
  | _, _ => True

theorem breakPure81_D2_eq_of_safe (d : Dir) (before after : List (Pen P))
    (hsafe : D2NoSpuriousGap d before after) :
    breakPure81_D2 d before after = breakPure81 d before after := by
  unfold breakPure81_D2 breakPure81
  unfold D2NoSpuriousGap at hsafe
  cases hlast : (stdFeatureSeq d (featureSeq d before)).getLast? with
  | none => rfl
  | some l =>
    rw [hlast] at hsafe
    cases after with
    | nil => rfl
    | cons f r1 =>
      cases r1 with
      | nil => rfl
      | cons s r2 =>
        cases r2 with
        | nil => rfl
        | cons t rest =>
          dsimp only at hsafe ⊢
          by_cases hg1 : (f.dir = d || s.dir ≠ d || t.dir = d ||
              !decide (overlapsList f.range [s.range, t.range])) = true
          · rw [ite_eq_left hg1, ite_eq_left hg1]
          · rw [ite_eq_right hg1, ite_eq_right hg1]
            by_cases hg2 : (!advances d (if d = .up then l.range.hi else l.range.lo) f.start.pivot.extreme) = true
            · rw [ite_eq_left hg2, ite_eq_left hg2]
            · rw [ite_eq_right hg2, ite_eq_right hg2]
              have heq := observeBreakFractal81_D2_eq d l (decide (hasFeatureGap l (elem f before.length)))
                f.start.pivot.extreme f.stop.pivot.extreme (before.length + 1)
                [elem f before.length] [] false (s :: t :: rest) hsafe
              by_cases hgap : hasFeatureGap l (elem f before.length)
              · simpa [hgap] using heq
              · simpa [hgap] using heq

/-- 方向 `d` 下区间单调推移：向上双端不降，向下双端不升。 -/
private def barMono (d : Dir) (a b : Bar P) : Prop :=
  if d = .up then a.lo ≤ b.lo ∧ a.hi ≤ b.hi else b.lo ≤ a.lo ∧ b.hi ≤ a.hi

private theorem barMono_refl (d : Dir) (a : Bar P) : barMono d a a := by
  cases d <;> simp [barMono]

private theorem barMono_merge_left (d : Dir) (a b : FeatureElem P) :
    barMono d a.range (mergeFeaturePair d a b).range := by
  cases d <;> simp [barMono, mergeFeaturePair, mergePair]

private theorem pushFeature_last_mono (d : Dir) (e : FeatureElem P) (st : List (FeatureElem P))
    (m : FeatureElem P) (hm : st.getLast? = some m) :
    ∃ m', (pushFeature d e st).getLast? = some m' ∧ barMono d m.range m'.range := by
  induction st generalizing e with
  | nil => simp at hm
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp at hm; subst hm
      simp only [pushFeature]
      by_cases hinc : hasInclusion a.range e.range
      · rw [ite_eq_left hinc]
        exact ⟨mergeFeaturePair d a e, rfl, barMono_merge_left d a e⟩
      · rw [ite_eq_right hinc]
        exact ⟨a, rfl, barMono_refl d a.range⟩
    | cons b tail =>
      have hm' : (b :: tail).getLast? = some m := by simpa using hm
      simp only [pushFeature]
      by_cases hinc : hasInclusion a.range e.range
      · rw [ite_eq_left hinc]
        exact ih (mergeFeaturePair d a e) hm'
      · rw [ite_eq_right hinc]
        exact ⟨m, by simpa using hm', barMono_refl d m.range⟩

private theorem pushFeature_far_not_adv (d : Dir) (bound : P) (e : FeatureElem P) (st : List (FeatureElem P))
    (he : advances d bound (far d e.range) = false)
    (hst : ∀ x ∈ st, advances d bound (far d x.range) = false) :
    ∀ x ∈ pushFeature d e st, advances d bound (far d x.range) = false := by
  induction st generalizing e with
  | nil =>
    intro x hx; simp [pushFeature] at hx; subst hx; exact he
  | cons a rest ih =>
    simp only [pushFeature]
    by_cases hinc : hasInclusion a.range e.range
    · rw [ite_eq_left hinc]
      apply ih
      · have ha := hst a List.mem_cons_self
        cases d <;> simp [advances, far, mergePair] at ha he ⊢ <;> grind
      · intro x hx; exact hst x (List.mem_cons_of_mem _ hx)
    · rw [ite_eq_right hinc]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact he
      · exact hst x hx'

/-- D2 单向性定理：若原始首笔满足门 2（`advances d (near d l.range) (near d m₀.range) = true`）
且与分界前末元素 `l` 已有缺口（`hasFeatureGap l m₀`），则无论后续发生多少次包含并入，缺口恒不消失。
因此 D2 与组合候选的分歧严格单向，只能由「原无缺口、并入后生出缺口」引发。 -/
theorem D2GapUnchanged_of_hasGap (d : Dir) (l m₀ : FeatureElem P) (tip : P) (i : Nat) (xs : List (Pen P))
    (hgate2 : advances d (near d l.range) (near d m₀.range) = true)
    (hgap : hasFeatureGap l m₀) :
    D2GapUnchanged d l true tip i [m₀] xs := by
  have hfar₀ : advances d (near d l.range) (far d m₀.range) = true := by
    cases d <;>
      simp [advances, near, far, hasFeatureGap, gapUp, gapDown] at hgate2 hgap ⊢ <;>
      grind [l.range.ordered, m₀.range.ordered]
  suffices ∀ (j : Nat) (u : List (FeatureElem P)) (ys : List (Pen P)),
      (∃ m, u.getLast? = some m ∧ advances d (near d l.range) (far d m.range) = true) →
      D2GapUnchanged d l true tip j u ys by
    exact this i [m₀] xs ⟨m₀, rfl, hfar₀⟩
  intro j u ys
  induction ys generalizing j u with
  | nil => intro _; trivial
  | cons p ps ih =>
    rintro ⟨m, hm, hfar⟩
    simp only [D2GapUnchanged]
    set e : FeatureElem P := ⟨p.range, ⟨j, j, Nat.le_refl _⟩⟩
    set u' := if p.dir ≠ d then pushFeature d e u else u
    have ⟨m', hm', hfar'⟩ : ∃ m', u'.getLast? = some m' ∧ advances d (near d l.range) (far d m'.range) = true := by
      by_cases hrev : p.dir ≠ d
      · simp only [u', ite_eq_left hrev]
        obtain ⟨m', hm', hmono⟩ := pushFeature_last_mono d e u m hm
        refine ⟨m', hm', ?_⟩
        cases d <;> simp [barMono, advances, near, far] at hmono hfar ⊢ <;> grind
      · exact ⟨m, by simp only [u', ite_eq_right hrev]; exact hm, hfar⟩
    cases hrev_u : u'.reverse with
    | nil =>
      dsimp only
      by_cases ha : advances d tip p.stop.pivot.extreme = true
      · rw [ite_eq_left ha]; trivial
      · rw [ite_eq_right ha]; exact ih (j + 1) u' ⟨m', hm', hfar'⟩
    | cons m1 rest =>
      cases rest with
      | nil =>
        dsimp only
        by_cases ha : advances d tip p.stop.pivot.extreme = true
        · rw [ite_eq_left ha]; trivial
        · rw [ite_eq_right ha]; exact ih (j + 1) u' ⟨m', hm', hfar'⟩
      | cons r tail =>
        have hm1_eq : m1 = m' := by
          have h1 : u'.reverse.head? = u'.getLast? := List.head?_reverse
          rw [hrev_u, hm'] at h1
          exact Option.some.inj h1
        subst m1
        dsimp only
        by_cases hturn : (if d = .up then Bar.strictDown m'.range r.range else Bar.strictUp m'.range r.range)
        · rw [ite_eq_left hturn]
          have hgp : hasFeatureGap l m' := by
            cases d <;> simp [advances, near, far, hasFeatureGap, gapUp, gapDown] at hfar' ⊢ <;> grind
          simp [hgp]
        · rw [ite_eq_right hturn]
          by_cases ha : advances d tip p.stop.pivot.extreme = true
          · rw [ite_eq_left ha]; trivial
          · rw [ite_eq_right ha]; exact ih (j + 1) u' ⟨m', hm', hfar'⟩

/-- D2 无越界一致定理：若原始首笔满足门 2 且无缺口，且后续所有反向笔的远端
（向上段为低点 `lo`，向下段为高点 `hi`）均未越过 `l` 的近端（向上段 `p.range.lo ≤ l.range.hi`，
向下段 `l.range.lo ≤ p.range.hi`），则并入永不制造假缺口，`D2GapUnchanged` 恒成立。 -/
theorem D2GapUnchanged_of_no_cross (d : Dir) (l m₀ : FeatureElem P) (tip : P) (i : Nat) (xs : List (Pen P))
    (hgate2 : advances d (near d l.range) (near d m₀.range) = true)
    (hng : ¬ hasFeatureGap l m₀)
    (hnocross : ∀ p ∈ xs, p.dir ≠ d → advances d (near d l.range) (far d p.range) = false) :
    D2GapUnchanged d l false tip i [m₀] xs := by
  have hfar₀ : advances d (near d l.range) (far d m₀.range) = false := by
    cases d <;>
      simp [advances, near, far, hasFeatureGap, gapUp, gapDown] at hgate2 hng ⊢ <;>
      grind [l.range.ordered, m₀.range.ordered]
  suffices ∀ (j : Nat) (u : List (FeatureElem P)) (ys : List (Pen P)),
      (∃ m, u.getLast? = some m ∧ advances d (near d l.range) (near d m.range) = true) →
      (∀ x ∈ u, advances d (near d l.range) (far d x.range) = false) →
      (∀ p ∈ ys, p.dir ≠ d → advances d (near d l.range) (far d p.range) = false) →
      D2GapUnchanged d l false tip j u ys by
    exact this i [m₀] xs ⟨m₀, rfl, hgate2⟩ (by simp [hfar₀]) hnocross
  intro j u ys
  induction ys generalizing j u with
  | nil => intro _ _ _; trivial
  | cons p ps ih =>
    rintro ⟨m, hm, hnear⟩ hall hys
    simp only [D2GapUnchanged]
    set e : FeatureElem P := ⟨p.range, ⟨j, j, Nat.le_refl _⟩⟩
    set u' := if p.dir ≠ d then pushFeature d e u else u
    have ⟨m', hm', hnear'⟩ : ∃ m', u'.getLast? = some m' ∧ advances d (near d l.range) (near d m'.range) = true := by
      by_cases hrev : p.dir ≠ d
      · simp only [u', ite_eq_left hrev]
        obtain ⟨m', hm', hmono⟩ := pushFeature_last_mono d e u m hm
        refine ⟨m', hm', ?_⟩
        cases d <;> simp [barMono, advances, near] at hmono hnear ⊢ <;> grind
      · exact ⟨m, by simp only [u', ite_eq_right hrev]; exact hm, hnear⟩
    have hall' : ∀ x ∈ u', advances d (near d l.range) (far d x.range) = false := by
      by_cases hrev : p.dir ≠ d
      · simp only [u', ite_eq_left hrev]
        exact pushFeature_far_not_adv d (near d l.range) e u (hys p List.mem_cons_self hrev) hall
      · simp only [u', ite_eq_right hrev]
        exact hall
    have hps : ∀ q ∈ ps, q.dir ≠ d → advances d (near d l.range) (far d q.range) = false :=
      fun q hq => hys q (List.mem_cons_of_mem _ hq)
    cases hrev_u : u'.reverse with
    | nil =>
      dsimp only
      by_cases ha : advances d tip p.stop.pivot.extreme = true
      · rw [ite_eq_left ha]; trivial
      · rw [ite_eq_right ha]; exact ih (j + 1) u' ⟨m', hm', hnear'⟩ hall' hps
    | cons m1 rest =>
      cases rest with
      | nil =>
        dsimp only
        by_cases ha : advances d tip p.stop.pivot.extreme = true
        · rw [ite_eq_left ha]; trivial
        · rw [ite_eq_right ha]; exact ih (j + 1) u' ⟨m', hm', hnear'⟩ hall' hps
      | cons r tail =>
        have hm1_eq : m1 = m' := by
          have h1 : u'.reverse.head? = u'.getLast? := List.head?_reverse
          rw [hrev_u, hm'] at h1
          exact Option.some.inj h1
        subst m1
        dsimp only
        by_cases hturn : (if d = .up then Bar.strictDown m'.range r.range else Bar.strictUp m'.range r.range)
        · rw [ite_eq_left hturn]
          have hm'_mem : m' ∈ u' := List.mem_of_getLast? hm'
          have hm'_far : advances d (near d l.range) (far d m'.range) = false := hall' m' hm'_mem
          have hng' : ¬ hasFeatureGap l m' := by
            cases d <;>
              simp [advances, near, far, hasFeatureGap, gapUp, gapDown] at hnear' hm'_far ⊢ <;>
              grind [l.range.ordered, m'.range.ordered]
          simp [hng']
        · rw [ite_eq_right hturn]
          by_cases ha : advances d tip p.stop.pivot.extreme = true
          · rw [ite_eq_left ha]; trivial
          · rw [ite_eq_right ha]; exact ih (j + 1) u' ⟨m', hm', hnear'⟩ hall' hps

/-- 若原始首笔之后至多 1 根反向笔（例如 `after.length ≤ 4` 的交替链），则不可能既先并入又后右转，
`D2GapUnchanged` 恒成立。 -/
theorem D2GapUnchanged_of_two_pens (d : Dir) (l m₀ : FeatureElem P) (tip : P) (i : Nat)
    (s t : Pen P) (rest : List (Pen P))
    (hs : s.dir = d) (hrest : ∀ q ∈ rest, q.dir = d) :
    D2GapUnchanged d l (decide (hasFeatureGap l m₀)) tip i [m₀] (s :: t :: rest) := by
  have hsingle : ∀ (m : FeatureElem P) (j : Nat) (qs : List (Pen P)),
      (∀ q ∈ qs, q.dir = d) → D2GapUnchanged d l (decide (hasFeatureGap l m₀)) tip j [m] qs := by
    intro m j qs hqs
    induction qs generalizing j with
    | nil => trivial
    | cons q qs' ihq =>
      have hqd := hqs q (by simp)
      simp only [D2GapUnchanged, hqd, ne_self_iff_false, ite_false, List.reverse_singleton]
      by_cases ha : advances d tip q.stop.pivot.extreme = true
      · rw [ite_eq_left ha]; trivial
      · rw [ite_eq_right ha]; exact ihq (j + 1) (fun x hx => hqs x (by simp [hx]))
  simp only [D2GapUnchanged, hs, ne_self_iff_false, ite_false, List.reverse_singleton]
  by_cases ha1 : advances d tip s.stop.pivot.extreme = true
  · rw [ite_eq_left ha1]; trivial
  · rw [ite_eq_right ha1]
    set et : FeatureElem P := ⟨t.range, ⟨i + 1, i + 1, Nat.le_refl _⟩⟩
    by_cases ht : t.dir ≠ d
    · simp only [ite_eq_left ht, pushFeature]
      by_cases hinc : hasInclusion m₀.range et.range
      · simp only [ite_eq_left hinc, List.reverse_singleton]
        by_cases ha2 : advances d tip t.stop.pivot.extreme = true
        · rw [ite_eq_left ha2]; trivial
        · rw [ite_eq_right ha2]; exact hsingle _ (i + 2) rest hrest
      · have hrev : [et, m₀].reverse = [m₀, et] := rfl
        simp only [ite_eq_right hinc, hrev]
        by_cases hturn : (if d = .up then m₀.range.strictDown et.range else m₀.range.strictUp et.range)
        · rw [ite_eq_left hturn]; trivial
        · rw [ite_eq_right hturn]
          by_cases ha2 : advances d tip t.stop.pivot.extreme = true
          · rw [ite_eq_left ha2]; trivial
          · rw [ite_eq_right ha2]
            suffices ∀ j (qs : List (Pen P)), (∀ q ∈ qs, q.dir = d) →
                D2GapUnchanged d l (decide (hasFeatureGap l m₀)) tip j [et, m₀] qs from this (i + 2) rest hrest
            intro j qs hqs
            induction qs generalizing j with
            | nil => trivial
            | cons q qs' ihq =>
              have hqd := hqs q (by simp)
              simp only [D2GapUnchanged, hqd, ne_self_iff_false, ite_false, hrev, ite_eq_right hturn]
              by_cases ha3 : advances d tip q.stop.pivot.extreme = true
              · rw [ite_eq_left ha3]; trivial
              · rw [ite_eq_right ha3]; exact ihq (j + 1) (fun x hx => hqs x (by simp [hx]))
    · simp only [ite_eq_right ht, List.reverse_singleton]
      by_cases ha2 : advances d tip t.stop.pivot.extreme = true
      · rw [ite_eq_left ha2]; trivial
      · rw [ite_eq_right ha2]; exact hsingle m₀ (i + 2) rest hrest

/-- D2 轨迹一致条件：沿组合候选轨迹每一步候选均满足 `D2NoSpuriousGap`。 -/
def D2SafeTrace (ps : List (Pen P)) : Nat → Prop
  | 0 => True
  | f + 1 =>
    (∀ pre ∈ ps.inits, ∀ a, pre.head? = some a → ∀ n ∈ sizes pre.length,
      D2NoSpuriousGap a.dir (pre.take n) (pre.drop n)) ∧
    match winner81 0 0 ps with
    | none => True
    | some w =>
      let k := w.row.confirmIdx.getD 0
      D2SafeTrace (reduceB w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))).1 f

theorem traceD2_eq_combo (pens : List (Pen P)) (start : Nat)
    (hsafe : D2SafeTrace (pens.drop start) (pens.drop start).length) :
    traceD2 pens start = traceB81 pens start := by
  rw [← traceBWith_combo]
  unfold traceD2 traceBWith
  apply walkBWith_congr_brk
  suffices ∀ (fuel : Nat) (ps : List (Pen P)), D2SafeTrace ps fuel →
      TraceBrkAgree breakPure81_D2 breakPure81 reduceB ps fuel from
    this (pens.drop start).length (pens.drop start) hsafe
  intro fuel
  induction fuel with
  | zero => intro _ _; trivial
  | succ f ih =>
    intro ps hsafe'
    obtain ⟨hloc, hrest⟩ := hsafe'
    have hagree : LocalBrkAgree breakPure81_D2 breakPure81 ps := by
      intro pre hpre a ha n hn
      exact breakPure81_D2_eq_of_safe a.dir (pre.take n) (pre.drop n) (hloc pre hpre a ha n hn)
    refine ⟨hagree, ?_⟩
    rw [winnerWith_congr ps hagree, winnerWith_combo]
    cases hw : winner81 0 0 ps with
    | none => trivial
    | some w =>
      rw [hw] at hrest
      exact ih _ hrest

/-- D2 纯原始输入短链下界推论：任意不超过 7 笔的共端链上，D2 与组合候选完全一致
（因而 D2 任何分歧在共端链上至少需要 8 笔）。 -/
theorem traceD2_eq_combo_short (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hlen : pens.length ≤ 7) :
    traceD2 pens start = traceB81 pens start := by
  apply traceD2_eq_combo
  suffices ∀ (fuel : Nat) (ps : List (Pen P)), ps.length ≤ 7 → ps.IsChain links → D2SafeTrace ps fuel from
    this (pens.drop start).length (pens.drop start) (by simp; omega) (ch.drop start)
  intro fuel
  induction fuel with
  | zero => intro _ _ _; trivial
  | succ f ih =>
    intro ps hps_len hps_ch
    refine ⟨?_, ?_⟩
    · intro pre hpre a ha n hn
      obtain ⟨z, hz⟩ := (List.mem_inits _ _).mp hpre
      have hpre_len : pre.length ≤ 7 := by
        have := congrArg List.length hz; simp only [List.length_append] at this; omega
      have hpre_ch : pre.IsChain links := (List.isChain_append.mp (hz ▸ hps_ch)).1
      simp only [sizes, List.mem_map, List.mem_range] at hn
      obtain ⟨m, _, rfl⟩ := hn
      unfold D2NoSpuriousGap
      cases hlast : (stdFeatureSeq a.dir (featureSeq a.dir (pre.take (3 + 2 * m)))).getLast? with
      | none => trivial
      | some l =>
        cases hd : pre.drop (3 + 2 * m) with
        | nil => trivial
        | cons f0 r1 =>
          cases r1 with
          | nil => trivial
          | cons s0 r2 =>
            cases r2 with
            | nil => trivial
            | cons t0 rest =>
              have hdrop_len : (pre.drop (3 + 2 * m)).length = rest.length + 3 := by rw [hd]; simp
              have hrest_le : rest.length ≤ 1 := by simp [List.length_drop] at hdrop_len; omega
              have hch_after : (f0 :: s0 :: t0 :: rest).IsChain links := hd ▸ hpre_ch.drop (3 + 2 * m)
              have hf0_dir : f0.dir ≠ a.dir := by
                have hparity : ∀ (k : Nat) (xs : List (Pen P)) (p0 q : Pen P),
                    (p0 :: xs).IsChain links → (p0 :: xs)[k]? = some q →
                    (k % 2 = 0 → q.dir = p0.dir) ∧ (k % 2 = 1 → q.dir ≠ p0.dir) := by
                  intro k
                  induction k with
                  | zero => intro xs p0 q _ hq; simp at hq; subst hq; exact ⟨fun _ => rfl, by omega⟩
                  | succ k ihk =>
                    intro xs p0 q hch hq
                    cases xs with
                    | nil => simp at hq
                    | cons p1 xs1 =>
                      obtain ⟨h01, hch1⟩ := List.isChain_cons_cons.mp hch
                      have hrec := ihk xs1 p1 q hch1 (by simpa using hq)
                      have hne01 := dir_next h01
                      refine ⟨fun he => ?_, fun ho => ?_⟩
                      · have hq1 : q.dir ≠ p1.dir := hrec.2 (by omega)
                        cases hqd : q.dir <;> cases hp0d : p0.dir <;> cases hp1d : p1.dir <;> simp_all
                      · rw [hrec.1 (by omega)]; exact hne01.symm
                cases pre with
                | nil => simp at ha
                | cons p0 ps0 =>
                  simp only [List.head?_cons, Option.some.injEq] at ha
                  cases ha
                  have hget : (a :: ps0)[3 + 2 * m]? = some f0 := by
                    have := congrArg List.head? hd
                    simpa [List.head?_drop] using this
                  exact (hparity (3 + 2 * m) ps0 a f0 hpre_ch hget).2 (by omega)
              obtain ⟨hfs, hst⟩ := List.isChain_cons_cons.mp hch_after
              have hs0_dir : s0.dir = a.dir := other_dir (dir_next hfs) hf0_dir
              obtain ⟨hst_l, htrest⟩ := List.isChain_cons_cons.mp hst
              have ht0_dir : t0.dir ≠ a.dir := by rw [← hs0_dir]; exact (dir_next hst_l).symm
              have hrest_dir : ∀ q ∈ rest, q.dir = a.dir := by
                cases rest with
                | nil => simp
                | cons u rest' =>
                  cases rest' with
                  | nil =>
                    intro q hq; simp at hq; subst hq
                    have htu := (List.isChain_cons_cons.mp htrest).1
                    exact other_dir (dir_next htu) ht0_dir
                  | cons _ _ => simp at hrest_le
              exact D2GapUnchanged_of_two_pens a.dir l (elem f0 (pre.take (3 + 2 * m)).length)
                f0.start.pivot.extreme ((pre.take (3 + 2 * m)).length + 1) s0 t0 rest hs0_dir hrest_dir
    · cases hw : winner81 0 0 ps with
      | none => trivial
      | some w =>
        have hstep := (FM33.Combo.WellFormed.reduceB_len_step ps w hw).2
        have hch' := reduceB_chain_step ps w hps_ch hw
        exact ih _ (by omega) hch'

/-! ## 三、D3（确认笔并入范围：连续并入 `sweep` vs 只并紧邻一根 `sweep1`） -/

/-- `sweep` 与 `sweep1` 相等的精确充要条件：不会发生连续两次同向包含并入。 -/
theorem sweep_eq_sweep1_iff (a : Pen P) (xs : List (Pen P)) :
    sweep a xs = sweep1 a xs ↔
      match xs with
      | _ :: b :: _ :: c :: _ =>
        a.range.contains b.range →
          match splice? a b with
          | some g => g.range.contains c.range → splice? g c = none
          | none => True
      | _ => True := by
  cases xs with
  | nil => simp [sweep, sweep1]
  | cons x xs1 =>
    cases xs1 with
    | nil => simp [sweep, sweep1]
    | cons b xs2 =>
      cases xs2 with
      | nil =>
        simp only [sweep, sweep1]
        split_ifs
        · cases splice? a b <;> simp
        · simp
      | cons y xs3 =>
        cases xs3 with
        | nil =>
          simp only [sweep, sweep1]
          split_ifs
          · cases splice? a b <;> simp
          · simp
        | cons c rest =>
          simp only [sweep, sweep1]
          by_cases hab : a.range.contains b.range
          · simp only [ite_eq_left hab]
            cases hsp1 : splice? a b with
            | none => simp
            | some g =>
              dsimp only
              by_cases hgc : g.range.contains c.range
              · simp only [ite_eq_left hgc]
                cases hsp2 : splice? g c with
                | none => simp
                | some g' =>
                  constructor
                  · intro heq
                    have hex := congrArg Cut.extra heq
                    dsimp only at hex
                    omega
                  · intro h
                    have := h hab hgc
                    contradiction
              · simp [hgc]
          · simp [hab]

/-- 余尾不超过 3 笔时，`sweep` 与 `sweep1` 无条件相等。 -/
theorem sweep_eq_sweep1_of_len_le_three (a : Pen P) (xs : List (Pen P)) (h : xs.length ≤ 3) :
    sweep a xs = sweep1 a xs := by
  rw [sweep_eq_sweep1_iff]
  cases xs with
  | nil => trivial
  | cons _ xs1 =>
    cases xs1 with
    | nil => trivial
    | cons _ xs2 =>
      cases xs2 with
      | nil => trivial
      | cons _ xs3 =>
        cases xs3 with
        | nil => trivial
        | cons _ _ => simp at h

/-- 拼接后的笔区间必被原首笔区间包含（无条件，无需几何或链前提）。 -/
theorem splice_range_contained {a b g : Pen P}
    (inc : a.range.contains b.range) (hsp : splice? a b = some g) :
    a.range.contains g.range := by
  obtain ⟨hs, he⟩ := splice_ends hsp
  simp only [Bar.contains, Pen.range] at inc ⊢
  rw [hs, he]
  grind

/-- 局部无连包条件：若首笔 `a` 不可能同时包住紧邻同向笔 `b` 和再下一同向笔 `c`，则 `sweep a xs = sweep1 a xs`。 -/
theorem sweep_eq_sweep1_of_no_double_contain (a : Pen P) (xs : List (Pen P))
    (h : ∀ x b y c rest, xs = x :: b :: y :: c :: rest →
      a.range.contains b.range → ¬ a.range.contains c.range) :
    sweep a xs = sweep1 a xs := by
  rw [sweep_eq_sweep1_iff]
  cases xs with
  | nil => trivial
  | cons x xs1 =>
    cases xs1 with
    | nil => trivial
    | cons b xs2 =>
      cases xs2 with
      | nil => trivial
      | cons y xs3 =>
        cases xs3 with
        | nil => trivial
        | cons c rest =>
          intro hab
          cases hsp : splice? a b with
          | none => trivial
          | some g =>
            intro hgc
            exfalso
            have hag : a.range.contains g.range := splice_range_contained hab hsp
            have hac : a.range.contains c.range := by
              simp only [Bar.contains] at hag hgc ⊢
              exact ⟨hag.1.trans hgc.1, hgc.2.trans hag.2⟩
            exact h x b y c rest rfl hab hac

private theorem edit_eq_edit1_of_sweep (j : Nat) (ps : List (Pen P))
    (h : ∀ a rest, ps.drop j = a :: rest → sweep a rest = sweep1 a rest) :
    edit j ps = edit1 j ps := by
  induction j generalizing ps with
  | zero =>
    cases ps with
    | nil => rfl
    | cons a as =>
      simp only [edit, edit1, h a as rfl]
  | succ j ih =>
    cases ps with
    | nil => rfl
    | cons a as =>
      simp only [edit, edit1]
      rw [ih as (fun b rest hb => h b rest (by simpa using hb))]

/-- D3 轨迹一致条件：沿组合候选的每一步第一种情况确认，其确认笔均不触发二次连续吞并。 -/
def D3NoDoubleSweepTrace (ps : List (Pen P)) : Nat → Prop
  | 0 => True
  | f + 1 =>
    match winner81 0 0 ps with
    | none => True
    | some w =>
      let k := w.row.confirmIdx.getD 0
      (w.row.seg.endedBy = some .noGap →
        ∀ a rest, (w.cut.apply (ps.drop (w.size + 1))).drop (k - w.cut.extra) = a :: rest →
          sweep a rest = sweep1 a rest) ∧
      D3NoDoubleSweepTrace (reduceB w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))).1 f

theorem traceD3_eq_combo (pens : List (Pen P)) (start : Nat)
    (hsafe : D3NoDoubleSweepTrace (pens.drop start) (pens.drop start).length) :
    traceD3 pens start = traceB81 pens start := by
  rw [← traceBWith_combo]
  unfold traceD3 traceBWith
  apply walkBWith_congr_red
  suffices ∀ (fuel : Nat) (ps : List (Pen P)), D3NoDoubleSweepTrace ps fuel →
      TraceRedAgree breakPure81 reduceB1 reduceB ps fuel from
    this (pens.drop start).length (pens.drop start) hsafe
  intro fuel
  induction fuel with
  | zero => intro _ _; trivial
  | succ f ih =>
    intro ps hsafe'
    simp only [TraceRedAgree, winnerWith_combo]
    simp only [D3NoDoubleSweepTrace] at hsafe'
    cases hw : winner81 0 0 ps with
    | none => trivial
    | some w =>
      rw [hw] at hsafe'
      obtain ⟨hsw, hrest⟩ := hsafe'
      have hred_eq : reduceB1 w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (ps.drop (w.size + 1)) =
          reduceB w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (ps.drop (w.size + 1)) := by
        unfold reduceB1 reduceB
        split_ifs with hng
        · exact (edit_eq_edit1_of_sweep _ _ (hsw hng)).symm
        · rfl
      exact ⟨hred_eq, hred_eq ▸ ih _ hrest⟩

/-- D3 纯原始输入短链下界推论（无链无几何前提）：任意不超过 9 笔的笔列上，
D3 与组合候选输出逐行完全相等（因而 D3 任何差异至少需要 10 笔）。 -/
theorem traceD3_eq_combo_short (pens : List (Pen P)) (start : Nat)
    (hlen : pens.length ≤ 9) :
    traceD3 pens start = traceB81 pens start := by
  apply traceD3_eq_combo
  suffices ∀ (fuel : Nat) (ps : List (Pen P)), ps.length ≤ 9 → D3NoDoubleSweepTrace ps fuel from
    this (pens.drop start).length (pens.drop start) (by simp; omega)
  intro fuel
  induction fuel with
  | zero => intro _ _; trivial
  | succ f ih =>
    intro ps hps_len
    simp only [D3NoDoubleSweepTrace]
    cases hw : winner81 0 0 ps with
    | none => trivial
    | some w =>
      have hstep := (FM33.Combo.WellFormed.reduceB_len_step ps w hw).2
      refine ⟨?_, ih _ (by omega)⟩
      intro hng a rest hdrop
      apply sweep_eq_sweep1_of_len_le_three
      obtain ⟨t, ht_le, hat, _⟩ := (FM33.Stable.inits_clock ps (atTime81 0 0) w).mp hw
      unfold atTime81 at hat
      simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure] at hat
      obtain ⟨a0, _, hfind⟩ := hat
      obtain ⟨n, hn_mem, hcand⟩ := List.exists_of_findSome?_eq_some hfind
      simp only [sizes, List.mem_map, List.mem_range] at hn_mem
      obtain ⟨m, _, rfl⟩ := hn_mem
      simp only [Option.bind_eq_some_iff] at hcand
      obtain ⟨r, hbrk, seg, hseg, f0, _, hcut_all⟩ := hcand
      have hdrop_len_ge3 : 3 ≤ ((ps.take t).drop (3 + 2 * m)).length := by
        unfold breakPure81 at hbrk
        cases hlast : (stdFeatureSeq a0.dir (featureSeq a0.dir ((ps.take t).take (3 + 2 * m)))).getLast? with
        | none => simp [hlast] at hbrk
        | some l =>
          rw [hlast] at hbrk
          cases hd : (ps.take t).drop (3 + 2 * m) with
          | nil => simp [hd] at hbrk
          | cons _ r1 =>
            cases r1 with
            | nil => simp [hd] at hbrk
            | cons _ r2 =>
              cases r2 with
              | nil => simp [hd] at hbrk
              | cons _ _ => simp
      have ⟨hw_size, hw_ci, hce_le⟩ : w.size = 3 + 2 * m ∧
          w.row.confirmIdx = some (((ps.take t).drop (3 + 2 * m)).length - 1) ∧
          w.cut.extra ≤ ((ps.take t).drop (3 + 2 * m)).length - 1 := by
        by_cases hr : r = .noGap
        · subst hr
          rw [ite_eq_left rfl] at hcut_all
          simp only [Option.bind_eq_some_iff] at hcut_all
          obtain ⟨c, hc, hw_eq⟩ := hcut_all
          cases hw_eq
          exact ⟨rfl, rfl, (cutAt_bounds _ _ _ _ _ hc).1⟩
        · rw [ite_eq_right hr] at hcut_all
          simp only [Option.bind_eq_some_iff] at hcut_all
          obtain ⟨c, hc, hw_eq⟩ := hcut_all
          cases hc; cases hw_eq
          exact ⟨rfl, rfl, Nat.zero_le _⟩
      have hlen_rest := congrArg List.length hdrop
      simp only [Cut.apply, List.length_drop, List.length_cons, hw_size, hw_ci, Option.getD_some,
        List.length_take_of_le ht_le] at hlen_rest
      have ht_len : ((ps.take t).drop (3 + 2 * m)).length = t - (3 + 2 * m) := by
        simp [List.length_drop, List.length_take_of_le ht_le]
      rw [ht_len] at hdrop_len_ge3 hce_le
      omega

end FM33.Combo.Variants.Agree
