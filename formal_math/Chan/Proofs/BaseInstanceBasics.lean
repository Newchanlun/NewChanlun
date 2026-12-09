module

public import Chan.Defs.Base.Instance
public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Level.CarryNine
public import Chan.Proofs.AltBasics
public import Chan.Proofs.CanonicalTowerExistence
public import Chan.Proofs.LivenessBasics
public import Chan.Proxy.Macd

/-!
# M14 四种基底实例的交替输出、接口套用与跨周期 MACD 分离陈述（FM-34，#2709；反例先行修订 r1）

本文件列出 `#2709` 待证清单中主干尚缺的一般陈述（均以 `sorry` 占位）及所需辅助定义，
覆盖四种基底的交替谓词刻画、基底接口字段与级别序、以 `BaseInterface` 为前提的核心定理桥接与四实例套用、
跨基底级别名读数定义，以及主干 `Chan.Proxy.macdSeq` 上的跨周期分离陈述。
-/

namespace Chan.Proofs.BaseInstanceBasics

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level Chan.Defs.Limits
open Chan.Proofs.AltBasics Chan.Proofs.CanonicalTower Chan.Proofs.LivenessBasics
open Chan.Proxy

universe u

@[expose] public section

section Helpers

variable {P : Type u} [LinearOrder P]

/-- 交替序列满足共端折线条件：任意相邻两段的前段折线终点等于后段折线起点。 -/
def IsZigzagAlt (s : AltSeq P) : Prop :=
  ∀ p ∈ s.items.zip s.items.tail, p.1.zigEnd = p.2.zigStart

/-- 交替序列的每一段由 `entry`、`exit` 派生的净价格方向等于所标方向。仅当段来自 `Segment` 时两价是真实首尾价；
`alternateRanges` 产出的段两价是按方向代填的包络两端（见 `Chan.Defs.Alt.Seg` 文档串）。 -/
def HasStrictPriceDir (s : AltSeq P) : Prop :=
  ∀ x ∈ s.items, x.priceDir? = some x.dir

/-- 交替序列的任意相邻两段前段出口价等于后段入口价。对 `alternateRanges` 产出的段，两价是代填的包络两端，
此谓词与 `IsZigzagAlt` 逐项同义。 -/
def HasJoinedEndpoints (s : AltSeq P) : Prop :=
  ∀ p ∈ s.items.zip s.items.tail, p.1.exit = p.2.entry

/-- 以周期倍数 `k` 取每根粗周期 K 线收盘价（第 `k * m + (k - 1)` 个细周期采样点）的粗周期序列。 -/
def coarseClose (k : Nat) (price : Nat → ℚ) : Nat → ℚ :=
  fun m => price (k * m + (k - 1))

/-- 恒为零的细周期价格序列。 -/
def fineZero : Nat → ℚ :=
  fun _ => 0

/-- 在首根粗周期的前 `k - 1` 个细周期取 `1`、其余时刻取 `0` 的细周期价格序列。 -/
def fineLeadPulse (k : Nat) : Nat → ℚ :=
  fun t => if t < k - 1 then 1 else 0

end Helpers

end

section PrivateHelpers

variable {P : Type u} [LinearOrder P]

private theorem alternateRanges_strictPriceDir (d : Dir) (ys : List (Bar P × Span))
    (h : ∀ x ∈ ys, x.1.lo < x.1.hi) :
    HasStrictPriceDir (alternateRanges d ys).1 := by
  induction ys generalizing d with
  | nil =>
    intro x hx
    simp [alternateRanges] at hx
  | cons a rest ih =>
    intro x hx
    have ha : a.1.lo < a.1.hi := h a List.mem_cons_self
    have htail := ih d.flip (fun y hy => h y (List.mem_cons_of_mem a hy))
    simp only [alternateRanges, List.mem_cons] at hx
    rcases hx with rfl | hmem
    · cases d with
      | up => simp [Seg.priceDir?, ha]
      | down =>
        have hnot : ¬ a.1.hi < a.1.lo := not_lt_of_gt ha
        simp [Seg.priceDir?, hnot, ha]
    · exact htail x hmem

private theorem alternateRanges_entry_exit_eq_zig (d : Dir) (ys : List (Bar P × Span)) :
    ∀ x ∈ (alternateRanges d ys).1.items, x.entry = x.zigStart ∧ x.exit = x.zigEnd := by
  induction ys generalizing d with
  | nil =>
    intro x hx
    simp [alternateRanges] at hx
  | cons a rest ih =>
    intro x hx
    simp only [alternateRanges, List.mem_cons] at hx
    rcases hx with rfl | hmem
    · cases d <;> simp [Seg.zigStart, Seg.zigEnd]
    · exact ih d.flip x hmem

private theorem alternateRanges_joined_of_zigzag (d : Dir) (ys : List (Bar P × Span))
    (hzig : IsZigzagAlt (alternateRanges d ys).1) :
    HasJoinedEndpoints (alternateRanges d ys).1 := by
  intro p hp
  have h1 : p.1 ∈ (alternateRanges d ys).1.items := List.of_mem_zip hp |>.1
  have h2 : p.2 ∈ (alternateRanges d ys).1.items :=
    List.mem_of_mem_tail (List.of_mem_zip hp |>.2)
  have he1 := (alternateRanges_entry_exit_eq_zig d ys p.1 h1).2
  have he2 := (alternateRanges_entry_exit_eq_zig d ys p.2 h2).1
  rw [he1, he2]
  exact hzig p hp

private theorem strict_of_rangeStep_some {a b : Bar P} {d : Dir}
    (h : rangeStep a b = some d) :
    min a.lo b.lo < max a.hi b.hi := by
  unfold rangeStep at h
  by_cases hu : a.strictUp b
  · exact lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt a.ordered (lt_of_lt_of_le hu.2 (le_max_right _ _)))
  · rw [ite_eq_right hu] at h
    by_cases hd : a.strictDown b
    · exact lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt b.ordered (lt_of_lt_of_le hd.2 (le_max_left _ _)))
    · rw [ite_eq_right hd] at h
      cases h

private theorem priceRuns_walk_strict (prev current : Bar P × Span) (first dir : Option Dir)
    (doneRev rest : List (Bar P × Span))
    (hprev : current.1.lo ≤ prev.1.lo ∧ prev.1.hi ≤ current.1.hi)
    (hdone : ∀ x ∈ doneRev, x.1.lo < x.1.hi)
    (hfd : first.isSome = true → dir.isSome = true)
    (hcur : dir.isSome = true → current.1.lo < current.1.hi) :
    (priceRuns.walk prev current first dir doneRev rest).1.isSome = true →
      ∀ x ∈ (priceRuns.walk prev current first dir doneRev rest).2, x.1.lo < x.1.hi := by
  induction rest generalizing prev current first dir doneRev with
  | nil =>
    intro hfirst x hx
    simp only [priceRuns.walk, List.mem_cons] at hx ⊢
    rcases hx with rfl | hmem
    · exact hcur (hfd hfirst)
    · exact hdone x hmem
  | cons y ys ih =>
    simp only [priceRuns.walk]
    cases hs : rangeStep prev.1 y.1 with
    | none =>
      apply ih y (hullInterval current.1 [y.1], current.2.join y.2) first dir doneRev
      · exact ⟨min_le_right _ _, le_max_right _ _⟩
      · exact hdone
      · exact hfd
      · intro hdir
        exact lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (hcur hdir) (le_max_left _ _))
    | some d =>
      dsimp only
      have hpy : min prev.1.lo y.1.lo < max prev.1.hi y.1.hi := strict_of_rangeStep_some hs
      have hcy : min current.1.lo y.1.lo < max current.1.hi y.1.hi :=
        lt_of_le_of_lt (min_le_min_right _ hprev.1)
          (lt_of_lt_of_le hpy (max_le_max_right _ hprev.2))
      by_cases hturn : (dir.isSome && decide (dir ≠ some d)) = true
      · rw [ite_eq_left hturn]
        have hdir : dir.isSome = true := (Bool.and_eq_true _ _ |>.mp hturn).1
        apply ih y (hullInterval prev.1 [y.1], prev.2.join y.2) first (some d) (current :: doneRev)
        · exact ⟨min_le_right _ _, le_max_right _ _⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hmem
          · exact hcur hdir
          · exact hdone z hmem
        · intro _; rfl
        · intro _; exact hpy
      · rw [ite_eq_right hturn]
        apply ih y (hullInterval current.1 [y.1], current.2.join y.2)
          (first.orElse fun _ => some d) (some d) doneRev
        · exact ⟨min_le_right _ _, le_max_right _ _⟩
        · exact hdone
        · intro _; rfl
        · intro _; exact hcy

end PrivateHelpers

public section

/-! ## 第 1 项：四种基底产出方向交替区间序列及各自强性质 -/

section Item1Alternating

variable {P : Type u} [LinearOrder P]

/-- 对任意基底实例 `b` 与任意合法输入 `x`，输出序列满足 `AltSeq.alternating`，即相邻段方向相反。 -/
theorem baseInterface_output_alternating {tag : BaseTag} (b : BaseInterface tag P) (x : b.Input) :
    ((b.build x).seq.items).IsChain (fun a c => a.dir ≠ c.dir) :=
  (b.build x).seq.alternating

/-- 若交替序列满足 `HasStrictPriceDir`，则其相邻段的真实端价方向 `priceDir?` 也严格交替。 -/
theorem priceDir_chain_of_strictPriceDir (s : AltSeq P) (h : HasStrictPriceDir s) :
    s.items.IsChain (fun a b => a.priceDir? ≠ b.priceDir?) := by
  have hgo : ∀ (l : List (Seg P)), l.IsChain (fun a b => a.dir ≠ b.dir) →
      (∀ x ∈ l, x.priceDir? = some x.dir) →
      l.IsChain (fun a b => a.priceDir? ≠ b.priceDir?) := by
    intro l
    induction l with
    | nil => intro _ _; exact .nil
    | cons a l ih =>
      cases l with
      | nil => intro _ _; exact List.isChain_singleton a
      | cons b rest =>
        intro hch hmem
        obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hch
        refine List.isChain_cons_cons.mpr
          ⟨?_, ih htail (fun x hx => hmem x (List.mem_cons_of_mem a hx))⟩
        rw [hmem a List.mem_cons_self, hmem b (List.mem_cons_of_mem a List.mem_cons_self)]
        intro heq
        exact hab (Option.some.inj heq)
  exact hgo s.items s.alternating h

/-- 对任意局部分型列 `fs`，`directPivots fs` 中相邻分型的顶底类型严格交替。 -/
theorem directPivots_kind_alternating (fs : List (LocalFractal P)) :
    (directPivots fs).IsChain (fun a b => a.kind ≠ b.kind) := by
  unfold directPivots
  have hfold : ∀ (ys stack : List (LocalFractal P)),
      stack.IsChain (fun a b => a.kind ≠ b.kind) →
      (ys.foldl (fun stack f => match stack with
        | [] => [f]
        | a :: rest =>
          if a.kind ≠ f.kind then f :: stack
          else if (if a.kind = .top then a.extreme < f.extreme else f.extreme < a.extreme)
            then f :: rest else stack) stack).IsChain (fun a b => a.kind ≠ b.kind) := by
    intro ys
    induction ys with
    | nil => intro stack hs; exact hs
    | cons f rest ih =>
      intro stack hs
      simp only [List.foldl_cons]
      apply ih
      cases stack with
      | nil => exact List.isChain_singleton f
      | cons a tl =>
        dsimp only
        by_cases hne : a.kind ≠ f.kind
        · rw [ite_eq_left hne]
          exact List.isChain_cons_cons.mpr ⟨hne.symm, hs⟩
        · rw [ite_eq_right hne]
          have heq : f.kind = a.kind := (Classical.not_not.mp hne).symm
          by_cases hcmp : (if a.kind = .top then a.extreme < f.extreme else f.extreme < a.extreme)
          · rw [ite_eq_left hcmp]
            cases tl with
            | nil => exact List.isChain_singleton f
            | cons b bs =>
              obtain ⟨hab, hbt⟩ := List.isChain_cons_cons.mp hs
              exact List.isChain_cons_cons.mpr ⟨heq.symm ▸ hab, hbt⟩
          · rw [ite_eq_right hcmp]
            exact hs
  have hrev := List.isChain_reverse.mpr (hfold fs [] .nil)
  exact hrev.imp fun _ _ h => h.symm

/-- 对任意带来源跨度的区间列 `xs`，`priceRuns xs` 的每一段均满足真实端价方向严格等于所标方向。 -/
theorem priceRuns_strictPriceDir (xs : List (Bar P × Span)) :
    HasStrictPriceDir (priceRuns xs) := by
  cases xs with
  | nil =>
    intro x hx
    simp [priceRuns] at hx
  | cons a rest =>
    unfold priceRuns
    dsimp only
    generalize hw : priceRuns.walk a a none none [] rest = res
    cases hf : res.1 with
    | none =>
      intro x hx
      simp at hx
    | some d =>
      dsimp only
      apply alternateRanges_strictPriceDir d res.2.reverse
      intro x hx
      have hmem : x ∈ res.2 := List.mem_reverse.mp hx
      have hst := priceRuns_walk_strict a a none none [] rest
        ⟨le_rfl, le_rfl⟩ (fun _ hz => by cases hz) (by simp) (by simp)
      rw [hw] at hst
      exact hst (by simp [hf]) x hmem

end Item1Alternating

end

end Chan.Proofs.BaseInstanceBasics
