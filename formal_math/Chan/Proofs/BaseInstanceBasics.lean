module

public import Chan.Defs.Base.Instance
public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Level.CarryNine
public import Chan.Proofs.AltBasics
public import Chan.Proofs.CanonicalTowerExistence
public import Chan.Proofs.LivenessBasics
public import Chan.Proxy.Macd
import Chan.Proofs.PenBridge
import Chan.Proofs.SegLandPipeline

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

private theorem zip_tail_of_isChain {α : Type _} {R : α → α → Prop} {l : List α}
    (h : l.IsChain R) : ∀ p ∈ l.zip l.tail, R p.1 p.2 := by
  induction l with
  | nil => intro p hp; simp at hp
  | cons a rest ih =>
    cases rest with
    | nil => intro p hp; simp at hp
    | cons b tl =>
      obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp h
      intro p hp
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hmem
      · exact hab
      · exact ih htail p hmem

private theorem segment_toSeg_priceDir (seg : Segment P) :
    seg.toSeg.priceDir? = some seg.toSeg.dir := by
  have hfwd := seg.forward
  unfold Segment.toSeg Seg.priceDir?
  cases hd : seg.a.dir with
  | up =>
    simp only [advances, hd, ↓reduceIte, decide_eq_true_eq] at hfwd
    simp [hfwd]
  | down =>
    simp only [advances, hd, reduceCtorEq, ↓reduceIte, decide_eq_true_eq] at hfwd
    have hnot : ¬ seg.a.start.pivot.extreme <
        ((seg.c :: seg.more).getLast (List.cons_ne_nil seg.c seg.more)).stop.pivot.extreme :=
      not_lt_of_gt hfwd
    simp [hnot, hfwd]

private theorem segmentOfPens_eq_list {i : Nat} {reason : Option SegTermKind}
    {xs : List (Pen P)} {s : Segment P} (h : segmentOfPens i reason xs = some s) :
    s.a :: s.b :: s.c :: s.more = xs := by
  cases xs with
  | nil => simp [segmentOfPens] at h
  | cons a r1 =>
    cases r1 with
    | nil => simp [segmentOfPens] at h
    | cons b r2 =>
      cases r2 with
      | nil => simp [segmentOfPens] at h
      | cons c more =>
        simp only [segmentOfPens] at h
        split at h
        · cases h; rfl
        · cases h

private theorem findSome?_mem_exists {α β : Type _} {l : List α} {f : α → Option β} {b : β}
    (h : l.findSome? f = some b) : ∃ a, f a = some b := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.findSome?_cons] at h
    cases hf : f a with
    | none =>
      rw [hf] at h
      exact ih h
    | some v =>
      rw [hf] at h
      exact ⟨a, by rw [hf]; exact h⟩

private theorem nextSegment_nonmain_take {cfg : SegRuleConfig} (hnm : cfg ≠ .main)
    {i : Nat} {l : List (Pen P)} {s : Segment P} (h : nextSegment cfg i l = some s) :
    l.take (3 + s.more.length) = s.a :: s.b :: s.c :: s.more := by
  have htake_eq : ∀ n : Nat, s.a :: s.b :: s.c :: s.more = l.take n →
      l.take (3 + s.more.length) = s.a :: s.b :: s.c :: s.more := by
    intro n heq
    have hlen : 3 + s.more.length = (l.take n).length := by
      have := congrArg List.length heq
      simp only [List.length_cons] at this
      omega
    rw [heq, hlen, List.length_take]
    by_cases hle : n ≤ l.length
    · rw [Nat.min_eq_left hle]
    · have hgt : l.length ≤ n := Nat.le_of_not_le hle
      rw [Nat.min_eq_right hgt, List.take_of_length_le hgt, List.take_length]
  cases l with
  | nil => simp [nextSegment] at h
  | cons p ps =>
    unfold nextSegment at h
    dsimp only at h
    rw [ite_eq_right hnm] at h
    generalize e : List.findSome? _ _ = ans at h
    cases ans with
    | none =>
      simp only [Option.orElse_none] at h
      obtain ⟨n, hn⟩ := findSome?_mem_exists h
      exact htake_eq n (segmentOfPens_eq_list hn)
    | some y =>
      simp only [Option.orElse_some, Option.some.injEq] at h
      subst h
      obtain ⟨n, hn⟩ := findSome?_mem_exists e
      split at hn
      · cases hn
      · split at hn
        · cases hn
        · exact htake_eq n (segmentOfPens_eq_list hn)

private theorem walk_nonmain_joined (cfg : SegRuleConfig) (hnm : cfg ≠ .main)
    (fuel i : Nat) (l : List (Pen P)) (hl : l.IsChain Chan.Proofs.PenBridge.penLinks) :
    (segmentTrace.walk cfg i l fuel).IsChain (fun s₁ s₂ => s₁.toSeg.exit = s₂.toSeg.entry) ∧
      ∀ s ∈ (segmentTrace.walk cfg i l fuel).head?, l.head? = some s.a := by
  induction fuel generalizing i l with
  | zero => simp [segmentTrace.walk]
  | succ fuel ih =>
    cases hn : nextSegment cfg i l with
    | none => simp [segmentTrace.walk, hn]
    | some s =>
      have htake := nextSegment_nonmain_take hnm hn
      have hhead : l.head? = some s.a := by
        have h3 : 3 + s.more.length = (2 + s.more.length) + 1 := by omega
        have htake' := htake
        rw [h3] at htake'
        cases l with
        | nil => simp at htake'
        | cons p ps =>
          simp only [List.take_succ_cons, List.cons.injEq] at htake'
          simp [htake'.1]
      by_cases hend : s.endedBy.isSome = true
      · simp only [segmentTrace.walk, hn, hend, ↓reduceIte]
        have hsplit : l = (s.a :: s.b :: s.c :: s.more) ++ l.drop (3 + s.more.length) := by
          rw [← htake, List.take_append_drop]
        have hdrop_ch : (l.drop (3 + s.more.length)).IsChain Chan.Proofs.PenBridge.penLinks := by
          rw [hsplit] at hl
          exact (List.isChain_append.mp hl).2.1
        have hrec := ih (i + (3 + s.more.length)) (l.drop (3 + s.more.length)) hdrop_ch
        refine ⟨?_, by simpa using hhead⟩
        cases hu : segmentTrace.walk cfg (i + (3 + s.more.length)) (l.drop (3 + s.more.length)) fuel with
        | nil => exact List.isChain_singleton s
        | cons t ts =>
          rw [hu] at hrec
          have hth : (l.drop (3 + s.more.length)).head? = some t.a := hrec.2 t (by simp)
          cases hd : l.drop (3 + s.more.length) with
          | nil => simp [hd] at hth
          | cons f rest =>
            simp [hd] at hth
            subst hth
            rw [hd] at hsplit
            rw [hsplit] at hl
            have hmid := (List.isChain_append.mp hl).2.2
            have hlink : Chan.Proofs.PenBridge.penLinks
                ((s.c :: s.more).getLast (List.cons_ne_nil s.c s.more)) t.a := by
              apply hmid
              · rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
                rfl
              · simp
            exact List.isChain_cons_cons.mpr ⟨congrArg LocalFractal.extreme hlink, hrec.1⟩
      · simp [segmentTrace.walk, hn, hend, hhead]

private theorem isChain_of_rawSlice_links (pens : List (Pen P))
    (hlinks : pens.IsChain Chan.Proofs.PenBridge.penLinks)
    (ss : List (Segment P))
    (hch : ss.IsChain (fun s₁ s₂ => s₁.firstPen + 3 + s₁.more.length = s₂.firstPen ∧ s₁.a.dir ≠ s₂.a.dir))
    (hbnd : ∀ seg ∈ ss, seg.firstPen + 3 + seg.more.length ≤ pens.length)
    (hslice : ∀ seg ∈ ss,
      seg.a :: seg.b :: seg.c :: seg.more =
        Chan.Proofs.SegLand.rawSlice pens seg.firstPen (seg.firstPen + 3 + seg.more.length)) :
    ss.IsChain (fun s₁ s₂ => s₁.toSeg.exit = s₂.toSeg.entry) := by
  induction ss with
  | nil => exact .nil
  | cons s₁ rest ih =>
    cases rest with
    | nil => exact List.isChain_singleton s₁
    | cons s₂ tl =>
      obtain ⟨hstep, htail⟩ := List.isChain_cons_cons.mp hch
      refine List.isChain_cons_cons.mpr ⟨?_, ih htail
        (fun seg hseg => hbnd seg (List.mem_cons_of_mem s₁ hseg))
        (fun seg hseg => hslice seg (List.mem_cons_of_mem s₁ hseg))⟩
      have h1 := hslice s₁ List.mem_cons_self
      have h2 := hslice s₂ (List.mem_cons_of_mem s₁ List.mem_cons_self)
      have hb1 := hbnd s₁ List.mem_cons_self
      have hb2 := hbnd s₂ (List.mem_cons_of_mem s₁ List.mem_cons_self)
      have hidx1 : ((s₁.c :: s₁.more).getLast (List.cons_ne_nil s₁.c s₁.more)) =
          pens[s₁.firstPen + 2 + s₁.more.length]'(by omega) := by
        have hl : (s₁.a :: s₁.b :: s₁.c :: s₁.more)[2 + s₁.more.length]'(by simp; omega) =
            (s₁.c :: s₁.more).getLast (List.cons_ne_nil s₁.c s₁.more) := by
          have h2eq : 2 + s₁.more.length = s₁.more.length + 1 + 1 := by omega
          simp only [List.getLast_eq_getElem, List.length_cons, Nat.add_sub_cancel]
          simp only [h2eq, List.getElem_cons_succ]
        rw [← hl]
        have hget : (Chan.Proofs.SegLand.rawSlice pens s₁.firstPen
            (s₁.firstPen + 3 + s₁.more.length))[2 + s₁.more.length]? =
            some (pens[s₁.firstPen + 2 + s₁.more.length]'(by omega)) := by
          unfold Chan.Proofs.SegLand.rawSlice
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
            List.getElem?_eq_getElem (by omega)]
          congr 2
          omega
        rw [← h1, List.getElem?_eq_getElem (by simp; omega)] at hget
        exact Option.some.inj hget
      have hidx2 : s₂.a = pens[s₂.firstPen]'(by omega) := by
        have hget : (Chan.Proofs.SegLand.rawSlice pens s₂.firstPen
            (s₂.firstPen + 3 + s₂.more.length))[0]? =
            some (pens[s₂.firstPen]'(by omega)) := by
          unfold Chan.Proofs.SegLand.rawSlice
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero,
            List.getElem?_eq_getElem (by omega)]
        rw [← h2] at hget
        exact Option.some.inj hget
      have hch_get := List.isChain_iff_getElem.mp hlinks (s₁.firstPen + 2 + s₁.more.length) (by omega)
      have hnext : (s₁.firstPen + 2 + s₁.more.length) + 1 = s₂.firstPen := by omega
      have hlink : Chan.Proofs.PenBridge.penLinks
          ((s₁.c :: s₁.more).getLast (List.cons_ne_nil s₁.c s₁.more)) s₂.a := by
        rw [hidx1, hidx2]
        simpa [hnext] using hch_get
      exact congrArg LocalFractal.extreme hlink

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

/-- 对任意初始包含策略、取笔规则、起点、线段规则配置与原始 K 线列，`segmentBase` 的输出满足
`HasStrictPriceDir` 与 `HasJoinedEndpoints`（相邻段在真实端价处相接，不要求共端折线 `IsZigzagAlt`）。 -/
theorem segmentBase_strictPriceDir_and_joined (policy : InitIncludePolicy)
    (r : PenRule) (start : Nat) (cfg : SegRuleConfig) (xs : List (Bar P)) :
    let s := ((segmentBase policy r start cfg).build xs).seq
    HasStrictPriceDir s ∧ HasJoinedEndpoints s := by
  dsimp only
  by_cases hmain : cfg = .main
  · subst hmain
    have hwf := Chan.Proofs.SegLand.pipeline_main_wellformed_and_m4_exact policy r xs start
    have hraw := Chan.Proofs.SegLand.pipeline_main_rawValid_and_extrema policy r xs start .preferEarlier
    have hlinks := Chan.Proofs.PenBridge.parsePens_isChain_links r (klineNormalize policy xs) .preferEarlier
    have hitems := hwf.2.2.2.2
    constructor
    · intro x hx
      rw [hitems] at hx
      obtain ⟨seg, _, rfl⟩ := List.mem_map.mp hx
      exact segment_toSeg_priceDir seg
    · unfold HasJoinedEndpoints
      rw [hitems]
      apply zip_tail_of_isChain (R := fun (a b : Seg P) => a.exit = b.entry)
      apply List.isChain_map_of_isChain Segment.toSeg (fun _ _ h => h)
      exact isChain_of_rawSlice_links _ hlinks _ hwf.2.1 hwf.2.2.1
        (fun seg hseg => (hraw.2.1 seg hseg).1)
  · have hitems := Chan.Proofs.SegLand.pipeline_nonmain_m4_exact policy r cfg hmain xs start
    have hlinks := Chan.Proofs.PenBridge.parsePens_isChain_links r (klineNormalize policy xs) .preferEarlier
    constructor
    · intro x hx
      rw [hitems] at hx
      obtain ⟨seg, _, rfl⟩ := List.mem_map.mp hx
      exact segment_toSeg_priceDir seg
    · unfold HasJoinedEndpoints
      rw [hitems]
      apply zip_tail_of_isChain (R := fun (a b : Seg P) => a.exit = b.entry)
      apply List.isChain_map_of_isChain Segment.toSeg (fun _ _ h => h)
      unfold segmentTrace
      rw [ite_eq_right hmain]
      have hdrop : ((parsePens r (klineNormalize policy xs)).drop start).IsChain
          Chan.Proofs.PenBridge.penLinks := hlinks.drop start
      exact (walk_nonmain_joined cfg hmain _ start _ hdrop).1

end Item1Alternating

end

end Chan.Proofs.BaseInstanceBasics
