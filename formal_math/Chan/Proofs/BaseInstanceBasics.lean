module

public import Chan.Defs.Base.Instance
public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Level.CarryNine
public import Chan.Proofs.AltBasics
public import Chan.Proofs.CanonicalTowerExistence
public import Chan.Proofs.LivenessBasics
public import Chan.Proxy.Macd
import Chan.Proofs.KlineBasics
import Chan.Proofs.PenBridge
import Chan.Proofs.SegLandPipeline
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # 四种基底实例的基础性质

本文件收录 `Chan/Defs/Base/Instance.lean` 四种基底实例的定理，主题包括输出的交替、折线与端价性质，空输入行为与同标签级别序，四种基底输出代入局部规范分解塔定理的特例，以及 `Chan.Proxy.macdSeq` 在粗周期收盘采样下的跨周期分离。
各条的前提以签名为准。 -/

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

/-- 交替序列的每一段由 `entry`、`exit` 派生的净价格方向 `priceDir?` 等于所标方向 `dir`。
在四种基底中，仅 `segmentBase` 经 `Segment.toSeg` 保留真实首尾价；
经 `alternateRanges` 产出的段两价是按方向代填的包络两端（见 `Chan.Defs.Alt.Seg` 文档串）。 -/
def HasStrictPriceDir (s : AltSeq P) : Prop :=
  ∀ x ∈ s.items, x.priceDir? = some x.dir

/-- 交替序列的任意相邻两段前段出口价等于后段入口价。对 `alternateRanges` 产出的段，两价是代填的包络两端，
此谓词与 `IsZigzagAlt` 逐项同义。 -/
def HasJoinedEndpoints (s : AltSeq P) : Prop :=
  ∀ p ∈ s.items.zip s.items.tail, p.1.exit = p.2.entry

/-- 按周期倍数 `k` 对细周期价格序列 `price` 做粗周期收盘采样：对零基粗周期下标 `m` 返回 `price (k * m + (k - 1))`（自然数减法，
当 `k = 0` 时恒返回 `price 0`）。 -/
def coarseClose (k : Nat) (price : Nat → ℚ) : Nat → ℚ :=
  fun m => price (k * m + (k - 1))

/-- 恒为零的细周期价格序列。 -/
def fineZero : Nat → ℚ :=
  fun _ => 0

/-- 细周期价格序列：零基时刻 `t < k - 1` 时取 `1`，其余时刻取 `0`（自然数减法，当 `k ≤ 1` 时恒为 `0`）。 -/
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

private def fractalStep (x y : LocalFractal P) : Prop :=
  (x.kind = .bottom ∧ y.kind = .top ∧ x.extreme < y.extreme) ∨
    (x.kind = .top ∧ y.kind = .bottom ∧ y.extreme < x.extreme)

private theorem classifyTriple_up_up {a b c : Bar P} (h1 : a.strictUp b) (h2 : b.strictUp c) :
    classifyTriple a b c = some .rising := by
  unfold classifyTriple; rw [ite_eq_left h1, ite_eq_left h2]

private theorem classifyTriple_up_down {a b c : Bar P} (h1 : a.strictUp b) (h2 : b.strictDown c) :
    classifyTriple a b c = some .top := by
  have hnot : ¬ b.strictUp c := fun h => lt_asymm h.1 h2.1
  unfold classifyTriple; rw [ite_eq_left h1, ite_eq_right hnot, ite_eq_left h2]

private theorem classifyTriple_down_up {a b c : Bar P} (h1 : a.strictDown b) (h2 : b.strictUp c) :
    classifyTriple a b c = some .bottom := by
  have hnot1 : ¬ a.strictUp b := fun h => lt_asymm h.1 h1.1
  have hnot2 : ¬ b.strictDown c := fun h => lt_asymm h2.1 h.1
  unfold classifyTriple; rw [ite_eq_right hnot1, ite_eq_left h1, ite_eq_right hnot2, ite_eq_left h2]

private theorem classifyTriple_down_down {a b c : Bar P} (h1 : a.strictDown b) (h2 : b.strictDown c) :
    classifyTriple a b c = some .falling := by
  have hnot1 : ¬ a.strictUp b := fun h => lt_asymm h.1 h1.1
  unfold classifyTriple; rw [ite_eq_right hnot1, ite_eq_left h1, ite_eq_left h2]

private theorem scanFractalsFrom_head_spec :
    ∀ (rest : List (MergedBar P)) (i : Nat) (a b : MergedBar P),
      (a :: b :: rest).IsChain (fun u v => u.range.strictUp v.range ∨ u.range.strictDown v.range) →
      ∀ f ∈ (scanFractalsFrom i (a :: b :: rest)).head?,
        (a.range.strictUp b.range → f.kind = .top ∧ b.range.hi ≤ f.extreme) ∧
        (a.range.strictDown b.range → f.kind = .bottom ∧ f.extreme ≤ b.range.lo)
  | [], _, _, _, _, _, hf => by simp [scanFractalsFrom] at hf
  | c :: tl, i, a, b, hch, f, hf => by
    obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hch
    obtain ⟨hbc, _⟩ := List.isChain_cons_cons.mp htail
    have hrec := scanFractalsFrom_head_spec tl (i + 1) b c htail
    simp only [scanFractalsFrom] at hf
    split at hf
    · rename_i hcl
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hf
      subst hf
      rcases hab with habU | habD
      · exact ⟨fun _ => ⟨rfl, le_rfl⟩, fun hd => absurd hd (fun h => lt_asymm habU.1 h.1)⟩
      · rcases hbc with hbcU | hbcD
        · rw [classifyTriple_down_up habD hbcU] at hcl; cases hcl
        · rw [classifyTriple_down_down habD hbcD] at hcl; cases hcl
    · rename_i hcl
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hf
      subst hf
      rcases hab with habU | habD
      · rcases hbc with hbcU | hbcD
        · rw [classifyTriple_up_up habU hbcU] at hcl; cases hcl
        · rw [classifyTriple_up_down habU hbcD] at hcl; cases hcl
      · exact ⟨fun hu => absurd hu (fun h => lt_asymm h.1 habD.1), fun _ => ⟨rfl, le_rfl⟩⟩
    · rename_i hcl1 hcl2
      rcases hab with habU | habD
      · rcases hbc with hbcU | hbcD
        · have ⟨hk, hle⟩ := (hrec f hf).1 hbcU
          exact ⟨fun _ => ⟨hk, le_trans hbcU.2.le hle⟩, fun hd => absurd hd (fun h => lt_asymm habU.1 h.1)⟩
        · exact absurd (classifyTriple_up_down habU hbcD) hcl1
      · rcases hbc with hbcU | hbcD
        · exact absurd (classifyTriple_down_up habD hbcU) hcl2
        · have ⟨hk, hle⟩ := (hrec f hf).2 hbcD
          exact ⟨fun hu => absurd hu (fun h => lt_asymm h.1 habD.1), fun _ => ⟨hk, le_trans hle hbcD.1.le⟩⟩

private theorem scanFractalsFrom_isChain_fractalStep :
    ∀ (bars : List (MergedBar P)) (i : Nat),
      bars.IsChain (fun u v => u.range.strictUp v.range ∨ u.range.strictDown v.range) →
      (scanFractalsFrom i bars).IsChain fractalStep
  | [], _, _ => .nil
  | [_], _, _ => .nil
  | [_, _], _, _ => .nil
  | a :: b :: c :: tl, i, hch => by
    obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hch
    obtain ⟨hbc, _⟩ := List.isChain_cons_cons.mp htail
    have hrec := scanFractalsFrom_isChain_fractalStep (b :: c :: tl) (i + 1) htail
    simp only [scanFractalsFrom]
    split
    · rename_i hcl
      have hbcD : b.range.strictDown c.range := by
        rcases hbc with hbcU | hbcD
        · rcases hab with habU | habD
          · rw [classifyTriple_up_up habU hbcU] at hcl; cases hcl
          · rw [classifyTriple_down_up habD hbcU] at hcl; cases hcl
        · exact hbcD
      cases hl : scanFractalsFrom (i + 1) (b :: c :: tl) with
      | nil => exact List.isChain_singleton _
      | cons g gs =>
        rw [hl] at hrec
        have hhead := scanFractalsFrom_head_spec tl (i + 1) b c htail g (by simp [hl])
        have ⟨hgk, hgle⟩ := hhead.2 hbcD
        refine List.isChain_cons_cons.mpr ⟨Or.inr ⟨rfl, hgk, ?_⟩, hrec⟩
        exact lt_of_le_of_lt hgle (lt_of_le_of_lt c.range.ordered hbcD.2)
    · rename_i hcl
      have hbcU : b.range.strictUp c.range := by
        rcases hbc with hbcU | hbcD
        · exact hbcU
        · rcases hab with habU | habD
          · rw [classifyTriple_up_down habU hbcD] at hcl; cases hcl
          · rw [classifyTriple_down_down habD hbcD] at hcl; cases hcl
      cases hl : scanFractalsFrom (i + 1) (b :: c :: tl) with
      | nil => exact List.isChain_singleton _
      | cons g gs =>
        rw [hl] at hrec
        have hhead := scanFractalsFrom_head_spec tl (i + 1) b c htail g (by simp [hl])
        have ⟨hgk, hgle⟩ := hhead.1 hbcU
        refine List.isChain_cons_cons.mpr ⟨Or.inl ⟨rfl, hgk, ?_⟩, hrec⟩
        exact lt_of_le_of_lt b.range.ordered (lt_of_lt_of_le hbcU.2 hgle)
    · exact hrec

private theorem directPivots_eq_of_alternating (fs : List (LocalFractal P))
    (h : fs.IsChain (fun a b => a.kind ≠ b.kind)) :
    directPivots fs = fs := by
  unfold directPivots
  have hfold : ∀ (ys stack : List (LocalFractal P)),
      ys.IsChain (fun a b => a.kind ≠ b.kind) →
      (∀ s ∈ stack.head?, ∀ y ∈ ys.head?, s.kind ≠ y.kind) →
      ys.foldl (fun stack f => match stack with
        | [] => [f]
        | a :: rest =>
          if a.kind ≠ f.kind then f :: stack
          else if (if a.kind = .top then a.extreme < f.extreme else f.extreme < a.extreme)
            then f :: rest else stack) stack = ys.reverse ++ stack := by
    intro ys
    induction ys with
    | nil => intro stack _ _; simp
    | cons f rest ih =>
      intro stack hch hsep
      simp only [List.foldl_cons]
      have htail : rest.IsChain (fun a b => a.kind ≠ b.kind) := by
        cases rest with
        | nil => exact .nil
        | cons g gs => exact (List.isChain_cons_cons.mp hch).2
      have hsep' : ∀ s ∈ (f :: stack).head?, ∀ y ∈ rest.head?, s.kind ≠ y.kind := by
        intro s hs y hy
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hs
        subst hs
        cases rest with
        | nil => simp at hy
        | cons g gs =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          subst hy
          exact (List.isChain_cons_cons.mp hch).1
      cases stack with
      | nil =>
        dsimp only
        rw [ih [f] htail hsep']
        simp
      | cons a tl =>
        have hne : a.kind ≠ f.kind := hsep a (by simp) f (by simp)
        dsimp only
        rw [ite_eq_left hne, ih (f :: a :: tl) htail hsep']
        simp [List.append_assoc]
  have h1 := congrArg List.reverse (hfold fs [] h (by simp))
  rw [List.append_nil, List.reverse_reverse] at h1
  exact h1

private def mkFractalRun (xy : LocalFractal P × LocalFractal P) : Bar P × Span :=
  (⟨min xy.1.extreme xy.2.extreme, max xy.1.extreme xy.2.extreme,
    (min_le_left _ _).trans (le_max_left _ _)⟩,
   ⟨min xy.1.extremeAt xy.2.extremeAt, max xy.1.extremeAt xy.2.extremeAt,
    (Nat.min_le_left _ _).trans (Nat.le_max_left _ _)⟩)

private theorem fractal_runs_zigzag_and_head :
    ∀ (rest : List (LocalFractal P)) (a : LocalFractal P),
      (a :: rest).IsChain fractalStep →
      let d := if a.kind = .bottom then Dir.up else Dir.down
      let runs := ((a :: rest).zip rest).map mkFractalRun
      let seq := (alternateRanges d runs).1
      IsZigzagAlt seq ∧ (∀ s ∈ seq.items.head?, s.zigStart = a.extreme)
  | [], a, _ => ⟨fun _ hp => by simp [alternateRanges] at hp, fun _ hs => by simp [alternateRanges] at hs⟩
  | b :: tl, a, hch => by
    obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hch
    have hrec := fractal_runs_zigzag_and_head tl b htail
    dsimp only at hrec ⊢
    have hruns : ((a :: b :: tl).zip (b :: tl)).map mkFractalRun =
        mkFractalRun (a, b) :: ((b :: tl).zip tl).map mkFractalRun := by
      simp [List.zip_cons_cons]
    have hd_flip : (if a.kind = .bottom then Dir.up else Dir.down).flip =
        if b.kind = .bottom then Dir.up else Dir.down := by
      rcases hab with ⟨ha, hb, _⟩ | ⟨ha, hb, _⟩ <;> simp [ha, hb, Dir.flip]
    have hfirst_ends :
        let d := if a.kind = .bottom then Dir.up else Dir.down
        let r := (mkFractalRun (a, b)).1
        (match d with | .up => r.lo | .down => r.hi) = a.extreme ∧
        (match d with | .up => r.hi | .down => r.lo) = b.extreme := by
      rcases hab with ⟨ha, hb, hlt⟩ | ⟨ha, hb, hlt⟩
      · simp [ha, mkFractalRun, min_eq_left hlt.le, max_eq_right hlt.le]
      · simp [ha, mkFractalRun, max_eq_left hlt.le, min_eq_right hlt.le]
    rw [hruns]
    simp only [alternateRanges]
    set s0 : Seg P :=
      ⟨if a.kind = .bottom then .up else .down, (mkFractalRun (a, b)).1, (mkFractalRun (a, b)).2,
        if (if a.kind = .bottom then Dir.up else Dir.down) = .up then (mkFractalRun (a, b)).1.lo
          else (mkFractalRun (a, b)).1.hi,
        if (if a.kind = .bottom then Dir.up else Dir.down) = .up then (mkFractalRun (a, b)).1.hi
          else (mkFractalRun (a, b)).1.lo,
        (alternateRanges_ends_inside _ _).1, (alternateRanges_ends_inside _ _).2⟩
    have hs0_start : s0.zigStart = a.extreme := hfirst_ends.1
    have hs0_end : s0.zigEnd = b.extreme := hfirst_ends.2
    refine ⟨?_, ?_⟩
    · intro p hp
      dsimp only [IsZigzagAlt] at hrec
      dsimp only at hp
      rw [hd_flip] at hp
      cases htail_items : (alternateRanges (if b.kind = .bottom then .up else .down)
          (((b :: tl).zip tl).map mkFractalRun)).1.items with
      | nil =>
        rw [htail_items] at hp
        simp at hp
      | cons t ts =>
        rw [htail_items] at hp
        simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hmem
        · rw [hs0_end]
          exact (hrec.2 t (by simp [htail_items])).symm
        · exact hrec.1 p (by simpa [htail_items] using hmem)
    · intro s hs
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hs
      subst hs
      exact hs0_start

private def dirStart (d : Dir) (r : Bar P) : P :=
  match d with | .up => r.lo | .down => r.hi

private def dirEnd (d : Dir) (r : Bar P) : P :=
  match d with | .up => r.hi | .down => r.lo

private def stepOk (a b : Bar P) : Prop :=
  a.strictUp b ∨ a.strictDown b ∨ a = b

private def runsZigzag : Dir → List (Bar P × Span) → Prop
  | _, [] => True
  | _, [_] => True
  | d, a :: b :: tl => dirEnd d a.1 = dirStart d.flip b.1 ∧ runsZigzag d.flip (b :: tl)

private def runsZigzagRev : Dir → List (Bar P × Span) → Prop
  | _, [] => True
  | _, [_] => True
  | d, a :: b :: tl => dirStart d a.1 = dirEnd d.flip b.1 ∧ runsZigzagRev d.flip (b :: tl)

private theorem dir_flip_flip (d : Dir) : d.flip.flip = d := by
  cases d <;> rfl

private theorem parity_succ_dir (n : Nat) (d : Dir) :
    (if (n + 1) % 2 = 0 then d.flip else d) = (if n % 2 = 0 then d else d.flip) := by
  by_cases h : n % 2 = 0
  · have h1 : ¬ (n + 1) % 2 = 0 := by omega
    rw [ite_eq_right h1, ite_eq_left h]
  · have h1 : (n + 1) % 2 = 0 := by omega
    rw [ite_eq_left h1, ite_eq_right h]

private theorem alternateRanges_zigzag_of_runsZigzag :
    ∀ (ys : List (Bar P × Span)) (d : Dir),
      runsZigzag d ys → IsZigzagAlt (alternateRanges d ys).1
  | [], _, _ => fun _ hp => by simp [alternateRanges] at hp
  | [_], _, _ => fun _ hp => by simp [alternateRanges] at hp
  | a :: b :: tl, d, ⟨hjoin, htail⟩ => by
    have hrec := alternateRanges_zigzag_of_runsZigzag (b :: tl) d.flip htail
    intro p hp
    simp only [alternateRanges, List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hmem
    · cases d <;> simpa [Seg.zigEnd, Seg.zigStart, dirEnd, dirStart, Dir.flip] using hjoin
    · exact hrec p hmem

private theorem runsZigzag_concat :
    ∀ (xs : List (Bar P × Span)) (d0 : Dir) (last : Bar P × Span),
      runsZigzag d0 xs →
      (∀ x ∈ xs.getLast?,
        dirEnd (if xs.length % 2 = 0 then d0.flip else d0) x.1 =
          dirStart (if xs.length % 2 = 0 then d0 else d0.flip) last.1) →
      runsZigzag d0 (xs ++ [last])
  | [], _, _, _, _ => trivial
  | [x], d0, last, _, hlast => by
    refine ⟨?_, trivial⟩
    simpa using hlast x (by simp)
  | x :: y :: tl, d0, last, ⟨hxy, htail⟩, hlast => by
    refine ⟨hxy, runsZigzag_concat (y :: tl) d0.flip last htail ?_⟩
    intro z hz
    have hz' : z ∈ (x :: y :: tl).getLast? := by
      simpa [List.getLast?_cons_cons] using hz
    have h := hlast z hz'
    simp only [List.length_cons] at h ⊢
    rw [parity_succ_dir (tl.length + 1) d0] at h
    have h2 : (if (tl.length + 1 + 1) % 2 = 0 then d0 else d0.flip) =
        (if (tl.length + 1) % 2 = 0 then d0.flip else d0) := by
      simpa [dir_flip_flip] using parity_succ_dir (tl.length + 1) d0.flip
    rw [h2] at h
    simpa [dir_flip_flip] using h

private theorem runsZigzag_of_rev :
    ∀ (rev : List (Bar P × Span)) (d : Dir),
      runsZigzagRev d rev →
      runsZigzag (if rev.length % 2 = 0 then d.flip else d) rev.reverse
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: tl, d, ⟨hab, htail⟩ => by
    have hrec := runsZigzag_of_rev (b :: tl) d.flip htail
    have hd_eq : (if (a :: b :: tl).length % 2 = 0 then d.flip else d) =
        (if (b :: tl).length % 2 = 0 then d.flip.flip else d.flip) := by
      simp only [List.length_cons, dir_flip_flip]
      exact parity_succ_dir (b :: tl).length d
    rw [List.reverse_cons, hd_eq]
    apply runsZigzag_concat (b :: tl).reverse _ a hrec
    intro x hx
    have hxb : x = b := by
      rw [List.getLast?_reverse] at hx
      exact (by simpa using hx : b = x).symm
    rw [hxb]
    have hlen : (b :: tl).reverse.length = (b :: tl).length := List.length_reverse
    rw [hlen]
    simp only [List.length_cons]
    cases d <;> by_cases hev : (tl.length + 1) % 2 = 0 <;>
      simpa [hev, Dir.flip] using hab.symm

private theorem rangeStep_none_eq_of_stepOk {a b : Bar P} (hok : stepOk a b)
    (hnone : rangeStep a b = none) : a = b := by
  rcases hok with hu | hd | heq
  · unfold rangeStep at hnone
    rw [ite_eq_left hu] at hnone
    cases hnone
  · unfold rangeStep at hnone
    have hnot : ¬ a.strictUp b := fun h => lt_asymm h.1 hd.1
    rw [ite_eq_right hnot, ite_eq_left hd] at hnone
    cases hnone
  · exact heq

private theorem rangeStep_some_spec {a b : Bar P} {d : Dir} (h : rangeStep a b = some d) :
    (d = .up ∧ a.strictUp b) ∨ (d = .down ∧ a.strictDown b) := by
  unfold rangeStep at h
  by_cases hu : a.strictUp b
  · rw [ite_eq_left hu] at h
    injection h with hd
    exact Or.inl ⟨hd.symm, hu⟩
  · rw [ite_eq_right hu] at h
    by_cases hd : a.strictDown b
    · rw [ite_eq_left hd] at h
      injection h with hdir
      exact Or.inr ⟨hdir.symm, hd⟩
    · rw [ite_eq_right hd] at h
      cases h

private theorem priceRuns_walk_zigzag (prev current : Bar P × Span) (first dir : Option Dir)
    (doneRev rest : List (Bar P × Span))
    (hchain : (prev :: rest).IsChain (fun u v => stepOk u.1 v.1))
    (hprev : current.1.lo ≤ prev.1.lo ∧ prev.1.hi ≤ current.1.hi)
    (hnone : dir = none → first = none ∧ doneRev = [] ∧ current.1 = prev.1)
    (hsome : ∀ d, dir = some d →
      first = some (if doneRev.length % 2 = 0 then d else d.flip) ∧
      dirEnd d current.1 = dirEnd d prev.1 ∧
      runsZigzagRev d (current :: doneRev)) :
    ∀ fd, (priceRuns.walk prev current first dir doneRev rest).1 = some fd →
      runsZigzag fd (priceRuns.walk prev current first dir doneRev rest).2.reverse := by
  induction rest generalizing prev current first dir doneRev with
  | nil =>
    intro fd hfd
    simp only [priceRuns.walk] at hfd ⊢
    cases hdir : dir with
    | none =>
      have ⟨hf, _, _⟩ := hnone hdir
      rw [hf] at hfd
      cases hfd
    | some d =>
      have ⟨hf, _, hzz⟩ := hsome d hdir
      rw [hf] at hfd
      injection hfd with hfeq
      subst hfeq
      have hrev := runsZigzag_of_rev (current :: doneRev) d hzz
      simp only [List.length_cons] at hrev
      rw [parity_succ_dir doneRev.length d] at hrev
      exact hrev
  | cons y ys ih =>
    obtain ⟨hpy, htail⟩ := List.isChain_cons_cons.mp hchain
    simp only [priceRuns.walk]
    cases hs : rangeStep prev.1 y.1 with
    | none =>
      dsimp only
      have heq : prev.1 = y.1 := rangeStep_none_eq_of_stepOk hpy hs
      have hcur_eq : hullInterval current.1 [y.1] = current.1 := by
        have hlo : min current.1.lo y.1.lo = current.1.lo := min_eq_left (heq ▸ hprev.1)
        have hhi : max current.1.hi y.1.hi = current.1.hi := max_eq_left (heq ▸ hprev.2)
        cases hc : current.1
        simp only [hullInterval, List.foldl_cons, List.foldl_nil]
        congr 1
        · simpa [hc] using hlo
        · simpa [hc] using hhi
      apply ih y (hullInterval current.1 [y.1], current.2.join y.2) first dir doneRev htail
      · exact ⟨min_le_right _ _, le_max_right _ _⟩
      · intro hd
        obtain ⟨hf, hdn, hcp⟩ := hnone hd
        exact ⟨hf, hdn, by rw [hcur_eq, hcp, heq]⟩
      · intro d hd
        obtain ⟨hf, hend, hzz⟩ := hsome d hd
        refine ⟨hf, ?_, ?_⟩
        · simp only [hcur_eq, hend, heq]
        · cases doneRev with
          | nil => trivial
          | cons b tl =>
            obtain ⟨h1, h2⟩ := hzz
            exact ⟨by simpa [hcur_eq] using h1, h2⟩
    | some d =>
      dsimp only
      have hspec := rangeStep_some_spec hs
      by_cases hturn : (dir.isSome && decide (dir ≠ some d)) = true
      · rw [ite_eq_left hturn]
        have ⟨hdir_some, hne_dec⟩ := Bool.and_eq_true _ _ |>.mp hturn
        have hne : dir ≠ some d := of_decide_eq_true hne_dec
        cases hdir : dir with
        | none => simp [hdir] at hdir_some
        | some d0 =>
          rw [hdir] at hne
          have hd0 : d0 = d.flip := by
            cases d <;> cases d0 <;> simp_all [Dir.flip]
          subst hd0
          obtain ⟨hf, hend, hzz⟩ := hsome d.flip hdir
          apply ih y (hullInterval prev.1 [y.1], prev.2.join y.2) first (some d) (current :: doneRev) htail
          · exact ⟨min_le_right _ _, le_max_right _ _⟩
          · intro hc; cases hc
          · intro d' hd'
            injection hd' with hdeq
            subst hdeq
            refine ⟨?_, ?_, ?_⟩
            · rw [hf]
              congr 1
              simp only [List.length_cons]
              simpa [dir_flip_flip] using (parity_succ_dir doneRev.length d.flip).symm
            · rcases hspec with ⟨rfl, hu⟩ | ⟨rfl, hd'⟩
              · simp [dirEnd, hullInterval, max_eq_right hu.2.le]
              · simp [dirEnd, hullInterval, min_eq_right hd'.1.le]
            · refine ⟨?_, hzz⟩
              rcases hspec with ⟨rfl, hu⟩ | ⟨rfl, hd'⟩
              · simpa [dirStart, dirEnd, Dir.flip, hullInterval, min_eq_left hu.1.le] using hend.symm
              · simpa [dirStart, dirEnd, Dir.flip, hullInterval, max_eq_left hd'.2.le] using hend.symm
      · rw [ite_eq_right hturn]
        apply ih y (hullInterval current.1 [y.1], current.2.join y.2)
          (first.orElse fun _ => some d) (some d) doneRev htail
        · exact ⟨min_le_right _ _, le_max_right _ _⟩
        · intro hc; cases hc
        · intro d' hd'
          injection hd' with hdeq
          subst hdeq
          cases hdir : dir with
          | none =>
            obtain ⟨hf, hdn, hcp⟩ := hnone hdir
            refine ⟨by simp [hf, hdn], ?_, by simp [hdn, runsZigzagRev]⟩
            rcases hspec with ⟨rfl, hu⟩ | ⟨rfl, hd'⟩
            · simp [dirEnd, hullInterval, hcp, max_eq_right hu.2.le]
            · simp [dirEnd, hullInterval, hcp, min_eq_right hd'.1.le]
          | some d0 =>
            have hd0 : d0 = d := by
              by_contra hne
              have : (dir.isSome && decide (dir ≠ some d)) = true := by
                simp [hdir, hne]
              exact hturn this
            subst hd0
            obtain ⟨hf, hend, hzz⟩ := hsome d0 hdir
            refine ⟨by simp [hf], ?_, ?_⟩
            · rcases hspec with ⟨rfl, hu⟩ | ⟨rfl, hd'⟩
              · simp only [dirEnd] at hend ⊢
                simp [hullInterval, hend, max_eq_right hu.2.le]
              · simp only [dirEnd] at hend ⊢
                simp [hullInterval, hend, min_eq_right hd'.1.le]
            · cases doneRev with
              | nil => trivial
              | cons b tl =>
                obtain ⟨h1, h2⟩ := hzz
                refine ⟨?_, h2⟩
                rcases hspec with ⟨rfl, hu⟩ | ⟨rfl, hd'⟩
                · simp only [dirStart, hullInterval, List.foldl_cons, List.foldl_nil] at h1 ⊢
                  rw [min_eq_left (le_trans hprev.1 hu.1.le)]
                  exact h1
                · simp only [dirStart, hullInterval, List.foldl_cons, List.foldl_nil] at h1 ⊢
                  rw [max_eq_left (le_trans hd'.2.le hprev.2)]
                  exact h1

private theorem priceRuns_zigzag_of_stepOk (xs : List (Bar P × Span))
    (hchain : xs.IsChain (fun u v => stepOk u.1 v.1)) :
    IsZigzagAlt (priceRuns xs) ∧ HasJoinedEndpoints (priceRuns xs) := by
  cases xs with
  | nil =>
    exact ⟨(fun _ hp => by simp [priceRuns] at hp), (fun _ hp => by simp [priceRuns] at hp)⟩
  | cons a rest =>
    unfold priceRuns
    dsimp only
    generalize hw : priceRuns.walk a a none none [] rest = res
    cases hf : res.1 with
    | none =>
      exact ⟨(fun _ hp => by simp at hp), (fun _ hp => by simp at hp)⟩
    | some fd =>
      have hzz : runsZigzag fd res.2.reverse := by
        have h := priceRuns_walk_zigzag a a none none [] rest hchain
          ⟨le_rfl, le_rfl⟩ (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ hc => by cases hc) fd
        rw [hw] at h
        exact h hf
      have hzig := alternateRanges_zigzag_of_runsZigzag res.2.reverse fd hzz
      exact ⟨hzig, alternateRanges_joined_of_zigzag fd res.2.reverse hzig⟩

private theorem alternateRanges_source_chain (d : Dir) (ys : List (Bar P × Span))
    (h : ys.IsChain (fun a b => a.2.last = b.2.first)) :
    (alternateRanges d ys).1.items.IsChain (fun a b => a.source.last = b.source.first) := by
  induction ys generalizing d with
  | nil => exact .nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.isChain_singleton _
    | cons b tl =>
      obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp h
      have hrec := ih d.flip htail
      simp only [alternateRanges] at hrec ⊢
      exact List.isChain_cons_cons.mpr ⟨hab, hrec⟩

private theorem priceRuns_walk_spans (prev current : Bar P × Span) (first dir : Option Dir)
    (doneRev rest : List (Bar P × Span))
    (hpt_prev : prev.2.first = prev.2.last)
    (hpt_rest : ∀ y ∈ rest, y.2.first = y.2.last)
    (htime : (prev :: rest).IsChain (fun u v => u.2.last < v.2.first))
    (hlast : current.2.last = prev.2.last)
    (hrev : (current :: doneRev).IsChain (fun a b => b.2.last = a.2.first)) :
    (priceRuns.walk prev current first dir doneRev rest).2.IsChain (fun a b => b.2.last = a.2.first) := by
  induction rest generalizing prev current first dir doneRev with
  | nil => exact hrev
  | cons y ys ih =>
    obtain ⟨hlt, htail⟩ := List.isChain_cons_cons.mp htime
    have hpt_y : y.2.first = y.2.last := hpt_rest y List.mem_cons_self
    have hpt_ys : ∀ z ∈ ys, z.2.first = z.2.last := fun z hz => hpt_rest z (List.mem_cons_of_mem y hz)
    have hcur_le : current.2.first ≤ y.2.first :=
      Nat.le_trans current.2.ordered (hlast ▸ Nat.le_of_lt hlt)
    have hcur_join_first : (current.2.join y.2).first = current.2.first :=
      Nat.min_eq_left hcur_le
    have hcur_join_last : (current.2.join y.2).last = y.2.last :=
      Nat.max_eq_right (hlast ▸ hpt_y ▸ Nat.le_of_lt hlt)
    have hprev_join_first : (prev.2.join y.2).first = current.2.last := by
      simp only [Span.join, hpt_prev, Nat.min_eq_left (Nat.le_of_lt hlt), hlast]
    have hprev_join_last : (prev.2.join y.2).last = y.2.last :=
      Nat.max_eq_right (hpt_y ▸ Nat.le_of_lt hlt)
    have hrev_keep : ((hullInterval current.1 [y.1], current.2.join y.2) :: doneRev).IsChain
        (fun a b => b.2.last = a.2.first) := by
      cases doneRev with
      | nil => exact List.isChain_singleton _
      | cons b tl =>
        obtain ⟨hcb, hbt⟩ := List.isChain_cons_cons.mp hrev
        exact List.isChain_cons_cons.mpr ⟨by simpa [hcur_join_first] using hcb, hbt⟩
    simp only [priceRuns.walk]
    cases rangeStep prev.1 y.1 with
    | none =>
      exact ih y (hullInterval current.1 [y.1], current.2.join y.2) first dir doneRev
        hpt_y hpt_ys htail hcur_join_last hrev_keep
    | some d =>
      dsimp only
      split
      · exact ih y (hullInterval prev.1 [y.1], prev.2.join y.2) first (some d) (current :: doneRev)
          hpt_y hpt_ys htail hprev_join_last
          (List.isChain_cons_cons.mpr ⟨hprev_join_first.symm, hrev⟩)
      · exact ih y (hullInterval current.1 [y.1], current.2.join y.2)
          (first.orElse fun _ => some d) (some d) doneRev
          hpt_y hpt_ys htail hcur_join_last hrev_keep

private theorem ofPeriod_seed (n : ℕ+) (s : EmaSeed) :
    (EmaParams.ofPeriod n s).seed = s := rfl

private theorem ofPeriod_alpha (n : ℕ+) (s : EmaSeed) :
    (EmaParams.ofPeriod n s).alpha = 2 / ((n.val : ℚ) + 1) := rfl

private theorem mix_self (a c : ℚ) : (1 - a) * c + a * c = c := by
  ring

private theorem macdSeq_fineZero_eq_zero (fast slow sig : ℕ+) (hOrder : fast < slow) (t : ℕ) :
    macdSeq (MacdParams.firstValue fast slow sig hOrder) fineZero t = ⟨0, 0, 0⟩ := by
  unfold macdSeq MacdParams.firstValue fineZero
  dsimp only [EmaParams.init, ofPeriod_seed]
  rw [sub_self]
  have hrec : ∀ n : ℕ,
      Nat.rec (motive := fun _ => ℚ × ℚ × ℚ) (0, 0, 0)
        (fun _ state =>
          let pf := EmaParams.ofPeriod fast .firstValue
          let ps := EmaParams.ofPeriod slow .firstValue
          let pd := EmaParams.ofPeriod sig .firstValue
          let f := (1 - pf.alpha) * state.1 + pf.alpha * 0
          let s := (1 - ps.alpha) * state.2.1 + ps.alpha * 0
          (f, s, (1 - pd.alpha) * state.2.2 + pd.alpha * (f - s))) n = (0, 0, 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      dsimp only
      rw [ih]
      simp
  rw [hrec t]
  simp

private theorem macdSeq_fineLeadPulse_closed (k : Nat) (hk : 2 ≤ k)
    (fast slow sig : ℕ+) (hOrder : fast < slow) :
    let p := MacdParams.firstValue fast slow sig hOrder
    let αf := (EmaParams.ofPeriod fast .firstValue).alpha
    let αs := (EmaParams.ofPeriod slow .firstValue).alpha
    let αd := (EmaParams.ofPeriod sig .firstValue).alpha
    macdSeq p (fineLeadPulse k) (k - 1) =
      ⟨αs - αf, αd * (αs - αf), 2 * (1 - αd) * (αs - αf)⟩ := by
  dsimp only
  unfold macdSeq MacdParams.firstValue
  dsimp only [EmaParams.init, ofPeriod_seed]
  have h0 : fineLeadPulse k 0 = 1 := by
    unfold fineLeadPulse
    have hlt : 0 < k - 1 := by omega
    rw [ite_eq_left hlt]
  rw [h0, sub_self]
  have hrec : ∀ n : ℕ, n ≤ k - 2 →
      Nat.rec (motive := fun _ => ℚ × ℚ × ℚ) (1, 1, 0)
        (fun j state =>
          let pf := EmaParams.ofPeriod fast .firstValue
          let ps := EmaParams.ofPeriod slow .firstValue
          let pd := EmaParams.ofPeriod sig .firstValue
          let f := (1 - pf.alpha) * state.1 + pf.alpha * fineLeadPulse k (j + 1)
          let s := (1 - ps.alpha) * state.2.1 + ps.alpha * fineLeadPulse k (j + 1)
          (f, s, (1 - pd.alpha) * state.2.2 + pd.alpha * (f - s))) n = (1, 1, 0) := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      dsimp only
      rw [ih (by omega)]
      have h1 : fineLeadPulse k (n + 1) = 1 := by
        unfold fineLeadPulse
        have hlt : n + 1 < k - 1 := by omega
        rw [ite_eq_left hlt]
      simp only [h1, mix_self, sub_self, mul_zero, add_zero]
  have hk1 : k - 1 = (k - 2) + 1 := by omega
  have hlast : fineLeadPulse k ((k - 2) + 1) = 0 := by
    unfold fineLeadPulse
    have hnot : ¬ (k - 2) + 1 < k - 1 := by omega
    rw [ite_eq_right hnot]
  rw [hk1]
  dsimp only
  rw [hrec (k - 2) le_rfl, hlast]
  congr 1 <;> ring

private theorem ofPeriod_alpha_lt_of_lt {fast slow : ℕ+} (hOrder : fast < slow) :
    (EmaParams.ofPeriod slow .firstValue).alpha < (EmaParams.ofPeriod fast .firstValue).alpha := by
  rw [ofPeriod_alpha, ofPeriod_alpha]
  have hfs : (fast.val : ℚ) < (slow.val : ℚ) := by exact_mod_cast hOrder
  have hf1 : (1 : ℚ) ≤ (fast.val : ℚ) := by exact_mod_cast fast.pos
  have hs1 : (1 : ℚ) ≤ (slow.val : ℚ) := by exact_mod_cast slow.pos
  have hfpos : (0 : ℚ) < (fast.val : ℚ) + 1 := by linarith
  have hspos : (0 : ℚ) < (slow.val : ℚ) + 1 := by linarith
  rw [div_lt_div_iff₀ hspos hfpos]
  linarith

end PrivateHelpers

public section

/-! ## 四种基底产出方向交替区间序列及各自强性质 -/

section Item1Alternating

variable {P : Type u} [LinearOrder P]

/-- 对任意基底实例 `b : BaseInterface tag P` 与输入 `x : b.Input`，
由输出类型 `BaseOutput` 所含 `AltSeq` 的 `alternating` 字段直接得其相邻段方向 `dir` 相反（类型层投影，不依赖额外接口律）。 -/
theorem baseInterface_output_alternating {tag : BaseTag} (b : BaseInterface tag P) (x : b.Input) :
    ((b.build x).seq.items).IsChain (fun a c => a.dir ≠ c.dir) :=
  (b.build x).seq.alternating

/-- 若交替序列满足 `HasStrictPriceDir`，则其相邻段由 `entry`、
`exit` 派生的净价格方向 `priceDir?` 互不相等（两价是否为真实端价取决于该 `AltSeq` 的构造来源）。 -/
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

/-- 对任意带来源跨度的区间列 `xs`，`priceRuns xs` 满足 `HasStrictPriceDir`，即每一段由 `entry`、
`exit` 派生的 `priceDir?` 等于所标方向 `dir`（`priceRuns` 经 `alternateRanges` 以包络两端代填 `entry` 与 `exit`，
非观测真实端价）。 -/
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

/-- 对任意初始包含策略与原始 K 线列，`fractalDirectBase` 的输出同时满足
`HasStrictPriceDir`、`IsZigzagAlt` 与 `HasJoinedEndpoints`。 -/
theorem fractalDirectBase_strictPriceDir_zigzag_joined (policy : InitIncludePolicy)
    (xs : List (Bar P)) :
    let s := ((fractalDirectBase policy).build xs).seq
    HasStrictPriceDir s ∧ IsZigzagAlt s ∧ HasJoinedEndpoints s := by
  dsimp only [fractalDirectBase]
  have hbars := Chan.Proofs.KlineBasics.klineNormalize_adjacent_strict policy xs
  have hfs : (scanLocalFractals (klineNormalize policy xs)).IsChain fractalStep :=
    scanFractalsFrom_isChain_fractalStep (klineNormalize policy xs) 0 hbars
  have halt : (scanLocalFractals (klineNormalize policy xs)).IsChain (fun a b => a.kind ≠ b.kind) :=
    hfs.imp fun _ _ h => by rcases h with ⟨ha, hb, _⟩ | ⟨ha, hb, _⟩ <;> simp [ha, hb]
  have hpiv : directPivots (scanLocalFractals (klineNormalize policy xs)) =
      scanLocalFractals (klineNormalize policy xs) :=
    directPivots_eq_of_alternating _ halt
  rw [hpiv]
  cases hscan : scanLocalFractals (klineNormalize policy xs) with
  | nil =>
    dsimp only
    exact ⟨(fun _ hx => by cases hx), (fun _ hp => by simp at hp), (fun _ hp => by simp at hp)⟩
  | cons a rest =>
    dsimp only
    rw [hscan] at hfs
    have hzig : IsZigzagAlt (alternateRanges (if a.kind = .bottom then .up else .down)
        (((a :: rest).zip rest).map mkFractalRun)).1 :=
      (fractal_runs_zigzag_and_head rest a hfs).1
    have hstrict : HasStrictPriceDir (alternateRanges (if a.kind = .bottom then .up else .down)
        (((a :: rest).zip rest).map mkFractalRun)).1 := by
      apply alternateRanges_strictPriceDir
      intro r hr
      obtain ⟨xy, hxy, rfl⟩ := List.mem_map.mp hr
      have hstep := zip_tail_of_isChain hfs xy (by simpa using hxy)
      rcases hstep with ⟨_, _, hlt⟩ | ⟨_, _, hlt⟩
      · simp [mkFractalRun, min_eq_left hlt.le, max_eq_right hlt.le, hlt]
      · simp [mkFractalRun, min_eq_right hlt.le, max_eq_left hlt.le, hlt]
    exact ⟨hstrict, hzig, alternateRanges_joined_of_zigzag _ _ hzig⟩

/-- 对任意初始包含策略与原始 K 线列，`klineOverlapBase` 的输出同时满足
`HasStrictPriceDir`、`IsZigzagAlt` 与 `HasJoinedEndpoints`。 -/
theorem klineOverlapBase_strictPriceDir_zigzag_joined (policy : InitIncludePolicy)
    (xs : List (Bar P)) :
    let s := ((klineOverlapBase policy).build xs).seq
    HasStrictPriceDir s ∧ IsZigzagAlt s ∧ HasJoinedEndpoints s := by
  dsimp only [klineOverlapBase]
  have hbars := Chan.Proofs.KlineBasics.klineNormalize_adjacent_strict policy xs
  have hchain : ((klineNormalize policy xs).map fun b => (b.range, b.source)).IsChain
      (fun u v => stepOk u.1 v.1) :=
    List.isChain_map_of_isChain (fun b => (b.range, b.source))
      (fun _ _ h => by rcases h with hu | hd; exact Or.inl hu; exact Or.inr (Or.inl hd)) hbars
  have hzj := priceRuns_zigzag_of_stepOk _ hchain
  exact ⟨priceRuns_strictPriceDir _, hzj.1, hzj.2⟩

/-- 对任意时间戳严格递增的逐笔成交序列 `ts`，`tickBase` 的输出同时满足 `HasStrictPriceDir`、
`IsZigzagAlt`、`HasJoinedEndpoints`，且相邻两段的来源跨度首尾相接。 -/
theorem tickBase_strictPriceDir_zigzag_joined_spans
    (ts : (tickBase (P := P)).Input) :
    let s := (tickBase.build ts).seq
    HasStrictPriceDir s ∧ IsZigzagAlt s ∧ HasJoinedEndpoints s ∧
      (∀ p ∈ s.items.zip s.items.tail, p.1.source.last = p.2.source.first) := by
  dsimp only [tickBase]
  set f : Tick P → Bar P × Span := fun t =>
    (⟨t.price, t.price, le_rfl⟩, ⟨t.time, t.time, Nat.le_refl _⟩)
  have hstep : (ts.val.map f).IsChain (fun u v => stepOk u.1 v.1) := by
    have hall : ∀ (l : List (Tick P)), (l.map f).IsChain (fun u v => stepOk u.1 v.1) := by
      intro l
      induction l with
      | nil => exact .nil
      | cons a rest ih =>
        cases rest with
        | nil => exact List.isChain_singleton _
        | cons b tl =>
          refine List.isChain_cons_cons.mpr ⟨?_, ih⟩
          rcases lt_trichotomy a.price b.price with hlt | heq | hgt
          · exact Or.inl ⟨hlt, hlt⟩
          · exact Or.inr (Or.inr (by simp [f, heq]))
          · exact Or.inr (Or.inl ⟨hgt, hgt⟩)
    exact hall ts.val
  have hzj := priceRuns_zigzag_of_stepOk (ts.val.map f) hstep
  refine ⟨priceRuns_strictPriceDir _, hzj.1, hzj.2, ?_⟩
  have htime : (ts.val.map f).IsChain (fun u v => u.2.last < v.2.first) :=
    List.isChain_map_of_isChain f (fun _ _ h => h) ts.property
  have hpt : ∀ y ∈ ts.val.map f, y.2.first = y.2.last := by
    intro y hy
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hy
    rfl
  cases hmap : ts.val.map f with
  | nil =>
    intro p hp
    simp [priceRuns] at hp
  | cons a rest =>
    rw [hmap] at htime hpt
    unfold priceRuns
    dsimp only
    generalize hw : priceRuns.walk a a none none [] rest = res
    cases hf : res.1 with
    | none =>
      intro p hp
      simp at hp
    | some fd =>
      apply zip_tail_of_isChain (R := fun (a b : Seg P) => a.source.last = b.source.first)
      apply alternateRanges_source_chain
      have hsp := priceRuns_walk_spans a a none none [] rest
        (hpt a List.mem_cons_self)
        (fun y hy => hpt y (List.mem_cons_of_mem a hy))
        htime rfl (List.isChain_singleton a)
      rw [hw] at hsp
      exact List.isChain_reverse.mpr hsp

end Item1Alternating

/-! ## 四种基底的空输入行为与同标签级别序 -/

section Item2BaseInterface

variable {P : Type u} [LinearOrder P]

/-- 对任意参数 `policy`、`r`、`start`、`cfg`，四种基底在空输入上调用 `build` 得到的输出段列均为空（`seq.items = []`）。 -/
theorem fourBases_empty_input_nil (policy : InitIncludePolicy) (r : PenRule)
    (start : Nat) (cfg : SegRuleConfig) :
    ((segmentBase (P := P) policy r start cfg).build []).seq.items = [] ∧
    ((fractalDirectBase (P := P) policy).build []).seq.items = [] ∧
    ((klineOverlapBase (P := P) policy).build []).seq.items = [] ∧
    ((tickBase (P := P)).build ⟨[], .nil⟩).seq.items = [] := by
  refine ⟨?_, rfl, rfl, rfl⟩
  have hseg := Chan.Proofs.SegLand.segmentBase_eq_nil_of_le (P := P) policy r start cfg []
    (Nat.zero_le start)
  rw [hseg]

/-- 同基底标签下的 `BaseLevel.atMost` 满足自反性、传递性与反对称性。 -/
theorem baseLevel_atMost_preorder {tag : BaseTag} (a b c : BaseLevel tag) :
    BaseLevel.atMost a a = true ∧
    (BaseLevel.atMost a b = true → BaseLevel.atMost b c = true → BaseLevel.atMost a c = true) ∧
    (BaseLevel.atMost a b = true → BaseLevel.atMost b a = true → a = b) := by
  cases a with | mk da =>
  cases b with | mk db =>
  cases c with | mk dc =>
  simp only [BaseLevel.atMost, decide_eq_true_eq, BaseLevel.mk.injEq]
  exact ⟨Nat.le_refl da, Nat.le_trans, Nat.le_antisymm⟩

end Item2BaseInterface

/-! ## 四种基底输出代入局部规范分解塔定理的特例 -/

section Item3CoreBridgeAndInstances

variable {P : Type u} [LinearOrder P]

/-- 将对任意 `AltSeq` 成立的 `Chan.Proofs.CanonicalTower.localCanonical_carry_param_eq` 直接代入 `segmentBase` 的输出段列：对任意 `policy`、
`r`、`start`、`cfg`、`p : CarryNineParams`、`dir : CoarseDirPolicy` 与 K 线列 `xs`，
`LocalCanonicalDecomp (carryNineRule p) dir ((segmentBase policy r start cfg).build xs).seq` 存在且对象唯一。 -/
theorem segmentBase_localCanonical_carry_eq (policy : InitIncludePolicy) (r : PenRule)
    (start : Nat) (cfg : SegRuleConfig) (p : CarryNineParams) (dir : CoarseDirPolicy)
    (xs : List (Bar P)) :
    ∃ a : LocalCanonicalDecomp (carryNineRule p) dir ((segmentBase policy r start cfg).build xs).seq,
      ∀ c : LocalCanonicalDecomp (carryNineRule p) dir ((segmentBase policy r start cfg).build xs).seq,
        a = c :=
  localCanonical_carry_param_eq p

/-- 将对任意 `AltSeq` 成立的 `Chan.Proofs.CanonicalTower.localCanonical_carry_param_eq` 直接代入 `fractalDirectBase` 的输出段列：对任意 `policy`、
`p : CarryNineParams`、`dir : CoarseDirPolicy` 与 K 线列 `xs`，
`LocalCanonicalDecomp (carryNineRule p) dir ((fractalDirectBase policy).build xs).seq` 存在且对象唯一。 -/
theorem fractalDirectBase_localCanonical_carry_eq (policy : InitIncludePolicy)
    (p : CarryNineParams) (dir : CoarseDirPolicy) (xs : List (Bar P)) :
    ∃ a : LocalCanonicalDecomp (carryNineRule p) dir ((fractalDirectBase policy).build xs).seq,
      ∀ c : LocalCanonicalDecomp (carryNineRule p) dir ((fractalDirectBase policy).build xs).seq,
        a = c :=
  localCanonical_carry_param_eq p

/-- 将对任意 `AltSeq` 成立的 `Chan.Proofs.CanonicalTower.localCanonical_carry_param_eq` 直接代入 `klineOverlapBase` 的输出段列：对任意 `policy`、
`p : CarryNineParams`、`dir : CoarseDirPolicy` 与 K 线列 `xs`，
`LocalCanonicalDecomp (carryNineRule p) dir ((klineOverlapBase policy).build xs).seq` 存在且对象唯一。 -/
theorem klineOverlapBase_localCanonical_carry_eq (policy : InitIncludePolicy)
    (p : CarryNineParams) (dir : CoarseDirPolicy) (xs : List (Bar P)) :
    ∃ a : LocalCanonicalDecomp (carryNineRule p) dir ((klineOverlapBase policy).build xs).seq,
      ∀ c : LocalCanonicalDecomp (carryNineRule p) dir ((klineOverlapBase policy).build xs).seq,
        a = c :=
  localCanonical_carry_param_eq p

/-- 将对任意 `AltSeq` 成立的 `Chan.Proofs.CanonicalTower.localCanonical_carry_param_eq` 直接代入 `tickBase` 的输出段列：对任意 `p : CarryNineParams`、
`dir : CoarseDirPolicy` 与时间戳严格递增的逐笔成交序列 `ts`，
`LocalCanonicalDecomp (carryNineRule p) dir (tickBase.build ts).seq` 存在且对象唯一。 -/
theorem tickBase_localCanonical_carry_eq (p : CarryNineParams) (dir : CoarseDirPolicy)
    (ts : (tickBase (P := P)).Input) :
    ∃ a : LocalCanonicalDecomp (carryNineRule p) dir (tickBase.build ts).seq,
      ∀ c : LocalCanonicalDecomp (carryNineRule p) dir (tickBase.build ts).seq,
        a = c :=
  localCanonical_carry_param_eq p

end Item3CoreBridgeAndInstances

/-! ## `Chan.Proxy.macdSeq` 上的跨周期同粗收盘分离 -/

section Item5ProxyMacdSeparation

/-- 对任意周期倍数 `k ≥ 2` 与零基粗周期下标 `m`，
本文件定义的细周期价格序列 `fineZero` 与 `fineLeadPulse k` 按 `coarseClose k` 采样的值相等。 -/
theorem coarseClose_fineZero_eq_fineLeadPulse (k : Nat) (hk : 2 ≤ k) (m : Nat) :
    coarseClose k fineZero m = coarseClose k (fineLeadPulse k) m := by
  have hnot : ¬ k * m + (k - 1) < k - 1 := by
    have _ : 0 < k := Nat.lt_of_lt_of_le (by decide) hk
    omega
  simp only [coarseClose, fineZero, fineLeadPulse]
  rw [ite_eq_right hnot]

/-- 对任意 `k ≥ 2` 与满足 `fast < slow` 的正周期首值播种参数 `p := MacdParams.firstValue fast slow sig hOrder`（不覆盖非首值播种），
在零基时刻 `k - 1`（即 `coarseClose k` 下首根粗周期收盘时刻），`Chan.Proxy.macdSeq` 对 `fineZero` 的 `dif` 为 `0`，
对 `fineLeadPulse k` 的 `dif` 严格小于 `0`。 -/
theorem proxy_macdSeq_dif_separates_on_same_coarseClose (k : Nat) (hk : 2 ≤ k)
    (fast slow sig : ℕ+) (hOrder : fast < slow) :
    let p := MacdParams.firstValue fast slow sig hOrder
    (macdSeq p fineZero (k - 1)).dif = 0 ∧
      (macdSeq p (fineLeadPulse k) (k - 1)).dif < 0 := by
  dsimp only
  rw [macdSeq_fineZero_eq_zero fast slow sig hOrder (k - 1),
    macdSeq_fineLeadPulse_closed k hk fast slow sig hOrder]
  exact ⟨rfl, sub_neg.mpr (ofPeriod_alpha_lt_of_lt hOrder)⟩

/-- 对任意 `k ≥ 2` 与满足 `fast < slow` 且 `1 < sig` 的正周期首值播种参数 `p := MacdParams.firstValue fast slow sig hOrder`（不覆盖非首值播种），
在零基时刻 `k - 1`（即 `coarseClose k` 下首根粗周期收盘时刻），`Chan.Proxy.macdSeq` 对 `fineZero` 的 `hist` 为 `0`，
对 `fineLeadPulse k` 的 `hist` 严格小于 `0`。 -/
theorem proxy_macdSeq_hist_separates_on_same_coarseClose (k : Nat) (hk : 2 ≤ k)
    (fast slow sig : ℕ+) (hOrder : fast < slow) (hsig : 1 < sig) :
    let p := MacdParams.firstValue fast slow sig hOrder
    (macdSeq p fineZero (k - 1)).hist = 0 ∧
      (macdSeq p (fineLeadPulse k) (k - 1)).hist < 0 := by
  dsimp only
  rw [macdSeq_fineZero_eq_zero fast slow sig hOrder (k - 1),
    macdSeq_fineLeadPulse_closed k hk fast slow sig hOrder]
  refine ⟨rfl, ?_⟩
  have hdif : (EmaParams.ofPeriod slow .firstValue).alpha -
      (EmaParams.ofPeriod fast .firstValue).alpha < 0 :=
    sub_neg.mpr (ofPeriod_alpha_lt_of_lt hOrder)
  have hαd : (EmaParams.ofPeriod sig .firstValue).alpha < 1 := by
    rw [ofPeriod_alpha]
    have hs1 : (1 : ℚ) < (sig.val : ℚ) := by exact_mod_cast hsig
    have hpos : (0 : ℚ) < (sig.val : ℚ) + 1 := by linarith
    rw [div_lt_iff₀ hpos]
    linarith
  have hpos : (0 : ℚ) < 2 * (1 - (EmaParams.ofPeriod sig .firstValue).alpha) := by linarith
  exact mul_neg_of_pos_of_neg hpos hdif

/-- 对任意周期倍数 `k ≥ 2`、
满足 `fast < slow` 的首值播种细周期参数 `MacdParams.firstValue fast slow sig hOrder`（不覆盖细周期非首值播种）与任意粗周期参数 `q : MacdParams`（周期与播种方式均不限），
不存在如下恒等关系：对所有细周期价格序列 `price` 与零基粗周期下标 `m`，
`Chan.Proxy.macdSeq` 在细周期时刻 `k * m + (k - 1)` 的读数等于在粗周期收盘序列 `coarseClose k price` 上以 `q` 计算于零基下标 `m` 处的读数。
本条仅在 `coarseClose` 粗周期读数、首值播种细周期参数与逐点相等口径下给出否定。 -/
theorem proxy_fine_macd_ne_coarse_macd (k : Nat) (hk : 2 ≤ k)
    (fast slow sig : ℕ+) (hOrder : fast < slow) (q : MacdParams) :
    ¬ ∀ price : ℕ → ℚ, ∀ m : ℕ,
      macdSeq (MacdParams.firstValue fast slow sig hOrder) price (k * m + (k - 1)) =
        macdSeq q (coarseClose k price) m := by
  intro hall
  have hcc : coarseClose k fineZero = coarseClose k (fineLeadPulse k) :=
    funext (coarseClose_fineZero_eq_fineLeadPulse k hk)
  have heq0 := hall fineZero 0
  have heq1 := hall (fineLeadPulse k) 0
  simp only [Nat.mul_zero, Nat.zero_add] at heq0 heq1
  have hsame : macdSeq (MacdParams.firstValue fast slow sig hOrder) fineZero (k - 1) =
      macdSeq (MacdParams.firstValue fast slow sig hOrder) (fineLeadPulse k) (k - 1) := by
    rw [heq0, heq1, hcc]
  have hdif : (macdSeq (MacdParams.firstValue fast slow sig hOrder) fineZero (k - 1)).dif =
      (macdSeq (MacdParams.firstValue fast slow sig hOrder) (fineLeadPulse k) (k - 1)).dif :=
    congrArg MacdPoint.dif hsame
  obtain ⟨hz, hlt⟩ := proxy_macdSeq_dif_separates_on_same_coarseClose k hk fast slow sig hOrder
  rw [hz] at hdif
  rw [← hdif] at hlt
  exact lt_irrefl 0 hlt

end Item5ProxyMacdSeparation

end

end Chan.Proofs.BaseInstanceBasics
