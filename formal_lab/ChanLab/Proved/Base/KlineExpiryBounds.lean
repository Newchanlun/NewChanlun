module

public import Chan.Defs.Base.Instance
import Chan.Proofs.KlineBasics
public import Chan.Proofs.PenBridge
import Chan.Proofs.PenInvariantsBase
import Chan.Proofs.PenInvariantsDecomp
import Chan.Proofs.SegmentBasics

/-!
# 期权到期日下界：三种笔规则下基底段的原始 K 线数下界、紧性样例与无上界（#2634 猜想第三批庚 O1）

本模块归入新主题 `Base`（主要依赖主线基底定义 `Chan.Defs.Base` 的包含处理、分型、成笔与划段管线），
针对主线三种笔规则 `oldPenRule`、`newPenRule`、`sixBarPenRule`，完整打通从原始 K 线列 `raw : List (Bar P)`
经 `klineNormalize`、`parsePens`、`segmentTrace` 到 `segmentBase` 产出的 `AltSeq P` 的接线，证明：

1. **单笔原始 K 线跨度下界**（`pen_source_span_lower_bound`）：
   由 `parsePens r (klineNormalize policy raw) tie` 产出的任意一笔 `p`，其原始跨度 `p.source` 满足
   `p.source.first + max r.minMergedSpan (r.minRawSpan + 1) ≤ p.source.last`，即含两端至少覆盖
   - `oldPenRule`：5 根原始 K 线（极值步进 `≥ 4`）；
   - `newPenRule`：5 根原始 K 线（极值步进 `≥ 4`）；
   - `sixBarPenRule`：6 根原始 K 线（极值步进 `≥ 5`）。
2. **单基底段原始 K 线跨度下界与最小总长**（`segmentBase_seg_span_lower_bound`、`segmentBase_nonempty_raw_length_ge`）：
   任意 `seg ∈ ((segmentBase policy r start cfg).build raw).seq.items` 由至少 3 支相连笔构成，
   其原始跨度 `seg.source` 满足 `seg.source.first + 3 * max r.minMergedSpan (r.minRawSpan + 1) ≤ seg.source.last`，
   即单段含两端至少覆盖：
   - `oldPenRule`：13 根原始 K 线（极值步进 `≥ 12`），产出至少 1 段所需原始 K 线总数 `raw.length ≥ 15`（含首左翼与末右翼）；
   - `newPenRule`：13 根原始 K 线（极值步进 `≥ 12`），`raw.length ≥ 15`；
   - `sixBarPenRule`：16 根原始 K 线（极值步进 `≥ 15`），`raw.length ≥ 18`。
3. **连续 `L` 个基底段的原始 K 线推进下界**（`segmentBase_consecutive_span_lower_bound`）：
   `segmentTrace` 输出的相邻基底段在原始笔列坐标与原始 K 线坐标上单调衔接（`s₁.source.last ≤ s₂.source.first`），
   故任意连续 `L` 个基底段净推进原始 K 线数至少 `12 * L`（`oldPenRule`/`newPenRule`）或 `15 * L`（`sixBarPenRule`）。
   结合第二批已证切点确认的段数延迟下界 `L ∈ {0, 1, 2, 4}`，得出各块型对应的最短到期 K 线数下界：
   `0 / 12 / 24 / 48`（`old`/`new`）与 `0 / 15 / 30 / 60`（`sixBar`）。
4. **紧性样例**（`o1_old_new_tight_15_witness`、`o1_sixBar_tight_18_witness`）：
   15 根与 18 根无包含原始 K 线序列在对应规则下精确产出 1 条基底段并取到上述全部下界等号。
5. **无上界定理**（`o1_unbounded_single_segment_raw`）：
   对任意 `N : Nat` 与三条笔规则，通过在第一笔内插入 `N` 根包含 K 线，存在仅产出 1 条基底段
   且该段原始 K 线跨度不小于 `N` 的原始 K 线序列，证明以原始 K 线计的确认延迟没有上界。
-/

namespace ChanLab.Base

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base
open Chan.Proofs.KlineBasics Chan.Proofs.PenBridge Chan.Proofs.PenInvariantsBase
open Chan.Proofs.PenInvariantsDecomp Chan.Proofs.SegmentBasics

universe u

@[expose] public section

/-- 笔规则 `r` 决定的单笔最小原始 K 线极值步进 `Δ(r) = max r.minMergedSpan (r.minRawSpan + 1)`。 -/
def penRawStep (r : PenRule) : Nat :=
  max r.minMergedSpan (r.minRawSpan + 1)

/-- 将点价列表转为无宽原始 K 线 `Bar Nat`。 -/
def mkPtRawBars (ps : List Nat) : List (Bar Nat) :=
  ps.map fun p => ⟨p, p, le_rfl⟩

/-- 15 根无包含原始 K 线：`oldPenRule` 与 `newPenRule` 的单段紧性样例（`source = [1, 13]`）。 -/
def o1TightRaw15 : List (Bar Nat) :=
  mkPtRawBars [2, 0, 1, 2, 3, 5, 4, 3, 2, 1, 2, 3, 4, 6, 5]

/-- 18 根无包含原始 K 线：`sixBarPenRule` 的单段紧性样例（`source = [1, 16]`）。 -/
def o1TightRaw18 : List (Bar Nat) :=
  mkPtRawBars [2, 0, 1, 2, 3, 4, 6, 5, 4, 3, 2, 1, 2, 3, 4, 5, 7, 6]

/-- 含 `N` 根包含 K 线的 15 基干单段无界族（用于 `oldPenRule` 与 `newPenRule`）。 -/
def o1UnboundedRaw15 (N : Nat) : List (Bar Nat) :=
  mkPtRawBars ([2, 0] ++ List.replicate (N + 1) 1 ++ [2, 3, 5, 4, 3, 2, 1, 2, 3, 4, 6, 5])

/-- 含 `N` 根包含 K 线的 18 基干单段无界族（用于 `sixBarPenRule`）。 -/
def o1UnboundedRaw18 (N : Nat) : List (Bar Nat) :=
  mkPtRawBars ([2, 0] ++ List.replicate (N + 1) 1 ++ [2, 3, 4, 6, 5, 4, 3, 2, 1, 2, 3, 4, 5, 7, 6])

end

public section

/-! ## 辅助引理：归并跨度链与分型极值步进 -/

theorem source_chain_gap {P : Type u} [LinearOrder P] (ms : List (MergedBar P))
    (hch : ms.IsChain (fun a b => a.source.last + 1 = b.source.first)) :
    ∀ {i j : Nat} (hi : i < ms.length) (hj : j < ms.length),
      i < j → ms[i].source.last + (j - i) ≤ ms[j].source.first := by
  intro i j hi hj hlt
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  induction d with
  | zero =>
    have hstep := List.isChain_iff_getElem.mp hch i (by omega)
    simpa using Nat.le_of_eq hstep
  | succ d ih =>
    have hmid : i + d + 1 < ms.length := by omega
    have hprev := ih hmid (by omega)
    have hstep := List.isChain_iff_getElem.mp hch (i + d + 1) (by omega)
    have hord := ms[i + d + 1].source.ordered
    have heq : i + (d + 1) + 1 = i + d + 1 + 1 := by omega
    simp only [heq]
    omega

theorem source_last_le_of_chain {P : Type u} [LinearOrder P] (ms : List (MergedBar P))
    (hch : ms.IsChain (fun a b => a.source.last + 1 = b.source.first)) :
    ∀ {i j : Nat} (hi : i < ms.length) (hj : j < ms.length),
      i ≤ j → ms[i].source.last ≤ ms[j].source.last := by
  intro i j hi hj hle
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have hgap := source_chain_gap ms hch hi hj hlt
    have hord := ms[j].source.ordered
    omega

theorem extremeAt_in_middle_source {P : Type u} [LinearOrder P]
    (policy : InitIncludePolicy) (raw : List (Bar P))
    {f : LocalFractal P} (hf : f ∈ scanLocalFractals (klineNormalize policy raw)) :
    f.middle.source.first ≤ f.extremeAt ∧ f.extremeAt ≤ f.middle.source.last ∧
    1 ≤ f.extremeAt ∧ f.extremeAt + 1 < raw.length := by
  set ms := klineNormalize policy raw
  have hget := scanLocalFractals_bars_getElem? ms hf
  have hch : ms.IsChain (fun a b => a.source.last + 1 = b.source.first) :=
    klineNormalize_source_chain policy raw
  have hlt2 : f.first + 2 < ms.length := by
    by_contra h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
    cases hget.2.2
  have hl_eq : ms[f.first]'(by omega) = f.left := by
    have h := hget.1; rw [List.getElem?_eq_getElem (by omega)] at h; exact Option.some.inj h
  have hm_eq : ms[f.first + 1]'(by omega) = f.middle := by
    have h := hget.2.1; simp only [LocalFractal.center] at h
    rw [List.getElem?_eq_getElem (by omega)] at h; exact Option.some.inj h
  have hr_eq : ms[f.first + 2]'hlt2 = f.right := by
    have h := hget.2.2; rw [List.getElem?_eq_getElem hlt2] at h; exact Option.some.inj h
  have hmem : f.middle ∈ ms := List.mem_of_getElem? hget.2.1
  have hrange : f.middle.source.first ≤ f.extremeAt ∧ f.extremeAt ≤ f.middle.source.last := by
    cases hk : f.kind with
    | top =>
      have hh := klineNormalize_highAt policy raw f.middle hmem
      simp [LocalFractal.extremeAt, hk, hh.1, hh.2.1]
    | bottom =>
      have hl := klineNormalize_lowAt policy raw f.middle hmem
      simp [LocalFractal.extremeAt, hk, hl.1, hl.2.1]
  have hstep1 := List.isChain_iff_getElem.mp hch f.first (by omega)
  change ms[f.first].source.last + 1 = ms[f.first + 1].source.first at hstep1
  rw [hl_eq, hm_eq] at hstep1
  have hstep2 := List.isChain_iff_getElem.mp hch (f.first + 1) (by omega)
  change ms[f.first + 1].source.last + 1 = ms[f.first + 2].source.first at hstep2
  rw [hm_eq, hr_eq] at hstep2
  have hlast_idx : ms.length - 1 < ms.length := by omega
  have hle_last := source_last_le_of_chain ms hch hlt2 hlast_idx (by omega)
  have hgetLast : ms.getLast? = some ms[ms.length - 1] := by
    rw [List.getLast?_eq_getElem?]; simp [hlast_idx]
  have hlast_eq := klineNormalize_getLast_source policy raw _ hgetLast
  have hord_r := f.right.source.ordered
  rw [hr_eq] at hle_last
  exact ⟨hrange.1, hrange.2, by omega, by omega⟩

theorem validPenPair_extremeAt_step {P : Type u} [LinearOrder P]
    (policy : InitIncludePolicy) (r : PenRule) (raw : List (Bar P))
    {a b : LocalFractal P}
    (ha : a ∈ scanLocalFractals (klineNormalize policy raw))
    (hb : b ∈ scanLocalFractals (klineNormalize policy raw))
    (hvp : ValidPenPair r (klineNormalize policy raw) a b) :
    a.extremeAt + penRawStep r ≤ b.extremeAt := by
  set ms := klineNormalize policy raw
  have hraw_span : a.extremeAt + 1 + r.minRawSpan ≤ b.extremeAt := hvp.2.2.2.1
  have hm_span : a.center + r.minMergedSpan ≤ b.center := hvp.2.2.1
  have hsep : a.first + 3 ≤ b.first := hvp.2.1
  have ha_get := (scanLocalFractals_bars_getElem? ms ha).2.1
  have hb_get := (scanLocalFractals_bars_getElem? ms hb).2.1
  have ha_lt : a.center < ms.length := by
    by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at ha_get; cases ha_get
  have hb_lt : b.center < ms.length := by
    by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hb_get; cases hb_get
  have ha_mid : ms[a.center]'ha_lt = a.middle := by
    rw [List.getElem?_eq_getElem ha_lt] at ha_get; exact Option.some.inj ha_get
  have hb_mid : ms[b.center]'hb_lt = b.middle := by
    rw [List.getElem?_eq_getElem hb_lt] at hb_get; exact Option.some.inj hb_get
  have hlt_c : a.center < b.center := by simp only [LocalFractal.center]; omega
  have hgap := source_chain_gap ms (klineNormalize_source_chain policy raw) ha_lt hb_lt hlt_c
  rw [ha_mid, hb_mid] at hgap
  have ha_ext := extremeAt_in_middle_source policy raw ha
  have hb_ext := extremeAt_in_middle_source policy raw hb
  unfold penRawStep
  omega

theorem connectPivots_mem_validPair {P : Type u} [LinearOrder P]
    (r : PenRule) (bars : List (MergedBar P))
    (a : RetainedFractal P) (xs : List (LocalFractal P))
    (hch : (a.pivot :: xs).IsChain (ValidPenPair r bars))
    (hsub : ∀ f ∈ a.pivot :: xs, f ∈ scanLocalFractals bars) :
    ∀ p ∈ connectPivots a xs,
      p.start.pivot ∈ scanLocalFractals bars ∧
      p.stop.pivot ∈ scanLocalFractals bars ∧
      ValidPenPair r bars p.start.pivot p.stop.pivot := by
  induction xs generalizing a with
  | nil =>
    intro p hp; simp [connectPivots] at hp
  | cons b bs ih =>
    obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hch
    have hsep : a.pivot.kind ≠ b.kind ∧ a.pivot.first + 3 ≤ b.first := ⟨hab.1, hab.2.1⟩
    intro p hp
    simp only [connectPivots, dite_eq_left hsep, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact ⟨hsub a.pivot (by simp), hsub b (by simp), hab⟩
    · exact ih ⟨b, some a.pivot, by simpa using hsep⟩ htail
        (fun f hf => hsub f (List.mem_cons_of_mem _ hf)) p hp'

theorem foldl_join_pen_source {P : Type u} [LinearOrder P]
    (h0 : Nat) (ps : List (Pen P)) (e0 : Nat)
    (hle0 : h0 ≤ e0)
    (hhead : ∀ q ∈ ps.head?, q.start.pivot.extremeAt = e0)
    (hstep : ∀ p ∈ ps, p.start.pivot.extremeAt ≤ p.stop.pivot.extremeAt)
    (hlink : ps.IsChain (fun x y => x.stop.pivot = y.start.pivot)) :
    (ps.foldl (fun (sp : Span) p => sp.join p.source) (⟨h0, e0, hle0⟩ : Span)).first = h0 ∧
    (ps.foldl (fun (sp : Span) p => sp.join p.source) (⟨h0, e0, hle0⟩ : Span)).last =
      match ps.getLast? with | none => e0 | some lp => lp.stop.pivot.extremeAt := by
  induction ps generalizing e0 with
  | nil => simp
  | cons q qs ih =>
    have hq_start : q.start.pivot.extremeAt = e0 := hhead q (by simp)
    have hq_ord : q.start.pivot.extremeAt ≤ q.stop.pivot.extremeAt := hstep q (by simp)
    have hq_src : q.source = ⟨e0, q.stop.pivot.extremeAt, by omega⟩ := by
      unfold Pen.source
      simp [hq_start, Nat.min_eq_left (by omega : e0 ≤ q.stop.pivot.extremeAt),
        Nat.max_eq_right (by omega : e0 ≤ q.stop.pivot.extremeAt)]
    have hjoin : (⟨h0, e0, hle0⟩ : Span).join q.source = ⟨h0, q.stop.pivot.extremeAt, by omega⟩ := by
      rw [hq_src]; unfold Span.join
      simp [Nat.min_eq_left hle0, Nat.max_eq_right (by omega : e0 ≤ q.stop.pivot.extremeAt)]
    simp only [List.foldl_cons, hjoin]
    have hqs_head : ∀ r ∈ qs.head?, r.start.pivot.extremeAt = q.stop.pivot.extremeAt := by
      intro r hr
      cases qs with
      | nil => simp at hr
      | cons r0 rs =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hr
        subst hr
        have h1 := (List.isChain_cons_cons.mp hlink).1
        rw [h1]
    have hqs_link : qs.IsChain (fun x y => x.stop.pivot = y.start.pivot) := by
      cases qs with
      | nil => exact .nil
      | cons r0 rs => exact (List.isChain_cons_cons.mp hlink).2
    have hrec := ih q.stop.pivot.extremeAt (by omega) hqs_head
      (fun p hp => hstep p (List.mem_cons_of_mem _ hp)) hqs_link
    cases qs with
    | nil => simp
    | cons r0 rs =>
      rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil r0 rs)]
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil r0 rs)] at hrec
      exact hrec

theorem pen_chain_extremeAt_progress {P : Type u} [LinearOrder P]
    (Δ : Nat) (p0 : Pen P) (ps : List (Pen P))
    (hstep : ∀ p ∈ p0 :: ps, p.start.pivot.extremeAt + Δ ≤ p.stop.pivot.extremeAt)
    (hlink : (p0 :: ps).IsChain (fun x y => x.stop.pivot = y.start.pivot)) :
    p0.start.pivot.extremeAt + (p0 :: ps).length * Δ ≤
      ((p0 :: ps).getLast (List.cons_ne_nil p0 ps)).stop.pivot.extremeAt := by
  induction ps generalizing p0 with
  | nil =>
    have h0 := hstep p0 (by simp)
    simpa using h0
  | cons p1 rest ih =>
    obtain ⟨h01, htail⟩ := List.isChain_cons_cons.mp hlink
    have h0 := hstep p0 (by simp)
    have hrec := ih p1 (fun p hp => hstep p (List.mem_cons_of_mem _ hp)) htail
    rw [← h01] at hrec
    simp only [List.length_cons, List.getLast_cons (List.cons_ne_nil p1 rest)] at hrec ⊢
    rw [Nat.succ_mul]
    omega

theorem segmentOfPens_mem_orig {P : Type u} [LinearOrder P]
    {i : Nat} {reason : Option SegTermKind} {chunk : List (Pen P)} {s : Segment P}
    (h : segmentOfPens i reason chunk = some s) :
    s.a :: s.b :: s.c :: s.more = chunk := by
  unfold segmentOfPens at h
  cases chunk with
  | nil => cases h
  | cons a t1 =>
    cases t1 with
    | nil => cases h
    | cons b t2 =>
      cases t2 with
      | nil => cases h
      | cons c more =>
        simp only at h
        split at h
        · injection h with hs; subst hs; rfl
        · cases h

theorem segment_toSeg_source_exact {P : Type u} [LinearOrder P]
    (s : Segment P)
    (hord : ∀ p ∈ s.a :: s.b :: s.c :: s.more, p.start.pivot.extremeAt ≤ p.stop.pivot.extremeAt) :
    s.toSeg.source.first = s.a.start.pivot.extremeAt ∧
    s.toSeg.source.last = ((s.c :: s.more).getLast (List.cons_ne_nil _ _)).stop.pivot.extremeAt := by
  have ha_ord := hord s.a (by simp)
  have ha_src : s.a.source = ⟨s.a.start.pivot.extremeAt, s.a.stop.pivot.extremeAt, ha_ord⟩ := by
    unfold Pen.source; simp [Nat.min_eq_left ha_ord, Nat.max_eq_right ha_ord]
  have htail_head : ∀ q ∈ (s.b :: s.c :: s.more).head?, q.start.pivot.extremeAt = s.a.stop.pivot.extremeAt := by
    intro q hq
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
    subst hq
    exact congrArg (·.extremeAt) (List.isChain_cons_cons.mp s.chain).1.2.symm
  have htail_link : (s.b :: s.c :: s.more).IsChain (fun x y => x.stop.pivot = y.start.pivot) :=
    ((List.isChain_cons_cons.mp s.chain).2).imp fun _ _ h => h.2
  have hfold := foldl_join_pen_source s.a.start.pivot.extremeAt (s.b :: s.c :: s.more)
    s.a.stop.pivot.extremeAt ha_ord htail_head
    (fun p hp => hord p (List.mem_cons_of_mem _ hp)) htail_link
  unfold Segment.toSeg
  rw [ha_src]
  refine ⟨hfold.1, ?_⟩
  rw [hfold.2]
  have hlast_eq : (s.b :: s.c :: s.more).getLast? = some ((s.c :: s.more).getLast (List.cons_ne_nil _ _)) := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
    simp [List.getLast_cons (List.cons_ne_nil _ _)]
  rw [hlast_eq]

theorem segmentOfPens_extract_indices {P : Type u} [LinearOrder P]
    {orig : List (Pen P)} {s0 len : Nat} {reason : Option SegTermKind} {seg : Segment P}
    (hso : segmentOfPens s0 reason ((orig.drop s0).take len) = some seg) :
    let m := (seg.a :: seg.b :: seg.c :: seg.more).length
    s0 + m ≤ orig.length ∧ m ≤ len ∧
    (∀ (h1 : s0 < orig.length), seg.a = orig[s0]'h1) ∧
    (∀ (h2 : s0 + m - 1 < orig.length),
      (seg.c :: seg.more).getLast (List.cons_ne_nil _ _) = orig[s0 + m - 1]'h2) := by
  intro m
  have heq := segmentOfPens_mem_orig hso
  have hm_eq : m = min len (orig.length - s0) := by
    change (seg.a :: seg.b :: seg.c :: seg.more).length = _
    rw [heq, List.length_take, List.length_drop]
  have hm_ge3 : 3 ≤ m := by
    change 3 ≤ (seg.a :: seg.b :: seg.c :: seg.more).length; simp
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro h1
    have h0 := congrArg (·[0]?) heq
    rw [List.getElem?_cons_zero, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
      Nat.add_zero, List.getElem?_eq_getElem h1] at h0
    exact Option.some.inj h0
  · intro h2
    have hgl : (seg.a :: seg.b :: seg.c :: seg.more).getLast (List.cons_ne_nil _ _) =
        (seg.c :: seg.more).getLast (List.cons_ne_nil _ _) := by
      simp [List.getLast_cons]
    rw [← hgl, List.getLast_eq_getElem]
    have hopt : (seg.a :: seg.b :: seg.c :: seg.more)[m - 1]? = some (orig[s0 + m - 1]'h2) := by
      rw [heq, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
        show s0 + (m - 1) = s0 + m - 1 by omega, List.getElem?_eq_getElem h2]
    have hlt_m : m - 1 < (seg.a :: seg.b :: seg.c :: seg.more).length := by
      change m - 1 < m; omega
    rw [List.getElem?_eq_getElem hlt_m] at hopt
    exact Option.some.inj hopt

theorem option_orElse_eq_some {α : Type _} {o : Option α} {f : Unit → Option α} {x : α}
    (h : o.orElse f = some x) : o = some x ∨ (o = none ∧ f () = some x) := by
  cases o with
  | some a => simp at h; exact Or.inl (by rw [h])
  | none => simp at h; exact Or.inr ⟨rfl, h⟩

theorem segmentTrace_walk_mem_and_span {P : Type u} [LinearOrder P]
    (cfg : SegRuleConfig) (orig : List (Pen P)) (i : Nat) (fuel : Nat) :
    (∀ s ∈ segmentTrace.walk cfg i (orig.drop i) fuel,
      i ≤ s.firstPen ∧
      s.firstPen + (s.a :: s.b :: s.c :: s.more).length ≤ orig.length ∧
      (∀ p ∈ s.a :: s.b :: s.c :: s.more, p ∈ orig) ∧
      (∀ (h1 : s.firstPen < orig.length), s.a = orig[s.firstPen]'h1) ∧
      (∀ (h2 : s.firstPen + (s.a :: s.b :: s.c :: s.more).length - 1 < orig.length),
        (s.c :: s.more).getLast (List.cons_ne_nil _ _) =
          orig[s.firstPen + (s.a :: s.b :: s.c :: s.more).length - 1]'h2)) ∧
    (segmentTrace.walk cfg i (orig.drop i) fuel).IsChain
      (fun s1 s2 => s1.firstPen + (s1.a :: s1.b :: s1.c :: s1.more).length ≤ s2.firstPen) := by
  induction fuel generalizing i with
  | zero => simp [segmentTrace.walk]
  | succ f ih =>
    simp only [segmentTrace.walk]
    cases hns : nextSegment cfg i (orig.drop i) with
    | none => simp
    | some seg =>
      have hseg_so : ∃ len r, segmentOfPens i r ((orig.drop i).take len) = some seg := by
        unfold nextSegment at hns
        cases hdrop : orig.drop i with
        | nil => simp [hdrop] at hns
        | cons a tl =>
          rw [hdrop] at hns
          dsimp only at hns
          rcases option_orElse_eq_some hns with hconf | ⟨_, hfb⟩
          · split at hconf
            · cases hfm : (a :: tl).inits.findSome? atTimeMain with
              | none => rw [hfm] at hconf; cases hconf
              | some tup =>
                rcases tup with ⟨n, r, _, _, _⟩
                rw [hfm] at hconf
                exact ⟨n, some r, hconf⟩
            · obtain ⟨_, n, _, _, hn, _⟩ := List.findSome?_eq_some_iff.mp hconf
              split at hn
              · cases hn
              · cases hsb : segmentBreak cfg a.dir ((a :: tl).take n) ((a :: tl).drop n) with
                | none => rw [hsb] at hn; cases hn
                | some r =>
                  rw [hsb] at hn
                  exact ⟨n, some r, hn⟩
          · obtain ⟨_, n, _, _, hn, _⟩ := List.findSome?_eq_some_iff.mp hfb
            exact ⟨n, none, hn⟩
      obtain ⟨len, r, hso⟩ := hseg_so
      have hfirst : seg.firstPen = i := by
        unfold segmentOfPens at hso
        cases htk : (orig.drop i).take len with
        | nil => simp [htk] at hso
        | cons x1 r1 =>
          cases r1 with
          | nil => simp [htk] at hso
          | cons x2 r2 =>
            cases r2 with
            | nil => simp [htk] at hso
            | cons x3 r3 =>
              simp only [htk] at hso
              split at hso
              · injection hso with hs; subst hs; rfl
              · cases hso
      have hidx := segmentOfPens_extract_indices hso
      have hseg_info : i ≤ seg.firstPen ∧
          seg.firstPen + (seg.a :: seg.b :: seg.c :: seg.more).length ≤ orig.length ∧
          (∀ p ∈ seg.a :: seg.b :: seg.c :: seg.more, p ∈ orig) ∧
          (∀ (h1 : seg.firstPen < orig.length), seg.a = orig[seg.firstPen]'h1) ∧
          (∀ (h2 : seg.firstPen + (seg.a :: seg.b :: seg.c :: seg.more).length - 1 < orig.length),
            (seg.c :: seg.more).getLast (List.cons_ne_nil _ _) =
              orig[seg.firstPen + (seg.a :: seg.b :: seg.c :: seg.more).length - 1]'h2) := by
        refine ⟨by omega, by simpa [hfirst] using hidx.1, ?_, by simpa [hfirst] using hidx.2.2.1,
          by simpa [hfirst] using hidx.2.2.2⟩
        intro p hp
        rw [segmentOfPens_mem_orig hso] at hp
        exact List.mem_of_mem_drop (List.mem_of_mem_take hp)
      dsimp only
      split
      · have hdrop_eq : (orig.drop i).drop (3 + seg.more.length) = orig.drop (i + (3 + seg.more.length)) := by
          rw [List.drop_drop]
        rw [hdrop_eq]
        obtain ⟨ih_mem, ih_ch⟩ := ih (i + (3 + seg.more.length))
        refine ⟨?_, ?_⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact hseg_info
          · have hi' := ih_mem s hs'
            exact ⟨by omega, hi'.2.1, hi'.2.2.1, hi'.2.2.2.1, hi'.2.2.2.2⟩
        · cases htl : segmentTrace.walk cfg (i + (3 + seg.more.length)) (orig.drop (i + (3 + seg.more.length))) f with
          | nil => exact List.isChain_singleton _
          | cons s2 rest =>
            rw [htl] at ih_mem ih_ch
            have hs2 := ih_mem s2 (by simp)
            apply List.isChain_cons_cons.mpr
            refine ⟨?_, ih_ch⟩
            have hlen3 : (seg.a :: seg.b :: seg.c :: seg.more).length = 3 + seg.more.length := by
              simp; omega
            omega
      · exact ⟨fun s hs => by rw [List.mem_singleton.mp hs]; exact hseg_info, List.isChain_singleton _⟩

theorem segmentTrace_walkMain_mem_and_span {P : Type u} [LinearOrder P]
    (orig : List (Pen P)) (pos : Nat → Nat) (hmono : ∀ a b, a ≤ b → pos a ≤ pos b)
    (rest : List (Pen P)) (fuel : Nat) :
    (∀ s ∈ segmentTrace.walkMain orig pos rest fuel,
      pos 0 ≤ s.firstPen ∧
      s.firstPen + (s.a :: s.b :: s.c :: s.more).length ≤ orig.length ∧
      (∀ p ∈ s.a :: s.b :: s.c :: s.more, p ∈ orig) ∧
      (∀ (h1 : s.firstPen < orig.length), s.a = orig[s.firstPen]'h1) ∧
      (∀ (h2 : s.firstPen + (s.a :: s.b :: s.c :: s.more).length - 1 < orig.length),
        (s.c :: s.more).getLast (List.cons_ne_nil _ _) =
          orig[s.firstPen + (s.a :: s.b :: s.c :: s.more).length - 1]'h2)) ∧
    (segmentTrace.walkMain orig pos rest fuel).IsChain
      (fun s1 s2 => s1.firstPen + (s1.a :: s1.b :: s1.c :: s1.more).length ≤ s2.firstPen) := by
  induction fuel generalizing pos rest with
  | zero => simp [segmentTrace.walkMain]
  | succ f ih =>
    simp only [segmentTrace.walkMain]
    cases hfm : rest.inits.findSome? atTimeMain with
    | none =>
      suffices ∀ (xs : List (Segment P)),
          xs = (match (((List.range ((rest.length - 1) / 2)).map (fun n => 3 + 2 * n)).reverse.findSome?
              (fun n => match segmentOfPens 0 none (rest.take n) with | some _ => some n | none => none)) with
            | none => []
            | some n =>
              match segmentOfPens (pos 0) none ((orig.drop (pos 0)).take (pos n - pos 0)) with
              | some s => [s]
              | none => []) →
          (∀ s ∈ xs,
            pos 0 ≤ s.firstPen ∧
            s.firstPen + (s.a :: s.b :: s.c :: s.more).length ≤ orig.length ∧
            (∀ p ∈ s.a :: s.b :: s.c :: s.more, p ∈ orig) ∧
            (∀ (h1 : s.firstPen < orig.length), s.a = orig[s.firstPen]'h1) ∧
            (∀ (h2 : s.firstPen + (s.a :: s.b :: s.c :: s.more).length - 1 < orig.length),
              (s.c :: s.more).getLast (List.cons_ne_nil _ _) =
                orig[s.firstPen + (s.a :: s.b :: s.c :: s.more).length - 1]'h2)) ∧
          xs.IsChain (fun s1 s2 => s1.firstPen + (s1.a :: s1.b :: s1.c :: s1.more).length ≤ s2.firstPen) by
        exact this _ (by rfl)
      intro xs hxs
      split at hxs
      · subst hxs; simp
      · rename_i n _
        split at hxs
        · rename_i seg hso
          subst hxs
          have hfirst : seg.firstPen = pos 0 := by
            unfold segmentOfPens at hso
            cases htk : (orig.drop (pos 0)).take (pos n - pos 0) with
            | nil => simp [htk] at hso
            | cons x1 r1 =>
              cases r1 with
              | nil => simp [htk] at hso
              | cons x2 r2 =>
                cases r2 with
                | nil => simp [htk] at hso
                | cons x3 r3 =>
                  simp only [htk] at hso
                  split at hso
                  · injection hso with hs; subst hs; rfl
                  · cases hso
          have hidx := segmentOfPens_extract_indices hso
          refine ⟨fun s hs => ?_, List.isChain_singleton _⟩
          rw [List.mem_singleton.mp hs]
          refine ⟨by omega, by simpa [hfirst] using hidx.1, ?_,
            by simpa [hfirst] using hidx.2.2.1, by simpa [hfirst] using hidx.2.2.2⟩
          intro p hp
          rw [segmentOfPens_mem_orig hso] at hp
          exact List.mem_of_mem_drop (List.mem_of_mem_take hp)
        · subst hxs; simp
    | some tup =>
      rcases tup with ⟨n, r, k, head, extra⟩
      dsimp only
      let tail := head :: (rest.drop (n + 1)).drop extra
      let pEdit := if r = .noGap then editConfirmOnce (k - extra) tail else (tail, 0)
      let pos' : Nat → Nat := fun v =>
        pos (n + v + (if 0 < v then extra else 0) + (if k - extra < v then pEdit.2 else 0))
      have hmono' : ∀ a b, a ≤ b → pos' a ≤ pos' b := by
        intro a b hab
        apply hmono
        have h1 : (if 0 < a then extra else 0) ≤ (if 0 < b then extra else 0) := by
          split_ifs <;> omega
        have h2 : (if k - extra < a then pEdit.2 else 0) ≤ (if k - extra < b then pEdit.2 else 0) := by
          split_ifs <;> omega
        omega
      have hpos'_0 : pos' 0 = pos n := by simp [pos']
      obtain ⟨ih_mem, ih_ch⟩ := ih pos' hmono' pEdit.1
      cases hso : segmentOfPens (pos 0) (some r) ((orig.drop (pos 0)).take (pos n - pos 0)) with
      | none =>
        refine ⟨fun s hs => ?_, ih_ch⟩
        have hsi := ih_mem s hs
        have h0n : pos 0 ≤ pos n := hmono 0 n (Nat.zero_le n)
        exact ⟨by omega, hsi.2.1, hsi.2.2.1, hsi.2.2.2.1, hsi.2.2.2.2⟩
      | some seg =>
        have hfirst : seg.firstPen = pos 0 := by
          unfold segmentOfPens at hso
          cases htk : (orig.drop (pos 0)).take (pos n - pos 0) with
          | nil => simp [htk] at hso
          | cons x1 r1 =>
            cases r1 with
            | nil => simp [htk] at hso
            | cons x2 r2 =>
              cases r2 with
              | nil => simp [htk] at hso
              | cons x3 r3 =>
                simp only [htk] at hso
                split at hso
                · injection hso with hs; subst hs; rfl
                · cases hso
        have hidx := segmentOfPens_extract_indices hso
        have h0n : pos 0 ≤ pos n := hmono 0 n (Nat.zero_le n)
        refine ⟨fun s hs => ?_, ?_⟩
        · rcases List.mem_cons.mp hs with rfl | hs'
          · refine ⟨by omega, by simpa [hfirst] using hidx.1, ?_,
              by simpa [hfirst] using hidx.2.2.1, by simpa [hfirst] using hidx.2.2.2⟩
            intro p hp
            rw [segmentOfPens_mem_orig hso] at hp
            exact List.mem_of_mem_drop (List.mem_of_mem_take hp)
          · have hsi := ih_mem s hs'
            exact ⟨by omega, hsi.2.1, hsi.2.2.1, hsi.2.2.2.1, hsi.2.2.2.2⟩
        · cases htl : segmentTrace.walkMain orig pos' pEdit.1 f with
          | nil => exact List.isChain_singleton _
          | cons s2 rest2 =>
            rw [htl] at ih_mem ih_ch
            have hs2 := ih_mem s2 (by simp)
            apply List.isChain_cons_cons.mpr
            refine ⟨?_, ih_ch⟩
            have hle_len := hidx.2.1
            omega

theorem pen_chain_extremeAt_mono {P : Type u} [LinearOrder P]
    (pens : List (Pen P))
    (hlink : pens.IsChain penLinks)
    (hord : ∀ p ∈ pens, p.start.pivot.extremeAt ≤ p.stop.pivot.extremeAt) :
    ∀ {i j : Nat} (hi : i < pens.length) (hj : j < pens.length),
      i < j → (pens[i]'hi).stop.pivot.extremeAt ≤ (pens[j]'hj).start.pivot.extremeAt := by
  intro i j hi hj hlt
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  induction d with
  | zero =>
    have hstep : penLinks (pens[i]'hi) (pens[i + 1]'hj) :=
      List.isChain_iff_getElem.mp hlink i hj
    exact Nat.le_of_eq (congrArg (·.extremeAt) hstep)
  | succ d ih =>
    have hmid : i + d + 1 < pens.length := by omega
    have hprev := ih hmid (by omega)
    have hmid_ord := hord (pens[i + d + 1]'hmid) (List.getElem_mem hmid)
    have hstep : penLinks (pens[i + d + 1]'hmid) (pens[i + d + 1 + 1]'(by omega)) :=
      List.isChain_iff_getElem.mp hlink (i + d + 1) (by omega)
    have heq : i + (d + 1) + 1 = i + d + 1 + 1 := by omega
    have hstep_eq : (pens[i + d + 1]'hmid).stop.pivot.extremeAt =
        (pens[i + (d + 1) + 1]'hj).start.pivot.extremeAt := by
      simpa only [heq] using congrArg (·.extremeAt) hstep
    omega

theorem parseSegments_go_sources {P : Type u} [LinearOrder P]
    (d : Dir) (xs : List (Seg P)) :
    ((parseSegments.go d xs).1.items).map Seg.source = xs.map Seg.source := by
  induction xs generalizing d with
  | nil => rfl
  | cons x rest ih =>
    simp [parseSegments.go, ih d.flip]

theorem parseSegments_sources {P : Type u} [LinearOrder P]
    (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat) :
    (parseSegments cfg pens start).items.map Seg.source =
      (segmentTrace cfg pens start).map (fun s => s.toSeg.source) := by
  unfold parseSegments
  cases h : (segmentTrace cfg pens start).map Segment.toSeg with
  | nil => simp [List.map_eq_nil_iff.mp h]
  | cons s ss =>
    dsimp only
    have hgo := parseSegments_go_sources s.dir (s :: ss)
    rw [hgo, ← h, List.map_map]
    rfl

/-! ## 一、单笔与单基底段原始 K 线跨度下界定理（O1 核心） -/

variable {P : Type u} [LinearOrder P]

/-- **O1 引理一（单笔原始 K 线跨度下界）**：
对任意初始包含策略 `policy`、笔规则 `r`、破平策略 `tie` 与原始 K 线列 `raw`，
`parsePens r (klineNormalize policy raw) tie` 产出的每一笔 `p` 均满足：
1. `p.source.first = p.start.pivot.extremeAt` 且 `p.source.last = p.stop.pivot.extremeAt`；
2. `p.source.first + penRawStep r ≤ p.source.last`（即 `p.source` 含两端至少覆盖 `penRawStep r + 1` 根原始 K 线）；
3. `1 ≤ p.source.first` 且 `p.source.last + 1 < raw.length`（起左翼与止右翼各占至少 1 根原始 K 线）。 -/
theorem pen_source_span_lower_bound (policy : InitIncludePolicy) (r : PenRule)
    (tie : PenTiePolicy) (raw : List (Bar P)) :
    ∀ p ∈ parsePens r (klineNormalize policy raw) tie,
      p.source.first = p.start.pivot.extremeAt ∧
      p.source.last = p.stop.pivot.extremeAt ∧
      p.source.first + penRawStep r ≤ p.source.last ∧
      1 ≤ p.source.first ∧ p.source.last + 1 < raw.length := by
  set ms := klineNormalize policy raw
  have hsub := (inv1_validPenDecomp r ms tie).1
  have hch := penPivots_isChain_validPenPair r ms tie
  unfold parsePens
  cases hps : penPivots r ms tie with
  | nil => intro p hp; simp at hp
  | cons f fs =>
    rw [hps] at hsub hch
    have hvp_all := connectPivots_mem_validPair r ms ⟨f, none, by simp⟩ fs hch
      (fun x hx => hsub.subset hx)
    intro p hp
    obtain ⟨ha, hb, hvp⟩ := hvp_all p hp
    have hstep := validPenPair_extremeAt_step policy r raw ha hb hvp
    have ha_ext := extremeAt_in_middle_source policy raw ha
    have hb_ext := extremeAt_in_middle_source policy raw hb
    have hle : p.start.pivot.extremeAt ≤ p.stop.pivot.extremeAt := by omega
    have hfst : p.source.first = p.start.pivot.extremeAt := by
      unfold Pen.source; exact Nat.min_eq_left hle
    have hlst : p.source.last = p.stop.pivot.extremeAt := by
      unfold Pen.source; exact Nat.max_eq_right hle
    exact ⟨hfst, hlst, by omega, by omega, by omega⟩

/-- **O1 引理一特化（三条主线笔规则的单笔原始 K 线跨度下界）**：
- `oldPenRule`：单笔步进 `≥ 4`（含两端覆盖 `≥ 5` 根原始 K 线）；
- `newPenRule`：单笔步进 `≥ 4`（含两端覆盖 `≥ 5` 根原始 K 线）；
- `sixBarPenRule`：单笔步进 `≥ 5`（含两端覆盖 `≥ 6` 根原始 K 线）。 -/
theorem pen_source_span_three_rules (policy : InitIncludePolicy) (tie : PenTiePolicy)
    (raw : List (Bar P)) :
    (∀ p ∈ parsePens oldPenRule (klineNormalize policy raw) tie, p.source.first + 4 ≤ p.source.last) ∧
    (∀ p ∈ parsePens newPenRule (klineNormalize policy raw) tie, p.source.first + 4 ≤ p.source.last) ∧
    (∀ p ∈ parsePens sixBarPenRule (klineNormalize policy raw) tie, p.source.first + 5 ≤ p.source.last) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have h := (pen_source_span_lower_bound policy oldPenRule tie raw p hp).2.2.1
    simpa [penRawStep, oldPenRule] using h
  · intro p hp
    have h := (pen_source_span_lower_bound policy newPenRule tie raw p hp).2.2.1
    simpa [penRawStep, newPenRule] using h
  · intro p hp
    have h := (pen_source_span_lower_bound policy sixBarPenRule tie raw p hp).2.2.1
    simpa [penRawStep, sixBarPenRule] using h

/-- **O1 引理二（单基底段原始 K 线跨度下界，直接接线至 `segmentBase` 产出的 `AltSeq P`）**：
对任意 `policy`、`r`、`start`、`cfg` 与 `raw : List (Bar P)`，
`((segmentBase policy r start cfg).build raw).seq.items` 中的每一段 `seg` 均满足：
`seg.source.first + 3 * penRawStep r ≤ seg.source.last`，
且 `1 ≤ seg.source.first`、`seg.source.last + 1 < raw.length`。 -/
theorem segmentBase_seg_span_lower_bound (policy : InitIncludePolicy) (r : PenRule)
    (start : Nat) (cfg : SegRuleConfig) (raw : List (Bar P)) :
    ∀ seg ∈ ((segmentBase policy r start cfg).build raw).seq.items,
      seg.source.first + 3 * penRawStep r ≤ seg.source.last ∧
      1 ≤ seg.source.first ∧ seg.source.last + 1 < raw.length := by
  set pens := parsePens r (klineNormalize policy raw) .preferEarlier
  have hpen := pen_source_span_lower_bound policy r .preferEarlier raw
  have hsrcs := parseSegments_sources cfg pens start
  intro seg hseg
  have hmem_src : seg.source ∈ (segmentTrace cfg pens start).map (fun s => s.toSeg.source) := by
    rw [← hsrcs]
    exact List.mem_map_of_mem hseg
  obtain ⟨s, hs, hseq⟩ := List.mem_map.mp hmem_src
  rw [← hseq]
  have hmem_pens : ∀ p ∈ s.a :: s.b :: s.c :: s.more, p ∈ pens := by
    unfold segmentTrace at hs
    split at hs
    · exact (segmentTrace_walkMain_mem_and_span pens (start + ·) (fun _ _ h => by omega)
        (pens.drop start) _).1 s hs |>.2.2.1
    · exact (segmentTrace_walk_mem_and_span cfg pens start _).1 s hs |>.2.2.1
  have hord : ∀ p ∈ s.a :: s.b :: s.c :: s.more, p.start.pivot.extremeAt ≤ p.stop.pivot.extremeAt := by
    intro p hp
    have hp' := hpen p (hmem_pens p hp)
    omega
  have hstep : ∀ p ∈ s.a :: s.b :: s.c :: s.more,
      p.start.pivot.extremeAt + penRawStep r ≤ p.stop.pivot.extremeAt := by
    intro p hp
    have hp' := hpen p (hmem_pens p hp)
    omega
  have hsrc := segment_toSeg_source_exact s hord
  have hlink : (s.a :: s.b :: s.c :: s.more).IsChain (fun x y => x.stop.pivot = y.start.pivot) :=
    s.chain.imp fun _ _ h => h.2
  have hprog := pen_chain_extremeAt_progress (penRawStep r) s.a (s.b :: s.c :: s.more) hstep hlink
  have hgl : (s.a :: s.b :: s.c :: s.more).getLast (List.cons_ne_nil _ _) =
      (s.c :: s.more).getLast (List.cons_ne_nil _ _) := by
    simp [List.getLast_cons]
  rw [hgl] at hprog
  have hlen_ge3 : 3 ≤ (s.a :: s.b :: s.c :: s.more).length := (fm33_segment_pen_count_odd s).2.1
  have ha_info := hpen s.a (hmem_pens s.a (by simp))
  have hl_mem : (s.c :: s.more).getLast (List.cons_ne_nil _ _) ∈ s.a :: s.b :: s.c :: s.more :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.getLast_mem (List.cons_ne_nil _ _)))
  have hl_info := hpen _ (hmem_pens _ hl_mem)
  have hmul : 3 * penRawStep r ≤ (s.a :: s.b :: s.c :: s.more).length * penRawStep r :=
    Nat.mul_le_mul_right _ hlen_ge3
  rw [hsrc.1, hsrc.2]
  exact ⟨by omega, by omega, by omega⟩

/-- **O1 主定理一（三条主线笔规则的单基底段原始 K 线数下界与最小总长）**：
对任意 `policy`、`start`、`cfg` 与 `raw : List (Bar P)`：
- `oldPenRule`：每基底段 `source` 步进 `≥ 12`（含两端覆盖 `≥ 13` 根原始 K 线），产出非空必 `raw.length ≥ 15`；
- `newPenRule`：每基底段 `source` 步进 `≥ 12`（含两端覆盖 `≥ 13` 根原始 K 线），产出非空必 `raw.length ≥ 15`；
- `sixBarPenRule`：每基底段 `source` 步进 `≥ 15`（含两端覆盖 `≥ 16` 根原始 K 线），产出非空必 `raw.length ≥ 18`。 -/
theorem segmentBase_three_rules_bounds (policy : InitIncludePolicy) (start : Nat)
    (cfg : SegRuleConfig) (raw : List (Bar P)) :
    (∀ s ∈ ((segmentBase policy oldPenRule start cfg).build raw).seq.items,
      s.source.first + 12 ≤ s.source.last ∧ 13 ≤ s.source.last - s.source.first + 1 ∧ 15 ≤ raw.length) ∧
    (∀ s ∈ ((segmentBase policy newPenRule start cfg).build raw).seq.items,
      s.source.first + 12 ≤ s.source.last ∧ 13 ≤ s.source.last - s.source.first + 1 ∧ 15 ≤ raw.length) ∧
    (∀ s ∈ ((segmentBase policy sixBarPenRule start cfg).build raw).seq.items,
      s.source.first + 15 ≤ s.source.last ∧ 16 ≤ s.source.last - s.source.first + 1 ∧ 18 ≤ raw.length) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    have h := segmentBase_seg_span_lower_bound policy oldPenRule start cfg raw s hs
    simp only [penRawStep, oldPenRule] at h
    omega
  · intro s hs
    have h := segmentBase_seg_span_lower_bound policy newPenRule start cfg raw s hs
    simp only [penRawStep, newPenRule] at h
    omega
  · intro s hs
    have h := segmentBase_seg_span_lower_bound policy sixBarPenRule start cfg raw s hs
    simp only [penRawStep, sixBarPenRule] at h
    omega

/-- **O1 引理三（基底段列跨度单调衔接链）**：
`((segmentBase policy r start cfg).build raw).seq.items` 中任意相邻两基底段满足
`s₁.source.last ≤ s₂.source.first`（原始 K 线跨度不交且单调衔接）。 -/
theorem segmentBase_source_chain (policy : InitIncludePolicy) (r : PenRule)
    (start : Nat) (cfg : SegRuleConfig) (raw : List (Bar P)) :
    (((segmentBase policy r start cfg).build raw).seq.items).IsChain
      (fun s1 s2 => s1.source.last ≤ s2.source.first) := by
  set pens := parsePens r (klineNormalize policy raw) .preferEarlier
  have hpen := pen_source_span_lower_bound policy r .preferEarlier raw
  have hpen_ord : ∀ p ∈ pens, p.start.pivot.extremeAt ≤ p.stop.pivot.extremeAt := by
    intro p hp; have h := hpen p hp; omega
  have hpen_link := parsePens_isChain_links r (klineNormalize policy raw) .preferEarlier
  have hsrcs := parseSegments_sources cfg pens start
  have htrace_ch : (segmentTrace cfg pens start).IsChain
      (fun s1 s2 => s1.toSeg.source.last ≤ s2.toSeg.source.first) := by
    have hinfo :
        (∀ s ∈ segmentTrace cfg pens start,
          s.firstPen + (s.a :: s.b :: s.c :: s.more).length ≤ pens.length ∧
          (∀ p ∈ s.a :: s.b :: s.c :: s.more, p ∈ pens) ∧
          (∀ (h1 : s.firstPen < pens.length), s.a = pens[s.firstPen]'h1) ∧
          (∀ (h2 : s.firstPen + (s.a :: s.b :: s.c :: s.more).length - 1 < pens.length),
            (s.c :: s.more).getLast (List.cons_ne_nil _ _) =
              pens[s.firstPen + (s.a :: s.b :: s.c :: s.more).length - 1]'h2)) ∧
        (segmentTrace cfg pens start).IsChain
          (fun s1 s2 => s1.firstPen + (s1.a :: s1.b :: s1.c :: s1.more).length ≤ s2.firstPen) := by
      unfold segmentTrace
      split
      · have h := segmentTrace_walkMain_mem_and_span pens (start + ·) (fun _ _ hab => by omega)
          (pens.drop start) (pens.drop start).length
        exact ⟨fun s hs => ⟨(h.1 s hs).2.1, (h.1 s hs).2.2.1, (h.1 s hs).2.2.2.1, (h.1 s hs).2.2.2.2⟩, h.2⟩
      · have h := segmentTrace_walk_mem_and_span cfg pens start (pens.drop start).length
        exact ⟨fun s hs => ⟨(h.1 s hs).2.1, (h.1 s hs).2.2.1, (h.1 s hs).2.2.2.1, (h.1 s hs).2.2.2.2⟩, h.2⟩
    rw [List.isChain_iff_getElem]
    intro i hi
    have h1 := hinfo.1 _ (List.getElem_mem (by omega : i < (segmentTrace cfg pens start).length))
    have h2 := hinfo.1 _ (List.getElem_mem hi)
    have hstep := List.isChain_iff_getElem.mp hinfo.2 i hi
    set s1 := (segmentTrace cfg pens start)[i]'(by omega)
    set s2 := (segmentTrace cfg pens start)[i + 1]'hi
    have hsrc1 := segment_toSeg_source_exact s1 (fun p hp => hpen_ord p (h1.2.1 p hp))
    have hsrc2 := segment_toSeg_source_exact s2 (fun p hp => hpen_ord p (h2.2.1 p hp))
    have hlen1 : 3 ≤ (s1.a :: s1.b :: s1.c :: s1.more).length := (fm33_segment_pen_count_odd s1).2.1
    have hlen2 : 3 ≤ (s2.a :: s2.b :: s2.c :: s2.more).length := (fm33_segment_pen_count_odd s2).2.1
    have hi1 : s1.firstPen + (s1.a :: s1.b :: s1.c :: s1.more).length - 1 < pens.length := by omega
    have hi2 : s2.firstPen < pens.length := by omega
    have hl1 := h1.2.2.2 hi1
    have ha2 := h2.2.2.1 hi2
    rw [hsrc1.2, hsrc2.1, hl1, ha2]
    exact pen_chain_extremeAt_mono pens hpen_link hpen_ord hi1 hi2 (by omega)
  -- 由 map Seg.source 相等导出 items 的链
  have hmap_ch : ((segmentTrace cfg pens start).map (fun s => s.toSeg.source)).IsChain
      (fun a b => a.last ≤ b.first) := by
    rw [List.isChain_iff_getElem] at htrace_ch ⊢
    intro i hi
    simp only [List.length_map] at hi
    simpa [List.getElem_map] using htrace_ch i hi
  rw [← hsrcs] at hmap_ch
  rw [List.isChain_iff_getElem] at hmap_ch ⊢
  intro i hi
  have hi' : i + 1 < ((parseSegments cfg pens start).items.map Seg.source).length := by
    have hi0 : i + 1 < (parseSegments cfg pens start).items.length := hi
    simpa [List.length_map] using hi0
  have hstep := hmap_ch i hi'
  simp only [List.getElem_map] at hstep
  exact hstep

/-- **O1 主定理二（连续 `L` 个基底段的原始 K 线推进下界）**：
在 `segs := ((segmentBase policy r start cfg).build raw).seq.items` 中，对任意起点 `c` 与步数 `L ≥ 1`，
只要 `c + L ≤ segs.length`，从第 `c` 段起算至第 `c + L - 1` 段结束的原始 K 线坐标至少推进
`3 * penRawStep r * L` 根：
- `oldPenRule` 与 `newPenRule`：`≥ 12 * L`（对应块型延迟 `L = 0, 1, 2, 4` 分别为 `0, 12, 24, 48` 根）；
- `sixBarPenRule`：`≥ 15 * L`（对应块型延迟 `L = 0, 1, 2, 4` 分别为 `0, 15, 30, 60` 根）。 -/
theorem segmentBase_consecutive_span_lower_bound (policy : InitIncludePolicy) (r : PenRule)
    (start : Nat) (cfg : SegRuleConfig) (raw : List (Bar P))
    {c L : Nat} (hL : 1 ≤ L)
    (hbound : c + L ≤ ((segmentBase policy r start cfg).build raw).seq.items.length) :
    (((segmentBase policy r start cfg).build raw).seq.items[c]'(by omega)).source.first +
      3 * penRawStep r * L ≤
      (((segmentBase policy r start cfg).build raw).seq.items[c + L - 1]'(by omega)).source.last := by
  set segs := ((segmentBase policy r start cfg).build raw).seq.items with hsegs_def
  have hseg_lb : ∀ s ∈ segs, s.source.first + 3 * penRawStep r ≤ s.source.last := fun s hs =>
    (segmentBase_seg_span_lower_bound policy r start cfg raw s hs).1
  have hch : segs.IsChain (fun s1 s2 => s1.source.last ≤ s2.source.first) :=
    segmentBase_source_chain policy r start cfg raw
  have hstep_all : ∀ m, ∀ (hm : c + (m + 1) ≤ segs.length),
      (segs[c]'(by omega)).source.first + 3 * penRawStep r * (m + 1) ≤
        (segs[c + m]'(by omega)).source.last := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 := hseg_lb (segs[c]'(by omega)) (List.getElem_mem (by omega))
      simpa using h0
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hstep : (segs[c + m]'(by omega)).source.last ≤ (segs[c + m + 1]'(by omega)).source.first :=
        List.isChain_iff_getElem.mp hch (c + m) (by omega)
      have hcur := hseg_lb (segs[c + m + 1]'(by omega)) (List.getElem_mem (by omega))
      have hmul : 3 * penRawStep r * (m + 1 + 1) = 3 * penRawStep r * (m + 1) + 3 * penRawStep r := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [hmul, ← Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hprev hstep) _) hcur
  have hres := hstep_all (L - 1) (by omega)
  have h1 : c + (L - 1) = c + L - 1 := by omega
  have h2 : L - 1 + 1 = L := by omega
  simpa only [hsegs_def, h1, h2] using hres

/-- **O1 推论（对应第二批已证四档段延迟 `L = 0, 1, 2, 4` 的最短到期 K 线推进下界表）**：
- `oldPenRule` / `newPenRule`：`L = 1 → 12`、`L = 2 → 24`、`L = 4 → 48`（`L = 0 → 0`）；
- `sixBarPenRule`：`L = 1 → 15`、`L = 2 → 30`、`L = 4 → 60`（`L = 0 → 0`）。 -/
theorem segmentBase_confirm_delay_kline_table (policy : InitIncludePolicy) (start : Nat)
    (cfg : SegRuleConfig) (raw : List (Bar P)) (c : Nat) :
    (∀ (h1 : c + 1 ≤ ((segmentBase policy oldPenRule start cfg).build raw).seq.items.length),
      (((segmentBase policy oldPenRule start cfg).build raw).seq.items[c]'(by omega)).source.first + 12 ≤
      (((segmentBase policy oldPenRule start cfg).build raw).seq.items[c]'(by omega)).source.last) ∧
    (∀ (h2 : c + 2 ≤ ((segmentBase policy oldPenRule start cfg).build raw).seq.items.length),
      (((segmentBase policy oldPenRule start cfg).build raw).seq.items[c]'(by omega)).source.first + 24 ≤
      (((segmentBase policy oldPenRule start cfg).build raw).seq.items[c + 1]'(by omega)).source.last) ∧
    (∀ (h4 : c + 4 ≤ ((segmentBase policy oldPenRule start cfg).build raw).seq.items.length),
      (((segmentBase policy oldPenRule start cfg).build raw).seq.items[c]'(by omega)).source.first + 48 ≤
      (((segmentBase policy oldPenRule start cfg).build raw).seq.items[c + 3]'(by omega)).source.last) ∧
    (∀ (h1 : c + 1 ≤ ((segmentBase policy newPenRule start cfg).build raw).seq.items.length),
      (((segmentBase policy newPenRule start cfg).build raw).seq.items[c]'(by omega)).source.first + 12 ≤
      (((segmentBase policy newPenRule start cfg).build raw).seq.items[c]'(by omega)).source.last) ∧
    (∀ (h2 : c + 2 ≤ ((segmentBase policy newPenRule start cfg).build raw).seq.items.length),
      (((segmentBase policy newPenRule start cfg).build raw).seq.items[c]'(by omega)).source.first + 24 ≤
      (((segmentBase policy newPenRule start cfg).build raw).seq.items[c + 1]'(by omega)).source.last) ∧
    (∀ (h4 : c + 4 ≤ ((segmentBase policy newPenRule start cfg).build raw).seq.items.length),
      (((segmentBase policy newPenRule start cfg).build raw).seq.items[c]'(by omega)).source.first + 48 ≤
      (((segmentBase policy newPenRule start cfg).build raw).seq.items[c + 3]'(by omega)).source.last) ∧
    (∀ (h1 : c + 1 ≤ ((segmentBase policy sixBarPenRule start cfg).build raw).seq.items.length),
      (((segmentBase policy sixBarPenRule start cfg).build raw).seq.items[c]'(by omega)).source.first + 15 ≤
      (((segmentBase policy sixBarPenRule start cfg).build raw).seq.items[c]'(by omega)).source.last) ∧
    (∀ (h2 : c + 2 ≤ ((segmentBase policy sixBarPenRule start cfg).build raw).seq.items.length),
      (((segmentBase policy sixBarPenRule start cfg).build raw).seq.items[c]'(by omega)).source.first + 30 ≤
      (((segmentBase policy sixBarPenRule start cfg).build raw).seq.items[c + 1]'(by omega)).source.last) ∧
    (∀ (h4 : c + 4 ≤ ((segmentBase policy sixBarPenRule start cfg).build raw).seq.items.length),
      (((segmentBase policy sixBarPenRule start cfg).build raw).seq.items[c]'(by omega)).source.first + 60 ≤
      (((segmentBase policy sixBarPenRule start cfg).build raw).seq.items[c + 3]'(by omega)).source.last) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h1; simpa [penRawStep, oldPenRule] using
      segmentBase_consecutive_span_lower_bound policy oldPenRule start cfg raw (c := c) (L := 1) le_rfl h1
  · intro h2; simpa [penRawStep, oldPenRule] using
      segmentBase_consecutive_span_lower_bound policy oldPenRule start cfg raw (c := c) (L := 2) (by omega) h2
  · intro h4; simpa [penRawStep, oldPenRule] using
      segmentBase_consecutive_span_lower_bound policy oldPenRule start cfg raw (c := c) (L := 4) (by omega) h4
  · intro h1; simpa [penRawStep, newPenRule] using
      segmentBase_consecutive_span_lower_bound policy newPenRule start cfg raw (c := c) (L := 1) le_rfl h1
  · intro h2; simpa [penRawStep, newPenRule] using
      segmentBase_consecutive_span_lower_bound policy newPenRule start cfg raw (c := c) (L := 2) (by omega) h2
  · intro h4; simpa [penRawStep, newPenRule] using
      segmentBase_consecutive_span_lower_bound policy newPenRule start cfg raw (c := c) (L := 4) (by omega) h4
  · intro h1; simpa [penRawStep, sixBarPenRule] using
      segmentBase_consecutive_span_lower_bound policy sixBarPenRule start cfg raw (c := c) (L := 1) le_rfl h1
  · intro h2; simpa [penRawStep, sixBarPenRule] using
      segmentBase_consecutive_span_lower_bound policy sixBarPenRule start cfg raw (c := c) (L := 2) (by omega) h2
  · intro h4; simpa [penRawStep, sixBarPenRule] using
      segmentBase_consecutive_span_lower_bound policy sixBarPenRule start cfg raw (c := c) (L := 4) (by omega) h4

/-! ## 二、紧性样例（`decide +kernel`） -/

/-- **O1 紧性见证一（`oldPenRule` 与 `newPenRule`）**：
15 根无包含原始 K 线 `o1TightRaw15` 在 `oldPenRule` 与 `newPenRule` 下均恰产出 1 条基底段，
其原始跨度精确为 `[1, 13]`（步进 12，含两端 13 根，序列总长 15 根），取到全部下界等号。 -/
theorem o1_old_new_tight_15_witness :
    o1TightRaw15.length = 15 ∧
    ((segmentBase ⟨.up⟩ oldPenRule 0 .main).build o1TightRaw15).seq.items.length = 1 ∧
    (((segmentBase ⟨.up⟩ oldPenRule 0 .main).build o1TightRaw15).seq.items.map Seg.source) =
      [⟨1, 13, by omega⟩] ∧
    ((segmentBase ⟨.up⟩ newPenRule 0 .main).build o1TightRaw15).seq.items.length = 1 ∧
    (((segmentBase ⟨.up⟩ newPenRule 0 .main).build o1TightRaw15).seq.items.map Seg.source) =
      [⟨1, 13, by omega⟩] := by
  decide +kernel

/-- **O1 紧性见证二（`sixBarPenRule`）**：
18 根无包含原始 K 线 `o1TightRaw18` 在 `sixBarPenRule` 下恰产出 1 条基底段，
其原始跨度精确为 `[1, 16]`（步进 15，含两端 16 根，序列总长 18 根），取到全部下界等号。 -/
theorem o1_sixBar_tight_18_witness :
    o1TightRaw18.length = 18 ∧
    ((segmentBase ⟨.up⟩ sixBarPenRule 0 .main).build o1TightRaw18).seq.items.length = 1 ∧
    (((segmentBase ⟨.up⟩ sixBarPenRule 0 .main).build o1TightRaw18).seq.items.map Seg.source) =
      [⟨1, 16, by omega⟩] := by
  decide +kernel

end

/-! ## 三、无上界证明：包含合并可将单段原始 K 线跨度任意拉长 -/

@[expose] public section

def mkPt (p : Nat) : Bar Nat := ⟨p, p, le_rfl⟩
def mkS (p i : Nat) : MergedBar Nat := MergedBar.singleton (mkPt p) i

def unboundedMerged15 (N : Nat) : List (MergedBar Nat) :=
  [ mkS 2 0, mkS 0 1,
    ⟨mkPt 1, ⟨2, 2 + N, by omega⟩, 2, 2⟩,
    mkS 2 (3 + N), mkS 3 (4 + N), mkS 5 (5 + N),
    mkS 4 (6 + N), mkS 3 (7 + N), mkS 2 (8 + N),
    mkS 1 (9 + N), mkS 2 (10 + N), mkS 3 (11 + N),
    mkS 4 (12 + N), mkS 6 (13 + N), mkS 5 (14 + N) ]

def unboundedMerged18 (N : Nat) : List (MergedBar Nat) :=
  [ mkS 2 0, mkS 0 1,
    ⟨mkPt 1, ⟨2, 2 + N, by omega⟩, 2, 2⟩,
    mkS 2 (3 + N), mkS 3 (4 + N), mkS 4 (5 + N), mkS 6 (6 + N),
    mkS 5 (7 + N), mkS 4 (8 + N), mkS 3 (9 + N), mkS 2 (10 + N),
    mkS 1 (11 + N), mkS 2 (12 + N), mkS 3 (13 + N), mkS 4 (14 + N),
    mkS 5 (15 + N), mkS 7 (16 + N), mkS 6 (17 + N) ]

end

public section

theorem loop_replicate_same (N : Nat) (p : Nat) (i : Nat) (dir : Dir)
    (doneRev : List (MergedBar Nat)) (fst : Nat) (hle : fst ≤ i - 1)
    (hi_pos : 1 ≤ i) (tail : List (Bar Nat)) :
    klineNormalize.loop i dir doneRev
      ⟨mkPt p, ⟨fst, i - 1, hle⟩, fst, fst⟩ (List.replicate N (mkPt p) ++ tail) =
    klineNormalize.loop (i + N) dir doneRev
      ⟨mkPt p, ⟨fst, i + N - 1, by omega⟩, fst, fst⟩ tail := by
  induction N generalizing i with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, klineNormalize.loop]
    have hinc : hasInclusion (mkPt p) (mkPt p) := Or.inl ⟨le_rfl, le_rfl⟩
    simp only [hinc, ↓reduceIte]
    have hmp : mergePair dir ⟨mkPt p, ⟨fst, i - 1, hle⟩, fst, fst⟩ (MergedBar.singleton (mkPt p) i) =
        ⟨mkPt p, ⟨fst, i, by omega⟩, fst, fst⟩ := by
      cases dir <;>
        simp [mergePair, MergedBar.singleton, mkPt, Span.join,
          Nat.min_eq_left (by omega : fst ≤ i)]
    rw [hmp]
    have hrec := ih (i + 1) (by omega) (by omega)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec

theorem loop_step_noInc (idx : Nat) (dir : Dir) (acc : List (MergedBar Nat))
    (cur : MergedBar Nat) (v : Nat) (rest : List (Bar Nat))
    (hni : ¬ hasInclusion cur.range (mkPt v)) :
    klineNormalize.loop idx dir acc cur (mkPt v :: rest) =
      klineNormalize.loop (idx + 1) (if cur.range.hi < (mkPt v).hi then .up else .down)
        (cur :: acc) (mkS v idx) rest := by
  simp [klineNormalize.loop, hni, mkS]

theorem not_hasInclusion_mkPt {a b : Nat} (hne : a ≠ b) :
    ¬ hasInclusion (mkPt a) (mkPt b) := by
  simp [hasInclusion, Bar.contains, mkPt]
  omega

theorem klineNormalize_unbounded15 (N : Nat) :
    klineNormalize ⟨.up⟩ (o1UnboundedRaw15 N) = unboundedMerged15 N := by
  unfold o1UnboundedRaw15 mkPtRawBars unboundedMerged15
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_replicate, List.replicate_succ,
    List.cons_append, klineNormalize]
  change klineNormalize.loop 1 .up [] (mkS 2 0)
    (mkPt 0 :: mkPt 1 :: (List.replicate N (mkPt 1) ++
      [mkPt 2, mkPt 3, mkPt 5, mkPt 4, mkPt 3, mkPt 2, mkPt 1, mkPt 2, mkPt 3, mkPt 4, mkPt 6, mkPt 5])) = _
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  have hrep := loop_replicate_same N 1 3
    (if (mkS 0 1).range.hi < (mkPt 1).hi then .up else .down)
    [mkS 0 1, mkS 2 0] 2 (by omega) (by omega)
    [mkPt 2, mkPt 3, mkPt 5, mkPt 4, mkPt 3, mkPt 2, mkPt 1, mkPt 2, mkPt 3, mkPt 4, mkPt 6, mkPt 5]
  change klineNormalize.loop 3 _ [mkS 0 1, mkS 2 0] ⟨mkPt 1, ⟨2, 3 - 1, by omega⟩, 2, 2⟩ _ = _
  rw [hrep]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  simp only [klineNormalize.loop, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append]
  simp only [show 3 + N - 1 = 2 + N by omega,
    show 3 + N + 1 = 4 + N by omega,
    show 4 + N + 1 = 5 + N by omega,
    show 5 + N + 1 = 6 + N by omega,
    show 6 + N + 1 = 7 + N by omega,
    show 7 + N + 1 = 8 + N by omega,
    show 8 + N + 1 = 9 + N by omega,
    show 9 + N + 1 = 10 + N by omega,
    show 10 + N + 1 = 11 + N by omega,
    show 11 + N + 1 = 12 + N by omega,
    show 12 + N + 1 = 13 + N by omega,
    show 13 + N + 1 = 14 + N by omega]

theorem klineNormalize_unbounded18 (N : Nat) :
    klineNormalize ⟨.up⟩ (o1UnboundedRaw18 N) = unboundedMerged18 N := by
  unfold o1UnboundedRaw18 mkPtRawBars unboundedMerged18
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_replicate, List.replicate_succ,
    List.cons_append, klineNormalize]
  change klineNormalize.loop 1 .up [] (mkS 2 0)
    (mkPt 0 :: mkPt 1 :: (List.replicate N (mkPt 1) ++
      [mkPt 2, mkPt 3, mkPt 4, mkPt 6, mkPt 5, mkPt 4, mkPt 3, mkPt 2, mkPt 1,
       mkPt 2, mkPt 3, mkPt 4, mkPt 5, mkPt 7, mkPt 6])) = _
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  have hrep := loop_replicate_same N 1 3
    (if (mkS 0 1).range.hi < (mkPt 1).hi then .up else .down)
    [mkS 0 1, mkS 2 0] 2 (by omega) (by omega)
    [mkPt 2, mkPt 3, mkPt 4, mkPt 6, mkPt 5, mkPt 4, mkPt 3, mkPt 2, mkPt 1,
     mkPt 2, mkPt 3, mkPt 4, mkPt 5, mkPt 7, mkPt 6]
  change klineNormalize.loop 3 _ [mkS 0 1, mkS 2 0] ⟨mkPt 1, ⟨2, 3 - 1, by omega⟩, 2, 2⟩ _ = _
  rw [hrep]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  rw [loop_step_noInc _ _ _ _ _ _ (not_hasInclusion_mkPt (by decide))]
  simp only [klineNormalize.loop, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append]
  simp only [show 3 + N - 1 = 2 + N by omega,
    show 3 + N + 1 = 4 + N by omega,
    show 4 + N + 1 = 5 + N by omega,
    show 5 + N + 1 = 6 + N by omega,
    show 6 + N + 1 = 7 + N by omega,
    show 7 + N + 1 = 8 + N by omega,
    show 8 + N + 1 = 9 + N by omega,
    show 9 + N + 1 = 10 + N by omega,
    show 10 + N + 1 = 11 + N by omega,
    show 11 + N + 1 = 12 + N by omega,
    show 12 + N + 1 = 13 + N by omega,
    show 13 + N + 1 = 14 + N by omega,
    show 14 + N + 1 = 15 + N by omega,
    show 15 + N + 1 = 16 + N by omega,
    show 16 + N + 1 = 17 + N by omega]

theorem penPivots_four_strict_alt {P : Type u} [LinearOrder P]
    (r : PenRule) (ms : List (MergedBar P)) (f0 f1 f2 f3 : LocalFractal P)
    (hscan : scanLocalFractals ms = [f0, f1, f2, f3])
    (hk0 : f0.kind = .bottom) (hk1 : f1.kind = .top)
    (hk2 : f2.kind = .bottom) (hk3 : f3.kind = .top)
    (he02 : f0.extreme < f2.extreme) (he13 : f1.extreme < f3.extreme)
    (hf01 : f0.first < f1.first) (hf12 : f1.first < f2.first) (hf23 : f2.first < f3.first)
    (e01 : decide (ValidPenPair r ms f0 f1) = true)
    (e12 : decide (ValidPenPair r ms f1 f2) = true)
    (e23 : decide (ValidPenPair r ms f2 f3) = true)
    (hno_rev : ∀ a ∈ [f0, f1, f2, f3], ∀ b ∈ [f0, f1, f2, f3], b.first ≤ a.first →
      decide (ValidPenPair r ms a b) = false) :
    penPivots r ms .preferEarlier = [f0, f1, f2, f3] := by
  let edge : LocalFractal P → LocalFractal P → Bool := fun a b => decide (ValidPenPair r ms a b)
  have hneq_eq : ∀ a b, a ∈ [f0, f1, f2, f3] → b ∈ [f0, f1, f2, f3] →
      penPivots.equalExtreme a b = true → a = b := by
    intro a b ha hb heq
    unfold penPivots.equalExtreme at heq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at heq
    rcases List.mem_cons.mp ha with rfl | ha
    · rcases List.mem_cons.mp hb with rfl | hb
      · rfl
      · rcases List.mem_cons.mp hb with rfl | hb
        · rw [hk0, hk1] at heq; cases heq.1
        · rcases List.mem_cons.mp hb with rfl | hb
          · exact absurd heq.2 (ne_of_lt he02)
          · rw [List.mem_singleton.mp hb, hk0, hk3] at heq; cases heq.1
    · rcases List.mem_cons.mp ha with rfl | ha
      · rcases List.mem_cons.mp hb with rfl | hb
        · rw [hk1, hk0] at heq; cases heq.1
        · rcases List.mem_cons.mp hb with rfl | hb
          · rfl
          · rcases List.mem_cons.mp hb with rfl | hb
            · rw [hk1, hk2] at heq; cases heq.1
            · rw [List.mem_singleton.mp hb] at heq; exact absurd heq.2 (ne_of_lt he13)
      · rcases List.mem_cons.mp ha with rfl | ha
        · rcases List.mem_cons.mp hb with rfl | hb
          · exact absurd heq.2.symm (ne_of_lt he02)
          · rcases List.mem_cons.mp hb with rfl | hb
            · rw [hk2, hk1] at heq; cases heq.1
            · rcases List.mem_cons.mp hb with rfl | hb
              · rfl
              · rw [List.mem_singleton.mp hb, hk2, hk3] at heq; cases heq.1
        · rw [List.mem_singleton.mp ha] at heq ⊢
          rcases List.mem_cons.mp hb with rfl | hb
          · rw [hk3, hk0] at heq; cases heq.1
          · rcases List.mem_cons.mp hb with rfl | hb
            · exact absurd heq.2.symm (ne_of_lt he13)
            · rcases List.mem_cons.mp hb with rfl | hb
              · rw [hk3, hk2] at heq; cases heq.1
              · rw [List.mem_singleton.mp hb]
  have htb : (FractalKind.top = FractalKind.bottom) = False := by decide
  have hbt : (FractalKind.bottom = FractalKind.top) = False := by decide
  have heq01 : penPivots.equalExtreme f1 f0 = false := by
    unfold penPivots.equalExtreme; simp [hk0, hk1]
  have heq12 : penPivots.equalExtreme f2 f1 = false := by
    unfold penPivots.equalExtreme; simp [hk1, hk2]
  have heq23 : penPivots.equalExtreme f3 f2 = false := by
    unfold penPivots.equalExtreme; simp [hk2, hk3]
  have hstep : ([f0, f1, f2, f3].foldl (penPivots.stepPivots edge) []) =
      [⟨(f3, [f2, f1, f0]), []⟩, ⟨(f2, [f1, f0]), []⟩, ⟨(f1, [f0]), []⟩, ⟨(f0, []), []⟩] := by
    simp only [List.foldl_cons, List.foldl_nil, penPivots.stepPivots, penPivots.linkPivot,
      heq01, heq12, heq23, hk0, hk1, hk2, hk3, htb, hbt, Bool.false_eq_true, ↓reduceIte,
      List.filter_cons, List.filter_nil, List.head?_cons, Option.map_some, edge, e01, e12, e23]
  have hno_in0 : ∀ x ∈ [f0, f1, f2, f3], edge x f0 = false := by
    intro x hx
    apply hno_rev x hx f0 (by simp)
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_refl _
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact le_of_lt hf01
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact le_of_lt (lt_trans hf01 hf12)
        · rw [List.mem_singleton.mp hx]; exact le_of_lt (lt_trans hf01 (lt_trans hf12 hf23))
  have hno_out3 : ∀ x ∈ [f0, f1, f2, f3], edge f3 x = false := by
    intro x hx
    apply hno_rev f3 (by simp) x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_of_lt (lt_trans hf01 (lt_trans hf12 hf23))
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact le_of_lt (lt_trans hf12 hf23)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact le_of_lt hf23
        · rw [List.mem_singleton.mp hx]
  have he10 : edge f1 f0 = false := hno_rev f1 (by simp) f0 (by simp) (le_of_lt hf01)
  have he32 : edge f3 f2 = false := hno_rev f3 (by simp) f2 (by simp) (le_of_lt hf23)
  have hno_rep : penPivots.penRepair .preferEarlier edge [f0, f1, f2, f3] none [f0, f1, f2, f3] = none := by
    have hp0 : ∀ x ∈ [f0, f1, f2, f3],
        (penPivots.preferPivot .preferEarlier x f0 && true && edge x f1) = false := by
      intro x hx
      unfold penPivots.preferPivot penPivots.betterExtreme penPivots.equalExtreme
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · rcases List.mem_cons.mp hx with rfl | hx
        · simp [hk0, hk1]
        · rcases List.mem_cons.mp hx with rfl | hx
          · simp [hk0, hk2, not_lt_of_gt he02, ne_of_gt he02]
          · rw [List.mem_singleton.mp hx]; simp [hk0, hk3]
    have hp1 : ∀ x ∈ [f0, f1, f2, f3],
        (penPivots.preferPivot .preferEarlier x f1 && edge f0 x && edge x f2) = false := by
      intro x hx
      unfold penPivots.preferPivot penPivots.betterExtreme penPivots.equalExtreme
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [hk0, hk1]
      · rcases List.mem_cons.mp hx with rfl | hx
        · simp
        · rcases List.mem_cons.mp hx with rfl | hx
          · simp [hk1, hk2]
          · rw [List.mem_singleton.mp hx]; simp [he32]
    have hp2 : ∀ x ∈ [f0, f1, f2, f3],
        (penPivots.preferPivot .preferEarlier x f2 && edge f1 x && edge x f3) = false := by
      intro x hx
      unfold penPivots.preferPivot penPivots.betterExtreme penPivots.equalExtreme
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [he10]
      · rcases List.mem_cons.mp hx with rfl | hx
        · simp [hk1, hk2]
        · rcases List.mem_cons.mp hx with rfl | hx
          · simp
          · rw [List.mem_singleton.mp hx]; simp [hk2, hk3]
    have hp3 : ∀ x ∈ [f0, f1, f2, f3],
        (penPivots.preferPivot .preferEarlier x f3 && edge f2 x && true) = false := by
      intro x hx
      unfold penPivots.preferPivot penPivots.betterExtreme penPivots.equalExtreme
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [hk0, hk3]
      · rcases List.mem_cons.mp hx with rfl | hx
        · simp [hk1, hk3, not_lt_of_gt he13, ne_of_lt he13]
        · rcases List.mem_cons.mp hx with rfl | hx
          · simp [hk2, hk3]
          · rw [List.mem_singleton.mp hx]; simp
    have hfind_in0 : [f0, f1, f2, f3].find? (edge · f0) = none := by
      simp only [List.find?_eq_none, Bool.not_eq_true]
      exact fun x hx => hno_in0 x hx
    have hfind_out3 : [f0, f1, f2, f3].find? (edge f3 ·) = none := by
      simp only [List.find?_eq_none, Bool.not_eq_true]
      exact fun x hx => hno_out3 x hx
    have hpre0 : (f0 :: [f0, f1, f2, f3]).findSome? (fun x =>
        if penPivots.equalExtreme x f0 && (some f1).all (edge x ·) then
          ([f0, f1, f2, f3].find? (edge · x)).map (·, x)
        else none) = none := by
      rw [List.findSome?_eq_none_iff]
      intro x hx
      have hx' : x ∈ [f0, f1, f2, f3] := by
        rcases List.mem_cons.mp hx with rfl | h' <;> [exact List.mem_cons_self; exact h']
      by_cases he : penPivots.equalExtreme x f0 = true
      · have rfl_x := hneq_eq x f0 hx' (by simp) he; subst rfl_x
        simp [hfind_in0]
      · simp [Bool.eq_false_iff.mpr he]
    have happ3 : (f3 :: [f0, f1, f2, f3]).findSome? (fun x =>
        if penPivots.equalExtreme x f3 && (some f2).all (edge · x) then
          ([f0, f1, f2, f3].find? (edge x ·)).map (x, ·)
        else none) = none := by
      rw [List.findSome?_eq_none_iff]
      intro x hx
      have hx' : x ∈ [f0, f1, f2, f3] := by
        rcases List.mem_cons.mp hx with rfl | h' <;> [simp; exact h']
      by_cases he : penPivots.equalExtreme x f3 = true
      · have rfl_x := hneq_eq x f3 hx' (by simp) he; subst rfl_x
        simp [hfind_out3]
      · simp [Bool.eq_false_iff.mpr he]
    have hint01 : [f0, f1, f2, f3].filter (fun x => f0.first < x.first && x.first < f1.first) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx; simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · rw [List.mem_singleton.mp hx]; omega
    have hint12 : [f0, f1, f2, f3].filter (fun x => f1.first < x.first && x.first < f2.first) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx; simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · rw [List.mem_singleton.mp hx]; omega
    have hint23 : [f0, f1, f2, f3].filter (fun x => f2.first < x.first && x.first < f3.first) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx; simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · rw [List.mem_singleton.mp hx]; omega
    have hf_p0 : [f0, f1, f2, f3].find? (fun x => penPivots.preferPivot .preferEarlier x f0 &&
        (none : Option (LocalFractal P)).all (edge · x) && (some f1).all (edge x ·)) = none := by
      rw [List.find?_eq_none]; intro x hx; simpa using hp0 x hx
    have hf_p1 : [f0, f1, f2, f3].find? (fun x => penPivots.preferPivot .preferEarlier x f1 &&
        (some f0).all (edge · x) && (some f2).all (edge x ·)) = none := by
      rw [List.find?_eq_none]; intro x hx; simpa using hp1 x hx
    have hf_p2 : [f0, f1, f2, f3].find? (fun x => penPivots.preferPivot .preferEarlier x f2 &&
        (some f1).all (edge · x) && (some f3).all (edge x ·)) = none := by
      rw [List.find?_eq_none]; intro x hx; simpa using hp2 x hx
    have hf_p3 : [f0, f1, f2, f3].find? (fun x => penPivots.preferPivot .preferEarlier x f3 &&
        (some f2).all (edge · x) && (none : Option (LocalFractal P)).all (edge x ·)) = none := by
      rw [List.find?_eq_none]; intro x hx; simpa using hp3 x hx
    have heq_f0_f1 : penPivots.equalExtreme f1 f0 = false := heq01
    have heq_f0_f2 : penPivots.equalExtreme f2 f0 = false := by
      unfold penPivots.equalExtreme; simp [hk0, hk2, ne_of_gt he02]
    have heq_f0_f3 : penPivots.equalExtreme f3 f0 = false := by
      unfold penPivots.equalExtreme; simp [hk0, hk3]
    simp only [penPivots.penRepair, List.head?_cons, List.head?_nil, Option.isNone_none,
      Option.isNone_some, Bool.false_eq_true, ↓reduceIte, happ3,
      hf_p0, hf_p1, hf_p2, hf_p3, Option.bind_some, Option.bind_none,
      hint01, hint12, hint23, List.findSome?_cons, List.findSome?_nil,
      heq_f0_f1, heq_f0_f2, heq_f0_f3, Bool.false_and, hfind_in0, Option.map_none, ite_self]
  unfold penPivots
  rw [hscan]
  dsimp only
  change penPivots.saturatePivots .preferEarlier edge [f0, f1, f2, f3]
    (2 * [f0, f1, f2, f3].length ^ 2 + 1)
    ((([f0, f1, f2, f3].foldl (penPivots.stepPivots edge) []).head?.map
      fun c => (c.first.1 :: c.first.2).reverse).getD []) = [f0, f1, f2, f3]
  rw [hstep]
  simp only [List.head?_cons, Option.map_some, Option.getD_some,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.length_cons, List.length_nil]
  simp only [penPivots.saturatePivots, hno_rep]

theorem segmentTrace_main_three_pens {P : Type u} [LinearOrder P]
    (p0 p1 p2 : Pen P) (seg : Segment P)
    (hso : segmentOfPens 0 none [p0, p1, p2] = some seg) :
    segmentTrace .main [p0, p1, p2] 0 = [seg] := by
  have h0 : atTimeMain ([] : List (Pen P)) = none := rfl
  have h1 : atTimeMain [p0] = none := by simp [atTimeMain]
  have h2 : atTimeMain [p0, p1] = none := by simp [atTimeMain]
  have h3 : atTimeMain [p0, p1, p2] = none := by
    unfold atTimeMain
    dsimp only
    have hsz : List.map (fun n => 3 + 2 * n) (List.range (([p0, p1, p2].length - 1) / 2)) = [3] := by
      simp
    rw [hsz]
    simp only [List.findSome?_cons, List.findSome?_nil, List.drop_succ_cons, List.drop_zero]
    cases segmentBreak .main p0.dir ([p0, p1, p2].take 3) [] with
    | none => rfl
    | some val =>
      dsimp only
      cases segmentOfPens 0 (some val) ([p0, p1, p2].take 3) <;> rfl
  have hat : [p0, p1, p2].inits.findSome? atTimeMain = none := by
    change ([[], [p0], [p0, p1], [p0, p1, p2]].findSome? atTimeMain) = none
    simp only [List.findSome?_cons, List.findSome?_nil, h0, h1, h2, h3]
  unfold segmentTrace
  simp only [List.drop_zero, ↓reduceIte, List.length_cons, List.length_nil]
  change segmentTrace.walkMain [p0, p1, p2] (0 + ·) [p0, p1, p2] 3 = [seg]
  simp only [segmentTrace.walkMain, hat]
  simp [hso]

theorem segmentBase_unbounded15_eval (r : PenRule) (hr : r = oldPenRule ∨ r = newPenRule) (N : Nat) :
    let segs := ((segmentBase ⟨.up⟩ r 0 .main).build (o1UnboundedRaw15 N)).seq.items
    segs.length = 1 ∧ segs.map Seg.source = [⟨1, 13 + N, by omega⟩] := by
  intro segs
  dsimp only [segs, segmentBase]
  rw [klineNormalize_unbounded15 N]
  set ms := unboundedMerged15 N
  let f0 : LocalFractal Nat :=
    ⟨0, mkS 2 0, mkS 0 1, ⟨mkPt 1, ⟨2, 2 + N, by omega⟩, 2, 2⟩, .bottom,
      by simp [classifyTriple, mkS, MergedBar.singleton, mkPt, Bar.strictUp, Bar.strictDown]⟩
  let f1 : LocalFractal Nat :=
    ⟨4, mkS 3 (4 + N), mkS 5 (5 + N), mkS 4 (6 + N), .top,
      by simp [classifyTriple, mkS, MergedBar.singleton, mkPt, Bar.strictUp, Bar.strictDown]⟩
  let f2 : LocalFractal Nat :=
    ⟨8, mkS 2 (8 + N), mkS 1 (9 + N), mkS 2 (10 + N), .bottom,
      by simp [classifyTriple, mkS, MergedBar.singleton, mkPt, Bar.strictUp, Bar.strictDown]⟩
  let f3 : LocalFractal Nat :=
    ⟨12, mkS 4 (12 + N), mkS 6 (13 + N), mkS 5 (14 + N), .top,
      by simp [classifyTriple, mkS, MergedBar.singleton, mkPt, Bar.strictUp, Bar.strictDown]⟩
  have hscan : scanLocalFractals ms = [f0, f1, f2, f3] := by
    simp only [ms, unboundedMerged15, scanLocalFractals, scanFractalsFrom, classifyTriple,
      mkS, MergedBar.singleton, mkPt, Bar.strictUp, Bar.strictDown, f0, f1, f2, f3]
    rfl
  have hno_rev : ∀ a ∈ [f0, f1, f2, f3], ∀ b ∈ [f0, f1, f2, f3], b.first ≤ a.first →
      decide (ValidPenPair r ms a b) = false := by
    intro a _ b _ hle
    rw [decide_eq_false_iff_not]
    intro hvp
    have h1 := hvp.2.1
    omega
  have he01 : decide (ValidPenPair r ms f0 f1) = true := by
    rcases hr with rfl | rfl <;>
    · rw [decide_eq_true_iff]
      simp only [ValidPenPair, oldPenRule, newPenRule, f0, f1, ms, unboundedMerged15,
        LocalFractal.center, LocalFractal.extremeAt, LocalFractal.extreme, mkS, MergedBar.singleton,
        mkPt]
      refine ⟨by decide, by omega, by omega, by omega, by simp, ?_⟩
      simp [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]
  have he12 : decide (ValidPenPair r ms f1 f2) = true := by
    rcases hr with rfl | rfl <;>
    · rw [decide_eq_true_iff]
      simp only [ValidPenPair, oldPenRule, newPenRule, f1, f2, ms, unboundedMerged15,
        LocalFractal.center, LocalFractal.extremeAt, LocalFractal.extreme, mkS, MergedBar.singleton,
        mkPt]
      refine ⟨by decide, by omega, by omega, by omega, by simp, ?_⟩
      simp [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]
  have he23 : decide (ValidPenPair r ms f2 f3) = true := by
    rcases hr with rfl | rfl <;>
    · rw [decide_eq_true_iff]
      simp only [ValidPenPair, oldPenRule, newPenRule, f2, f3, ms, unboundedMerged15,
        LocalFractal.center, LocalFractal.extremeAt, LocalFractal.extreme, mkS, MergedBar.singleton,
        mkPt]
      refine ⟨by decide, by omega, by omega, by omega, by simp, ?_⟩
      simp [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]
  have hpiv : penPivots r ms .preferEarlier = [f0, f1, f2, f3] :=
    penPivots_four_strict_alt r ms f0 f1 f2 f3 hscan rfl rfl rfl rfl
      (by simp [f0, f2, LocalFractal.extreme, mkS, MergedBar.singleton, mkPt])
      (by simp [f1, f3, LocalFractal.extreme, mkS, MergedBar.singleton, mkPt])
      (by simp [f0, f1]) (by simp [f1, f2]) (by simp [f2, f3])
      he01 he12 he23 hno_rev
  have hrf01 : f0.kind ≠ f1.kind ∧ f0.first + 3 ≤ f1.first := ⟨by simp [f0, f1], by simp [f0, f1]⟩
  have hrf12 : f1.kind ≠ f2.kind ∧ f1.first + 3 ≤ f2.first := ⟨by simp [f1, f2], by simp [f1, f2]⟩
  have hrf23 : f2.kind ≠ f3.kind ∧ f2.first + 3 ≤ f3.first := ⟨by simp [f2, f3], by simp [f2, f3]⟩
  let r0 : RetainedFractal Nat := ⟨f0, none, by simp⟩
  let r1 : RetainedFractal Nat := ⟨f1, some f0, by simpa using hrf01⟩
  let r2 : RetainedFractal Nat := ⟨f2, some f1, by simpa using hrf12⟩
  let r3 : RetainedFractal Nat := ⟨f3, some f2, by simpa using hrf23⟩
  let p0 : Pen Nat := ⟨r0, r1, rfl⟩
  let p1 : Pen Nat := ⟨r1, r2, rfl⟩
  let p2 : Pen Nat := ⟨r2, r3, rfl⟩
  have hpens : parsePens r ms .preferEarlier = [p0, p1, p2] := by
    unfold parsePens
    rw [hpiv]
    simp only [connectPivots, dite_eq_left hrf01, dite_eq_left hrf12, dite_eq_left hrf23]
    rfl
  rw [hpens]
  have hov : overlapsList p0.range [p1.range, p2.range] := by
    simp [overlapsList, p0, p1, p2, r0, r1, r2, r3, f0, f1, f2, f3,
      Pen.range, LocalFractal.extreme, mkS, MergedBar.singleton, mkPt]
  have hch3 : ([p0, p1, p2] : List (Pen Nat)).IsChain (fun a b => a.dir ≠ b.dir ∧ a.stop.pivot = b.start.pivot) := by
    simp [p0, p1, p2, r0, r1, r2, r3, f0, f1, f2, f3, Pen.dir]
  have hso_ex : ∃ seg, segmentOfPens 0 none [p0, p1, p2] = some seg := by
    cases h : segmentOfPens 0 none [p0, p1, p2] with
    | none =>
      simp [segmentOfPens, advances, p0, p1, p2, r0, r1, r2, r3, f0, f1, f2, f3,
        Pen.dir, Pen.range, LocalFractal.extreme, mkS, MergedBar.singleton, mkPt] at h
    | some seg => exact ⟨seg, rfl⟩
  obtain ⟨seg, hso⟩ := hso_ex
  have hseg_pens : seg.a :: seg.b :: seg.c :: seg.more = [p0, p1, p2] := segmentOfPens_mem_orig hso
  have hsa : seg.a = p0 := by injection hseg_pens
  have hsb : seg.b = p1 := by injection hseg_pens with _ h1; injection h1
  have hsc : seg.c = p2 := by injection hseg_pens with _ h1; injection h1 with _ h2; injection h2
  have hsm : seg.more = [] := by injection hseg_pens with _ h1; injection h1 with _ h2; injection h2 with _ h3
  have htr : segmentTrace .main [p0, p1, p2] 0 = [seg] :=
    segmentTrace_main_three_pens p0 p1 p2 seg hso
  have hsrcs := parseSegments_sources .main [p0, p1, p2] 0
  rw [htr] at hsrcs
  have hseg_src : seg.toSeg.source = ⟨1, 13 + N, by omega⟩ := by
    have hord : ∀ p ∈ seg.a :: seg.b :: seg.c :: seg.more,
        p.start.pivot.extremeAt ≤ p.stop.pivot.extremeAt := by
      intro p hp
      rw [hseg_pens] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · simp [p0, r0, r1, f0, f1, LocalFractal.extremeAt, mkS, MergedBar.singleton]; omega
      · simp [p1, r1, r2, f1, f2, LocalFractal.extremeAt, mkS, MergedBar.singleton]
      · simp [p2, r2, r3, f2, f3, LocalFractal.extremeAt, mkS, MergedBar.singleton]
    have hse := segment_toSeg_source_exact seg hord
    have h1 : seg.toSeg.source.first = 1 := by
      rw [hse.1, hsa]; simp [p0, r0, f0, LocalFractal.extremeAt, mkS, MergedBar.singleton]
    have h2 : seg.toSeg.source.last = 13 + N := by
      rw [hse.2]; simp only [hsc, hsm, List.getLast_singleton]
      simp [p2, r3, f3, LocalFractal.extremeAt, mkS, MergedBar.singleton]
    cases hsp : seg.toSeg.source with
    | mk fst lst ord =>
      rw [hsp] at h1 h2; dsimp at h1 h2; subst h1; subst h2; rfl
  simp only [List.map_cons, List.map_nil] at hsrcs
  rw [hseg_src] at hsrcs
  refine ⟨?_, hsrcs⟩
  have hlen := congrArg List.length hsrcs
  simpa using hlen

theorem segmentBase_unbounded18_eval (N : Nat) :
    let segs := ((segmentBase ⟨.up⟩ sixBarPenRule 0 .main).build (o1UnboundedRaw18 N)).seq.items
    segs.length = 1 ∧ segs.map Seg.source = [⟨1, 16 + N, by omega⟩] := by
  intro segs
  dsimp only [segs, segmentBase]
  rw [klineNormalize_unbounded18 N]
  set ms := unboundedMerged18 N
  let f0 : LocalFractal Nat :=
    ⟨0, mkS 2 0, mkS 0 1, ⟨mkPt 1, ⟨2, 2 + N, by omega⟩, 2, 2⟩, .bottom,
      by simp [classifyTriple, mkS, MergedBar.singleton, mkPt, Bar.strictUp, Bar.strictDown]⟩
  let f1 : LocalFractal Nat :=
    ⟨5, mkS 4 (5 + N), mkS 6 (6 + N), mkS 5 (7 + N), .top,
      by simp [classifyTriple, mkS, MergedBar.singleton, mkPt, Bar.strictUp, Bar.strictDown]⟩
  let f2 : LocalFractal Nat :=
    ⟨10, mkS 2 (10 + N), mkS 1 (11 + N), mkS 2 (12 + N), .bottom,
      by simp [classifyTriple, mkS, MergedBar.singleton, mkPt, Bar.strictUp, Bar.strictDown]⟩
  let f3 : LocalFractal Nat :=
    ⟨15, mkS 5 (15 + N), mkS 7 (16 + N), mkS 6 (17 + N), .top,
      by simp [classifyTriple, mkS, MergedBar.singleton, mkPt, Bar.strictUp, Bar.strictDown]⟩
  have hscan : scanLocalFractals ms = [f0, f1, f2, f3] := by
    simp only [ms, unboundedMerged18, scanLocalFractals, scanFractalsFrom, classifyTriple,
      mkS, MergedBar.singleton, mkPt, Bar.strictUp, Bar.strictDown, f0, f1, f2, f3]
    rfl
  have hno_rev : ∀ a ∈ [f0, f1, f2, f3], ∀ b ∈ [f0, f1, f2, f3], b.first ≤ a.first →
      decide (ValidPenPair sixBarPenRule ms a b) = false := by
    intro a _ b _ hle
    rw [decide_eq_false_iff_not]
    intro hvp
    have h1 := hvp.2.1
    omega
  have he01 : decide (ValidPenPair sixBarPenRule ms f0 f1) = true := by
    rw [decide_eq_true_iff]
    simp only [ValidPenPair, sixBarPenRule, f0, f1, ms, unboundedMerged18,
      LocalFractal.center, LocalFractal.extremeAt, LocalFractal.extreme, mkS, MergedBar.singleton,
      mkPt]
    refine ⟨by decide, by omega, by omega, by omega, by simp, ?_⟩
    simp [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]
  have he12 : decide (ValidPenPair sixBarPenRule ms f1 f2) = true := by
    rw [decide_eq_true_iff]
    simp only [ValidPenPair, sixBarPenRule, f1, f2, ms, unboundedMerged18,
      LocalFractal.center, LocalFractal.extremeAt, LocalFractal.extreme, mkS, MergedBar.singleton,
      mkPt]
    refine ⟨by decide, by omega, by omega, by omega, by simp, ?_⟩
    simp [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]
  have he23 : decide (ValidPenPair sixBarPenRule ms f2 f3) = true := by
    rw [decide_eq_true_iff]
    simp only [ValidPenPair, sixBarPenRule, f2, f3, ms, unboundedMerged18,
      LocalFractal.center, LocalFractal.extremeAt, LocalFractal.extreme, mkS, MergedBar.singleton,
      mkPt]
    refine ⟨by decide, by omega, by omega, by omega, by simp, ?_⟩
    simp [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]
  have hpiv : penPivots sixBarPenRule ms .preferEarlier = [f0, f1, f2, f3] :=
    penPivots_four_strict_alt sixBarPenRule ms f0 f1 f2 f3 hscan rfl rfl rfl rfl
      (by simp [f0, f2, LocalFractal.extreme, mkS, MergedBar.singleton, mkPt])
      (by simp [f1, f3, LocalFractal.extreme, mkS, MergedBar.singleton, mkPt])
      (by simp [f0, f1]) (by simp [f1, f2]) (by simp [f2, f3])
      he01 he12 he23 hno_rev
  have hrf01 : f0.kind ≠ f1.kind ∧ f0.first + 3 ≤ f1.first := ⟨by simp [f0, f1], by simp [f0, f1]⟩
  have hrf12 : f1.kind ≠ f2.kind ∧ f1.first + 3 ≤ f2.first := ⟨by simp [f1, f2], by simp [f1, f2]⟩
  have hrf23 : f2.kind ≠ f3.kind ∧ f2.first + 3 ≤ f3.first := ⟨by simp [f2, f3], by simp [f2, f3]⟩
  let r0 : RetainedFractal Nat := ⟨f0, none, by simp⟩
  let r1 : RetainedFractal Nat := ⟨f1, some f0, by simpa using hrf01⟩
  let r2 : RetainedFractal Nat := ⟨f2, some f1, by simpa using hrf12⟩
  let r3 : RetainedFractal Nat := ⟨f3, some f2, by simpa using hrf23⟩
  let p0 : Pen Nat := ⟨r0, r1, rfl⟩
  let p1 : Pen Nat := ⟨r1, r2, rfl⟩
  let p2 : Pen Nat := ⟨r2, r3, rfl⟩
  have hpens : parsePens sixBarPenRule ms .preferEarlier = [p0, p1, p2] := by
    unfold parsePens
    rw [hpiv]
    simp only [connectPivots, dite_eq_left hrf01, dite_eq_left hrf12, dite_eq_left hrf23]
    rfl
  rw [hpens]
  have hov : overlapsList p0.range [p1.range, p2.range] := by
    simp [overlapsList, p0, p1, p2, r0, r1, r2, r3, f0, f1, f2, f3,
      Pen.range, LocalFractal.extreme, mkS, MergedBar.singleton, mkPt]
  have hch3 : ([p0, p1, p2] : List (Pen Nat)).IsChain (fun a b => a.dir ≠ b.dir ∧ a.stop.pivot = b.start.pivot) := by
    simp [p0, p1, p2, r0, r1, r2, r3, f0, f1, f2, f3, Pen.dir]
  have hso_ex : ∃ seg, segmentOfPens 0 none [p0, p1, p2] = some seg := by
    cases h : segmentOfPens 0 none [p0, p1, p2] with
    | none =>
      simp [segmentOfPens, advances, p0, p1, p2, r0, r1, r2, r3, f0, f1, f2, f3,
        Pen.dir, Pen.range, LocalFractal.extreme, mkS, MergedBar.singleton, mkPt] at h
    | some seg => exact ⟨seg, rfl⟩
  obtain ⟨seg, hso⟩ := hso_ex
  have hseg_pens : seg.a :: seg.b :: seg.c :: seg.more = [p0, p1, p2] := segmentOfPens_mem_orig hso
  have hsa : seg.a = p0 := by injection hseg_pens
  have hsb : seg.b = p1 := by injection hseg_pens with _ h1; injection h1
  have hsc : seg.c = p2 := by injection hseg_pens with _ h1; injection h1 with _ h2; injection h2
  have hsm : seg.more = [] := by injection hseg_pens with _ h1; injection h1 with _ h2; injection h2 with _ h3
  have htr : segmentTrace .main [p0, p1, p2] 0 = [seg] :=
    segmentTrace_main_three_pens p0 p1 p2 seg hso
  have hsrcs := parseSegments_sources .main [p0, p1, p2] 0
  rw [htr] at hsrcs
  have hseg_src : seg.toSeg.source = ⟨1, 16 + N, by omega⟩ := by
    have hord : ∀ p ∈ seg.a :: seg.b :: seg.c :: seg.more,
        p.start.pivot.extremeAt ≤ p.stop.pivot.extremeAt := by
      intro p hp
      rw [hseg_pens] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · simp [p0, r0, r1, f0, f1, LocalFractal.extremeAt, mkS, MergedBar.singleton]; omega
      · simp [p1, r1, r2, f1, f2, LocalFractal.extremeAt, mkS, MergedBar.singleton]
      · simp [p2, r2, r3, f2, f3, LocalFractal.extremeAt, mkS, MergedBar.singleton]
    have hse := segment_toSeg_source_exact seg hord
    have h1 : seg.toSeg.source.first = 1 := by
      rw [hse.1, hsa]; simp [p0, r0, f0, LocalFractal.extremeAt, mkS, MergedBar.singleton]
    have h2 : seg.toSeg.source.last = 16 + N := by
      rw [hse.2]; simp only [hsc, hsm, List.getLast_singleton]
      simp [p2, r3, f3, LocalFractal.extremeAt, mkS, MergedBar.singleton]
    cases hsp : seg.toSeg.source with
    | mk fst lst ord =>
      rw [hsp] at h1 h2; dsimp at h1 h2; subst h1; subst h2; rfl
  simp only [List.map_cons, List.map_nil] at hsrcs
  rw [hseg_src] at hsrcs
  refine ⟨?_, hsrcs⟩
  have hlen := congrArg List.length hsrcs
  simpa using hlen

/-- **O1 主定理三（无上界定理）**：
对任意自然数 `N` 与三条主线笔规则 `oldPenRule`、`newPenRule`、`sixBarPenRule`，
均存在原始 K 线列 `raw : List (Bar Nat)`，使 `segmentBase ⟨.up⟩ r 0 .main` 恰产出 1 条基底段 `s`，
且该段覆盖的原始 K 线跨度满足 `N ≤ s.source.last - s.source.first`（单段即可任意长，以 K 线计无确认上界）。 -/
theorem o1_unbounded_single_segment_raw (r : PenRule)
    (hr : r = oldPenRule ∨ r = newPenRule ∨ r = sixBarPenRule) (N : Nat) :
    ∃ raw : List (Bar Nat),
      ∃ s : Seg Nat,
        ((segmentBase ⟨.up⟩ r 0 .main).build raw).seq.items = [s] ∧
        N ≤ s.source.last - s.source.first := by
  rcases hr with rfl | rfl | rfl
  · refine ⟨o1UnboundedRaw15 N, ?_⟩
    have h := segmentBase_unbounded15_eval oldPenRule (Or.inl rfl) N
    cases hitems : ((segmentBase ⟨.up⟩ oldPenRule 0 .main).build (o1UnboundedRaw15 N)).seq.items with
    | nil => simp [hitems] at h
    | cons s rest =>
      cases rest with
      | cons _ _ => simp [hitems] at h
      | nil =>
        rw [hitems] at h
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
        refine ⟨s, rfl, ?_⟩
        rw [h.2]; dsimp; omega
  · refine ⟨o1UnboundedRaw15 N, ?_⟩
    have h := segmentBase_unbounded15_eval newPenRule (Or.inr rfl) N
    cases hitems : ((segmentBase ⟨.up⟩ newPenRule 0 .main).build (o1UnboundedRaw15 N)).seq.items with
    | nil => simp [hitems] at h
    | cons s rest =>
      cases rest with
      | cons _ _ => simp [hitems] at h
      | nil =>
        rw [hitems] at h
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
        refine ⟨s, rfl, ?_⟩
        rw [h.2]; dsimp; omega
  · refine ⟨o1UnboundedRaw18 N, ?_⟩
    have h := segmentBase_unbounded18_eval N
    cases hitems : ((segmentBase ⟨.up⟩ sixBarPenRule 0 .main).build (o1UnboundedRaw18 N)).seq.items with
    | nil => simp [hitems] at h
    | cons s rest =>
      cases rest with
      | cons _ _ => simp [hitems] at h
      | nil =>
        rw [hitems] at h
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
        refine ⟨s, rfl, ?_⟩
        rw [h.2]; dsimp; omega

end

end ChanLab.Base
