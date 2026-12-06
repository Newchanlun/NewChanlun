module

public import Chan.Proofs.SegLandModel

/-!
# 线段主配置证明模型基础定理：闭式扫描、首笔定位、燃料确定性与完整良构（#2517）

本模块基于 `Chan.Proofs.SegLandModel` 的工作行证明模型与主干 `Chan.Defs.Base` 的
`observeBreakMain`、`segmentBreak .main`、`markFirstAbsorb`、`splicePen?`、`editConfirmOnce`，
在任意宇宙 `P : Type u`、任意 `[LinearOrder P]` 上建立：
1. 第一种情况闭式扫描 `scanLand` 与 `landIdx`，以及 `observeBreakMain_noGap_eq_scanLand`；
2. `markFirstAbsorb` 与 `modelCutAt` 的上界、奇偶、存在性与精确首笔定位引理；
3. `modelWinner` 的基础属性与完整结构提取；
4. 工作行证明模型的燃料无关确定性（`modelWalk_fuel_indep`、`modelRowTrace_deterministic`）
   与完整良构性（`modelRowTrace_wellformed`）。

主干 `Chan.Defs.Base.segmentTrace .main` 的对应公开定理见 `Chan.Proofs.SegLandMain`。
-/

@[expose] public section

namespace Chan.Proofs.SegLand

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open Chan.Proofs.PenBridge

universe u
variable {P : Type u} [LinearOrder P]

/-! ## 一、第一种情况的闭式扫描 `scanLand` 与 `landIdx` -/

/-- 证明模型用的第一种情况无缺口闭式扫描器；与主干 `observeBreakMain` 的等价关系由
`observeBreakMain_noGap_eq_scanLand` 给出。 -/
def scanLand (d : Dir) (tip base : P) : P → List (Pen P) → Option SegTermKind
  | _, [] => none
  | L, p :: ps =>
    let e := p.stop.pivot.extreme
    if advances d tip e then none
    else if p.dir ≠ d then
      if (p.start.pivot.extreme ≠ tip ∧ advances d.flip L e) ∨
         (p.start.pivot.extreme = tip ∧ advances d.flip base e) then some .noGap
      else scanLand d tip base (liftL d L e) ps
    else scanLand d tip base L ps

/-- 证明模型用的第一种情况命中下标扫描器：记录与 `scanLand` 配套的首次命中下标。 -/
def landIdx (d : Dir) (tip base L : P) (i : Nat) : List (Pen P) → Option Nat
  | [] => none
  | p :: ps =>
    let e := p.stop.pivot.extreme
    if advances d tip e then none
    else if p.dir ≠ d then
      if (p.start.pivot.extreme ≠ tip ∧ advances d.flip L e) ∨
         (p.start.pivot.extreme = tip ∧ advances d.flip base e) then some i
      else landIdx d tip base (liftL d L e) (i + 1) ps
    else landIdx d tip base L (i + 1) ps

theorem landIdx_spec (d : Dir) (tip base L : P) (i : Nat) (xs : List (Pen P)) :
    (landIdx d tip base L i xs).map (fun _ => SegTermKind.noGap) = scanLand d tip base L xs := by
  induction xs generalizing L i with
  | nil => rfl
  | cons p ps ih =>
    simp only [landIdx, scanLand]
    split_ifs <;> simp [ih]

theorem landIdx_append (d : Dir) (tip base L : P) (i k : Nat) (xs ys : List (Pen P))
    (h : landIdx d tip base L i xs = some k) :
    landIdx d tip base L i (xs ++ ys) = some k := by
  induction xs generalizing L i with
  | nil => simp [landIdx] at h
  | cons p ps ih =>
    simp only [landIdx, List.cons_append] at h ⊢
    by_cases h1 : advances d tip p.stop.pivot.extreme = true
    · rw [ite_eq_left h1] at h; contradiction
    rw [ite_eq_right h1] at h ⊢
    by_cases h2 : p.dir ≠ d
    · rw [ite_eq_left h2] at h ⊢
      by_cases h3 : (p.start.pivot.extreme ≠ tip ∧ advances d.flip L p.stop.pivot.extreme = true) ∨
          (p.start.pivot.extreme = tip ∧ advances d.flip base p.stop.pivot.extreme = true)
      · rw [ite_eq_left h3] at h ⊢; exact h
      · rw [ite_eq_right h3] at h ⊢; exact ih _ _ h
    · rw [ite_eq_right h2] at h ⊢; exact ih _ _ h

theorem landIdx_lower (d : Dir) (tip base L : P) (i k : Nat) (xs : List (Pen P))
    (h : landIdx d tip base L i xs = some k) : i ≤ k := by
  induction xs generalizing L i with
  | nil => simp [landIdx] at h
  | cons p ps ih =>
    simp only [landIdx] at h
    by_cases h1 : advances d tip p.stop.pivot.extreme = true
    · rw [ite_eq_left h1] at h; contradiction
    rw [ite_eq_right h1] at h
    by_cases h2 : p.dir ≠ d
    · rw [ite_eq_left h2] at h
      by_cases h3 : (p.start.pivot.extreme ≠ tip ∧ advances d.flip L p.stop.pivot.extreme = true) ∨
          (p.start.pivot.extreme = tip ∧ advances d.flip base p.stop.pivot.extreme = true)
      · rw [ite_eq_left h3] at h; cases h; exact le_rfl
      · rw [ite_eq_right h3] at h; exact Nat.le_trans (Nat.le_succ _) (ih _ _ h)
    · rw [ite_eq_right h2] at h; exact Nat.le_trans (Nat.le_succ _) (ih _ _ h)

theorem landIdx_last (d : Dir) (tip base L : P) (i : Nat) (ys : List (Pen P)) (p : Pen P) (k : Nat)
    (hnone : landIdx d tip base L i ys = none)
    (hsome : landIdx d tip base L i (ys ++ [p]) = some k) :
    k = i + ys.length := by
  induction ys generalizing L i with
  | nil =>
    simp only [List.nil_append, landIdx, List.length_nil, Nat.add_zero] at hsome ⊢
    by_cases h1 : advances d tip p.stop.pivot.extreme = true
    · rw [ite_eq_left h1] at hsome; contradiction
    rw [ite_eq_right h1] at hsome
    by_cases h2 : p.dir ≠ d
    · rw [ite_eq_left h2] at hsome
      by_cases h3 : (p.start.pivot.extreme ≠ tip ∧ advances d.flip L p.stop.pivot.extreme = true) ∨
          (p.start.pivot.extreme = tip ∧ advances d.flip base p.stop.pivot.extreme = true)
      · rw [ite_eq_left h3] at hsome; exact (Option.some.inj hsome).symm
      · rw [ite_eq_right h3] at hsome; simp at hsome
    · rw [ite_eq_right h2] at hsome; simp at hsome
  | cons q qs ih =>
    simp only [landIdx] at hnone
    simp only [List.cons_append, landIdx] at hsome
    by_cases h1 : advances d tip q.stop.pivot.extreme = true
    · rw [ite_eq_left h1] at hsome; contradiction
    rw [ite_eq_right h1] at hnone hsome
    by_cases h2 : q.dir ≠ d
    · rw [ite_eq_left h2] at hnone hsome
      by_cases h3 : (q.start.pivot.extreme ≠ tip ∧ advances d.flip L q.stop.pivot.extreme = true) ∨
          (q.start.pivot.extreme = tip ∧ advances d.flip base q.stop.pivot.extreme = true)
      · rw [ite_eq_left h3] at hnone; contradiction
      · rw [ite_eq_right h3] at hnone hsome
        have := ih _ (i + 1) hnone hsome; simp only [List.length_cons]; omega
    · rw [ite_eq_right h2] at hnone hsome
      have := ih _ (i + 1) hnone hsome; simp only [List.length_cons]; omega

private theorem observeBreakMain_aux (d : Dir) (tip base : P) (xs : List (Pen P)) (a : Pen P)
    (cap : advances d tip a.stop.pivot.extreme = false)
    (hc : (a :: xs).IsChain penLinks) (hg : penGeometry d xs)
    (L : P) (m : FeatureElem P)
    (hn : penNear d m.range = tip) (hf : penFar d m.range = L)
    (i : Nat) (v : List (FeatureElem P)) (c : Bool) :
    observeBreakMain d .noGap tip base i [m] v false c xs = scanLand d tip base L xs := by
  induction xs generalizing a L m i v c with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨link, chain⟩ := List.isChain_cons_cons.mp hc
    have cp : advances d tip p.start.pivot.extreme = false := by
      rwa [← (show a.stop.pivot = p.start.pivot from link)]
    have gs : penGeometry d ps := fun q hq => hg q (List.mem_cons_of_mem _ hq)
    by_cases abort : advances d tip p.stop.pivot.extreme = true
    · simp [observeBreakMain, scanLand, abort]
    have cab := Bool.eq_false_iff.mpr abort
    specialize ih p cab chain gs
    by_cases rev : p.dir ≠ d
    · have hfit := hg p (by simp) rev
      have hcap_e : advances d (penNear d m.range) (penNear d (modelElem p i).range) = false := by
        simpa [modelElem, hn, hfit.1] using cp
      have ⟨on, off⟩ := single_step d m (modelElem p i) hcap_e
      have hnear_e : penNear d (modelElem p i).range = p.start.pivot.extreme := hfit.1
      have hfar_e : penFar d (modelElem p i).range = p.stop.pivot.extreme := hfit.2
      rw [hn, hf, hnear_e, hfar_e] at on
      by_cases rt : rightTurn d (pushFeature d (modelElem p i) [m]) = true
      · have crit := on.mp rt
        have rt' := rt
        unfold rightTurn modelElem at rt'
        cases hu : (pushFeature d (modelElem p i) [m]).reverse with
        | nil => unfold modelElem at hu; simp [hu] at rt'
        | cons x rest =>
          unfold modelElem at hu
          cases rest with
          | nil => simp [hu] at rt'
          | cons y ys =>
            simp [hu] at rt'
            simp [observeBreakMain, scanLand, cab, rev, hu, rt', crit.1, crit.2]
      · have neg := Bool.eq_false_iff.mpr rt
        obtain ⟨n, hu, ht, he⟩ := off neg
        have hnot1 : ¬ (p.start.pivot.extreme ≠ tip ∧ advances d.flip L p.stop.pivot.extreme = true) :=
          mt on.mpr rt
        have hu_rev : (pushFeature d ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ [m]).reverse = [n] := by
          unfold modelElem at hu; simp [hu]
        by_cases htie : p.start.pivot.extreme = tip ∧ advances d.flip base p.stop.pivot.extreme = true
        · simp [observeBreakMain, scanLand, cab, rev, hu_rev, htie.1, htie.2]
        · have hnot2 : ¬ ((p.start.pivot.extreme ≠ tip ∧ advances d.flip L p.stop.pivot.extreme = true) ∨
              (p.start.pivot.extreme = tip ∧ advances d.flip base p.stop.pivot.extreme = true)) :=
            fun h => h.elim hnot1 htie
          have hcondF : (decide (p.start.pivot.extreme = tip) && advances d.flip base p.stop.pivot.extreme) = false := by
            cases h1 : decide (p.start.pivot.extreme = tip) <;> cases h2 : advances d.flip base p.stop.pivot.extreme
            · rfl
            · rfl
            · rfl
            · exact absurd ⟨of_decide_eq_true h1, h2⟩ htie
          have hlift : penFar d n.range = liftL d L p.stop.pivot.extreme := by
            rw [he, hf, hfar_e]
          have hnear_n : penNear d n.range = tip := by rw [ht, hn]
          have recur := ih (liftL d L p.stop.pivot.extreme) n hnear_n hlift (i + 1) v (c || recentFeatureTurn d.flip v)
          unfold modelElem at hu
          simp [observeBreakMain, scanLand, cab, rev, hu, hcondF, hnot2, recur]
    · have eq := not_not.mp rev
      have recur := ih L m hn hf (i + 1)
      simp [observeBreakMain, scanLand, cab, eq, recur]

/-- 在无缺口模式下，若 `f :: xs` 共端、满足 `penGeometry d` 且 `f.dir ≠ d`，从同侧单元素栈、空第二栈和两个 `false` 标记启动的 `observeBreakMain` 等于以 `f` 的端价初始化的 `scanLand`。 -/
theorem observeBreakMain_noGap_eq_scanLand (d : Dir) (f : Pen P) (xs : List (Pen P)) (i j : Nat)
    (hc : (f :: xs).IsChain penLinks) (hg : penGeometry d (f :: xs)) (hr : f.dir ≠ d) :
    observeBreakMain d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [modelElem f j] [] false false xs =
      scanLand d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme xs := by
  obtain ⟨hn, hf⟩ := hg f (by simp) hr
  have cap : advances d f.start.pivot.extreme f.stop.pivot.extreme = false := by
    rw [← hn, ← hf]
    cases d <;> simp [penNear, penFar, advances, f.range.ordered]
  exact observeBreakMain_aux d _ _ xs f cap hc (fun p h => hg p (List.mem_cons_of_mem _ h))
    _ _ hn hf i [] false

private theorem ite_eq_val {α : Type _} {c : Prop} [Decidable c] {a b x : α}
    (h : (if c then a else b) = x) : a = x ∨ b = x := by
  by_cases hc : c <;> simp [hc] at h <;> simp [h]

theorem observeBreakMain_kind (d : Dir) (kind : SegTermKind) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (ft st : Bool) (xs : List (Pen P)) (r : SegTermKind)
    (h : observeBreakMain d kind tip base i u v ft st xs = some r) : r = kind := by
  induction xs generalizing i u v ft st with
  | nil => simp [observeBreakMain] at h
  | cons p ps ih =>
    unfold observeBreakMain at h
    dsimp only at h
    by_cases h1 : (kind = .noGap && advances d tip p.stop.pivot.extreme) = true
    · rw [ite_eq_left h1] at h; contradiction
    rw [ite_eq_right h1] at h
    cases kind with
    | noGap =>
      dsimp only at h
      rcases ite_eq_val h with h2 | h2
      · exact (Option.some.inj h2).symm
      · exact ih _ _ _ _ _ h2
    | secondFractal =>
      dsimp only at h
      rcases ite_eq_val h with h2 | h2
      · exact (Option.some.inj h2).symm
      · rcases ite_eq_val h2 with h3 | h3
        · contradiction
        · exact ih _ _ _ _ _ h3

theorem short_obsLand_none (d : Dir) (f : Pen P) (xs : List (Pen P)) (i j : Nat)
    (ch : (f :: xs).IsChain penLinks) (hr : f.dir ≠ d) (hlen : xs.length ≤ 1) :
    observeBreakMain d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [modelElem f j] [] false false xs = none := by
  cases xs with
  | nil => rfl
  | cons s rest =>
    cases rest with
    | cons _ _ => simp at hlen
    | nil =>
      have hs_dir : s.dir = d := other_dir (dir_next (List.isChain_cons_cons.mp ch).1) hr
      simp [observeBreakMain, hs_dir]

/-! ## 二、`markFirstAbsorb` 与 `modelCutAt` 的定位与保持性质 -/

theorem markFirstAbsorb_le (d : Dir) (tip base L : P) (i last : Nat) (xs : List (Pen P))
    (hlast : last ≤ i - 1) (hi : 1 ≤ i) :
    markFirstAbsorb d tip base L i last xs ≤ i - 1 + xs.length := by
  induction xs generalizing i last L with
  | nil => simp [markFirstAbsorb]; omega
  | cons p ps ih =>
    simp only [markFirstAbsorb, List.length_cons]
    split_ifs
    · omega
    · have := ih p.stop.pivot.extreme (i + 1) i (by omega) (by omega); omega
    · have := ih L (i + 1) last (by omega) (by omega); omega
    · have := ih L (i + 1) last (by omega) (by omega); omega

theorem markFirstAbsorb_even (d : Dir) (tip base L : P) (prev : Pen P) (i last : Nat) (xs : List (Pen P))
    (ch : (prev :: xs).IsChain penLinks)
    (hlast : last % 2 = 0)
    (hpar : prev.dir = d ↔ i % 2 = 0) :
    markFirstAbsorb d tip base L i last xs % 2 = 0 := by
  induction xs generalizing prev i last L with
  | nil => exact hlast
  | cons p ps ih =>
    obtain ⟨hlink, htail⟩ := List.isChain_cons_cons.mp ch
    have hneq : prev.dir ≠ p.dir := dir_next hlink
    have hpar' : p.dir = d ↔ (i + 1) % 2 = 0 := by
      cases h1 : prev.dir <;> cases h2 : p.dir <;> cases hd : d <;> simp_all <;> omega
    simp only [markFirstAbsorb]
    split_ifs with h1 h2 h3
    · exact hlast
    · have hprev_d : prev.dir = d := other_dir hneq.symm h1
      have hi_even : i % 2 = 0 := hpar.mp hprev_d
      exact ih p.stop.pivot.extreme p (i + 1) i htail hi_even hpar'
    · exact ih L p (i + 1) last htail hlast hpar'
    · exact ih L p (i + 1) last htail hlast hpar'

theorem modelCutAt_take_eq (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat) (c : WorkCut P)
    (h : modelCutAt d f (xs.take k) k = some c) :
    modelCutAt d f xs k = some c := by
  unfold modelCutAt at h ⊢
  simp only [List.take_take, Nat.min_self] at h
  set j := markFirstAbsorb d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k)
  by_cases hj : j = 0
  · rw [ite_eq_left hj] at h ⊢; exact h
  · rw [ite_eq_right hj] at h ⊢
    cases hget : (f :: xs.take k)[j]? with
    | none => rw [hget] at h; contradiction
    | some p =>
      rw [hget] at h
      have hp' : (f :: xs)[j]? = some p := by
        cases hj' : j with
        | zero => exact absurd hj' hj
        | succ j' =>
          rw [hj'] at hget
          simp only [List.getElem?_cons_succ] at hget ⊢
          simp only [List.getElem?_take] at hget
          split at hget
          · exact hget
          · contradiction
      rw [hp']; exact h

theorem modelCutAt_bounds (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat) (c : WorkCut P)
    (hc : modelCutAt d f xs k = some c) :
    c.extra ≤ k ∧ c.extra ≤ xs.length ∧ c.head.start = f.start ∧ c.head.dir = f.dir := by
  unfold modelCutAt at hc
  generalize hj : markFirstAbsorb d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k) = j at hc
  have hle : j ≤ (xs.take k).length := by
    have := markFirstAbsorb_le d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k) (by omega) (by omega)
    omega
  simp only [List.length_take] at hle
  by_cases hz : j = 0
  · subst hz; simp only [ite_true, Option.some.injEq] at hc; subst hc
    exact ⟨Nat.zero_le _, Nat.zero_le _, rfl, rfl⟩
  · rw [ite_eq_right hz] at hc
    cases hget : (f :: xs)[j]? with
    | none => rw [hget] at hc; contradiction
    | some p =>
      rw [hget] at hc
      dsimp only at hc
      cases hsp : splicePen? f p with
      | none => rw [hsp] at hc; contradiction
      | some g =>
        rw [hsp] at hc; cases hc
        have hst := (splice_ends hsp).1
        exact ⟨by dsimp; omega, by dsimp; omega, hst, by simp only [Pen.dir, hst]⟩

theorem modelCutAt_stop_pivot {d : Dir} {f : Pen P} {xs : List (Pen P)} {k : Nat} {c : WorkCut P}
    (hc : modelCutAt d f xs k = some c) :
    ∃ p, (f :: xs)[c.extra]? = some p ∧ c.head.stop.pivot = p.stop.pivot := by
  unfold modelCutAt at hc
  generalize hj : markFirstAbsorb d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k) = j at hc
  by_cases hz : j = 0
  · subst hz; simp only [ite_true, Option.some.injEq] at hc; subst hc; exact ⟨f, rfl, rfl⟩
  · rw [ite_eq_right hz] at hc
    cases hget : (f :: xs)[j]? with
    | none => rw [hget] at hc; contradiction
    | some p =>
      rw [hget] at hc
      dsimp only at hc
      cases hsp : splicePen? f p with
      | none => rw [hsp] at hc; contradiction
      | some g =>
        rw [hsp] at hc; cases hc
        exact ⟨p, hget, (splice_ends hsp).2⟩

theorem modelCutAt_even_chain (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat) (c : WorkCut P)
    (ch : (f :: xs).IsChain penLinks) (hr : f.dir ≠ d) (hc : modelCutAt d f xs k = some c) :
    c.extra % 2 = 0 ∧ (c.apply xs).IsChain penLinks := by
  unfold modelCutAt at hc
  generalize hj : markFirstAbsorb d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k) = j at hc
  have hch_take : (f :: xs.take k).IsChain penLinks := by
    have : (f :: xs).take (k + 1) = f :: xs.take k := rfl
    exact this ▸ ch.take (k + 1)
  have heven : j % 2 = 0 := by
    rw [← hj]
    exact markFirstAbsorb_even d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme f 1 0 (xs.take k)
      hch_take rfl (by simp [hr])
  by_cases hz : j = 0
  · subst hz; simp only [ite_true, Option.some.injEq] at hc; subst hc; exact ⟨rfl, ch⟩
  · rw [ite_eq_right hz] at hc
    cases hget : (f :: xs)[j]? with
    | none => rw [hget] at hc; contradiction
    | some p =>
      rw [hget] at hc
      dsimp only at hc
      cases hsp : splicePen? f p with
      | none => rw [hsp] at hc; contradiction
      | some g =>
        rw [hsp] at hc; cases hc
        refine ⟨heven, ?_⟩
        dsimp only [WorkCut.apply]
        obtain ⟨_, hstop⟩ := splice_ends hsp
        cases hdrop : xs.drop j with
        | nil => simp
        | cons q qs =>
          have hj1 : j = (j - 1) + 1 := by omega
          have hget' : xs[j - 1]? = some p := by
            rw [hj1] at hget; simpa using hget
          have hdrop_prev : xs.drop (j - 1) = p :: q :: qs := by
            obtain ⟨hlt, hget_eq⟩ := List.getElem?_eq_some_iff.mp hget'
            have h1 : xs.drop (j - 1) = p :: xs.drop ((j - 1) + 1) := by
              rw [List.drop_eq_getElem_cons hlt, hget_eq]
            rw [h1, ← hj1, hdrop]
          have hch_sub : (p :: q :: qs).IsChain penLinks := by
            rw [← hdrop_prev]; exact ch.tail.drop (j - 1)
          obtain ⟨hpq, hq_ch⟩ := List.isChain_cons_cons.mp hch_sub
          exact List.isChain_cons_cons.mpr ⟨by change g.stop.pivot = q.start.pivot; rw [hstop]; exact hpq, hq_ch⟩

private theorem markFirstAbsorb_valid (d : Dir) (tip base L : P) (i last : Nat) (qs : List (Pen P))
    (all : List (Pen P)) (f : Pen P) (hr : f.dir ≠ d)
    (hlen : ∀ j (hj : j < qs.length), all[i + j]? = qs[j]? ∧ f.start.pivot.first ≤ qs[j].start.pivot.first)
    (hlast : last = 0 ∨ ∃ p, all[last]? = some p ∧ p.dir = f.dir ∧ f.start.pivot.first ≤ p.start.pivot.first) :
    let m := markFirstAbsorb d tip base L i last qs
    m = 0 ∨ ∃ p, all[m]? = some p ∧ p.dir = f.dir ∧ f.start.pivot.first ≤ p.start.pivot.first := by
  induction qs generalizing L i last with
  | nil => exact hlast
  | cons q qs ih =>
    have hq0 := hlen 0 (by simp)
    have hq_idx : all[i]? = some q := by simpa using hq0.1
    have hq_le : f.start.pivot.first ≤ q.start.pivot.first := hq0.2
    have hlen' : ∀ j (hj : j < qs.length), all[i + 1 + j]? = qs[j]? ∧ f.start.pivot.first ≤ qs[j].start.pivot.first := by
      intro j hj
      have h := hlen (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h
    simp only [markFirstAbsorb]
    split
    · rename_i rev
      have qdir : q.dir = f.dir := by cases eq1 : q.dir <;> cases eq2 : f.dir <;> cases d <;> simp_all
      split
      · exact hlast
      · split
        · exact ih q.stop.pivot.extreme (i + 1) i hlen' (Or.inr ⟨q, hq_idx, qdir, hq_le⟩)
        · exact ih L (i + 1) last hlen' hlast
    · exact ih L (i + 1) last hlen' hlast

theorem modelCutAt_exists (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat)
    (ch : (f :: xs).IsChain penLinks) (hr : f.dir ≠ d) :
    ∃ c, modelCutAt d f xs k = some c := by
  have hv := markFirstAbsorb_valid d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k) (f :: xs) f hr
    (by
      intro j hj
      have hjk : j < xs.length := lt_of_lt_of_le hj (by simp)
      have htake : (xs.take k)[j] = xs[j] := by simp [List.getElem_take]
      constructor
      · simp [Nat.add_comm 1 j, show j < k by simp at hj; omega]
      · rw [htake]; exact chain_first_le ch xs[j] (List.getElem_mem hjk))
    (Or.inl rfl)
  dsimp only at hv
  unfold modelCutAt
  rcases hv with h0 | ⟨p, hp, hd, hle⟩
  · exact ⟨⟨f, 0⟩, by simp [h0]⟩
  · by_cases hz : markFirstAbsorb d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k) = 0
    · exact ⟨⟨f, 0⟩, by simp [hz]⟩
    · obtain ⟨g, hg, _⟩ := splice_ready f p hd hle
      exact ⟨⟨g, markFirstAbsorb d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k)⟩,
        by simp [hz, hp, hg]⟩

private theorem chain_last_link' {b : Pen P} {mid xs : List (Pen P)} {s : Pen P}
    (ch : (b :: (mid ++ s :: xs)).IsChain penLinks) :
    penLinks ((b :: mid).getLast (by simp)) s ∧ (s :: xs).IsChain penLinks := by
  induction mid generalizing b with
  | nil => exact List.isChain_cons_cons.mp ch
  | cons u us ih =>
    have ch' := (List.isChain_cons_cons.mp ch).2
    simpa [List.getLast_cons (List.cons_ne_nil u us)] using ih ch'

private theorem liftL_eq_stop (d : Dir) (L e : P) (h : advances d.flip L e ≠ true) :
    liftL d L e = e := by
  cases d <;> simp_all [liftL, advances, Dir.flip] <;> grind

private theorem liftL_eq_L (d : Dir) (L e : P) (h : advances d.flip L e = true) :
    liftL d L e = L := by
  cases d <;> simp_all [liftL, advances, Dir.flip] <;> grind

private theorem locate_land_aux (d : Dir) (tip base : P) (b a : Pen P) (mid xs : List (Pen P)) (last k : Nat)
    (ch : (b :: (mid ++ xs)).IsChain penLinks)
    (ha : a = (b :: mid).getLast (by simp))
    (hb : b.dir ≠ d) (ha_dir : a.dir ≠ d)
    (hsk : skips d tip b.stop.pivot.extreme mid)
    (hit : landIdx d tip base b.stop.pivot.extreme (last + mid.length + 1) xs = some k) :
    ∃ (pre : List (Pen P)) (b' : Pen P) (mid' : List (Pen P)) (s t : Pen P) (tail : List (Pen P)),
      b :: (mid ++ xs) = pre ++ b' :: (mid' ++ s :: t :: tail) ∧
      k = last + pre.length + mid'.length + 2 ∧
      markFirstAbsorb d tip base b.stop.pivot.extreme (last + mid.length + 1) last
        (xs.take (k - (last + mid.length))) = last + pre.length ∧
      b.start.pivot.first ≤ b'.start.pivot.first ∧
      b'.dir = b.dir ∧
      (b' = b ∨ advances d tip b'.stop.pivot.extreme = false) ∧
      skips d tip b'.stop.pivot.extreme mid' ∧
      advances d tip s.stop.pivot.extreme = false ∧
      advances d tip t.stop.pivot.extreme = false ∧
      s.dir = d ∧ t.dir ≠ d ∧
      ((t.start.pivot.extreme ≠ tip ∧ advances d.flip b'.stop.pivot.extreme t.stop.pivot.extreme = true) ∨
       (t.start.pivot.extreme = tip ∧ advances d.flip base t.stop.pivot.extreme = true)) := by
  induction xs using List.twoStepInduction generalizing b a mid last with
  | nil => simp [landIdx] at hit
  | singleton s =>
    have ⟨has, _⟩ := chain_last_link' ch
    rw [← ha] at has
    have hs := other_dir (dir_next has) ha_dir
    simp [landIdx, hs] at hit
  | cons_cons s t tail ih _ =>
    have ⟨has, hst_all⟩ := chain_last_link' ch
    rw [← ha] at has
    obtain ⟨hst, htail⟩ := List.isChain_cons_cons.mp hst_all
    have hs := other_dir (dir_next has) ha_dir
    have ht : t.dir ≠ d := by simpa [hs, ne_comm] using dir_next hst
    have teq : t.dir = b.dir := by cases eb : b.dir <;> cases et : t.dir <;> cases d <;> simp_all
    by_cases cs : advances d tip s.stop.pivot.extreme = true
    · simp [landIdx, cs] at hit
    have cs' : advances d tip s.stop.pivot.extreme = false := Bool.eq_false_iff.mpr cs
    by_cases ct : advances d tip t.stop.pivot.extreme = true
    · simp [landIdx, cs, ct, hs] at hit
    have ct' : advances d tip t.stop.pivot.extreme = false := Bool.eq_false_iff.mpr ct
    by_cases hhit :
        (t.start.pivot.extreme ≠ tip ∧ advances d.flip b.stop.pivot.extreme t.stop.pivot.extreme = true) ∨
        (t.start.pivot.extreme = tip ∧ advances d.flip base t.stop.pivot.extreme = true)
    · have hk : last + mid.length + 2 = k := by
        simp only [landIdx, cs', ct', Bool.false_eq_true, ite_false, not_not.mpr hs, eq_true ht, ite_true,
          eq_true hhit] at hit
        exact Option.some.inj hit
      subst k
      refine ⟨[], b, mid, s, t, tail, by simp, by simp, ?_, le_rfl, rfl, Or.inl rfl, hsk, cs', ct', hs, ht, hhit⟩
      have hsub : last + mid.length + 2 - (last + mid.length) = 2 := by omega
      rw [hsub]
      simp [markFirstAbsorb, hs, ht, hhit]
    · by_cases br : advances d.flip b.stop.pivot.extreme t.stop.pivot.extreme = true
      · have tie : t.start.pivot.extreme = tip := by
          by_contra hne; exact hhit (Or.inl ⟨hne, br⟩)
        have hliftL := liftL_eq_L d b.stop.pivot.extreme t.stop.pivot.extreme br
        have hrec : landIdx d tip base b.stop.pivot.extreme (last + (mid ++ [s, t]).length + 1) tail = some k := by
          have h1 : landIdx d tip base b.stop.pivot.extreme (last + mid.length + 1 + 1 + 1) tail = some k := by
            simp only [landIdx, cs', ct', Bool.false_eq_true, ite_false, not_not.mpr hs, eq_true ht, ite_true,
              eq_false hhit, hliftL] at hit
            exact hit
          simpa [List.length_append, Nat.add_assoc] using h1
        have hlow := landIdx_lower _ _ _ _ _ _ _ hrec
        have ch' : (b :: ((mid ++ [s, t]) ++ tail)).IsChain penLinks := by simpa [List.append_assoc] using ch
        have ha' : t = (b :: (mid ++ [s, t])).getLast (by simp) := by
          simp [List.getLast_append_of_ne_nil]
        have hsk' : skips d tip b.stop.pivot.extreme (mid ++ [s, t]) := by
          intro p hp
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with h | rfl | rfl
          · exact hsk p h
          · exact ⟨cs', fun h => absurd hs h⟩
          · exact ⟨ct', fun _ => ⟨tie, br⟩⟩
        obtain ⟨pre, b', mid', u, v, z, eq, hk, hm, hle, hd, hcap, hsk2, hu, hv, hud, hvd, hvhit⟩ :=
          ih b t (mid ++ [s, t]) last ch' ha' hb ht hsk' hrec
        refine ⟨pre, b', mid', u, v, z, by simpa [List.append_assoc] using eq, hk, ?_, hle, hd, hcap,
          hsk2, hu, hv, hud, hvd, hvhit⟩
        have htake : k - (last + mid.length) = (k - (last + (mid ++ [s, t]).length)) + 2 := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hlow ⊢; omega
        have hnot : ¬(advances d b.stop.pivot.extreme t.stop.pivot.extreme = true ∨
            t.stop.pivot.extreme = b.stop.pivot.extreme) := by
          rw [not_adv_flip_iff]; exact not_not.mpr br
        rw [htake]; simp only [List.take_succ_cons, markFirstAbsorb]
        rw [ite_eq_right (not_not.mpr hs), ite_eq_left ht, ite_eq_right hhit, ite_eq_right hnot]
        simpa [List.length_append, Nat.add_assoc] using hm
      · have hliftS := liftL_eq_stop d b.stop.pivot.extreme t.stop.pivot.extreme br
        have hrec : landIdx d tip base t.stop.pivot.extreme ((last + mid.length + 2) + ([] : List (Pen P)).length + 1) tail = some k := by
          have h1 : landIdx d tip base t.stop.pivot.extreme (last + mid.length + 1 + 1 + 1) tail = some k := by
            simp only [landIdx, cs', ct', Bool.false_eq_true, ite_false, not_not.mpr hs, eq_true ht, ite_true,
              eq_false hhit, hliftS] at hit
            exact hit
          simpa [Nat.add_assoc] using h1
        have hlow := landIdx_lower _ _ _ _ _ _ _ hrec
        obtain ⟨pre1, b', mid', u, v, z, eq, hk, hm, hle, hd, hcap, hsk2, hu, hv, hud, hvd, hvhit⟩ :=
          ih t t [] (last + mid.length + 2) (by simpa using htail) rfl ht ht (by intro p hp; simp at hp) hrec
        have hbt : b.start.pivot.first ≤ t.start.pivot.first := chain_first_le ch t (by simp)
        have hpre_eq : b :: (mid ++ s :: t :: tail) = (b :: mid ++ [s] ++ pre1) ++ b' :: (mid' ++ u :: v :: z) := by
          have : t :: tail = pre1 ++ b' :: (mid' ++ u :: v :: z) := by simpa using eq
          simp [List.append_assoc, this]
        have hlen : (b :: mid ++ [s] ++ pre1).length = mid.length + 2 + pre1.length := by simp; omega
        have hle_b' : b.start.pivot.first ≤ b'.start.pivot.first := hbt.trans hle
        have htake : k - (last + mid.length) = (k - (last + mid.length + 2 + ([] : List (Pen P)).length)) + 2 := by
          simp at hlow ⊢; omega
        have habs : advances d b.stop.pivot.extreme t.stop.pivot.extreme = true ∨
            t.stop.pivot.extreme = b.stop.pivot.extreme := (not_adv_flip_iff d _ _).mpr br
        refine ⟨b :: mid ++ [s] ++ pre1, b', mid', u, v, z, hpre_eq, by rw [hlen]; omega, ?_, hle_b',
          hd.trans teq, Or.inr (hcap.elim (fun h => h ▸ ct') id), hsk2, hu, hv, hud, hvd, hvhit⟩
        rw [htake]; simp only [List.take_succ_cons, markFirstAbsorb]
        rw [ite_eq_right (not_not.mpr hs), ite_eq_left ht, ite_eq_right hhit, ite_eq_left habs]
        have hm' : markFirstAbsorb d tip base t.stop.pivot.extreme (last + mid.length + 1 + 1 + 1) (last + mid.length + 1 + 1)
            (tail.take (k - (last + mid.length + 2 + ([] : List (Pen P)).length))) = last + mid.length + 2 + pre1.length := by
          simpa [Nat.add_assoc] using hm
        rw [hm', hlen]; omega

theorem locate_land_all (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat)
    (ch : (f :: xs).IsChain penLinks) (hr : f.dir ≠ d)
    (hit : landIdx d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 xs = some k) :
    ∃ (pre : List (Pen P)) (b' : Pen P) (mid' : List (Pen P)) (s t : Pen P) (tail : List (Pen P)),
      f :: xs = pre ++ b' :: (mid' ++ s :: t :: tail) ∧
      k = pre.length + mid'.length + 2 ∧
      markFirstAbsorb d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k) = pre.length ∧
      f.start.pivot.first ≤ b'.start.pivot.first ∧
      b'.dir = f.dir ∧
      (b' = f ∨ advances d f.start.pivot.extreme b'.stop.pivot.extreme = false) ∧
      skips d f.start.pivot.extreme b'.stop.pivot.extreme mid' ∧
      advances d f.start.pivot.extreme s.stop.pivot.extreme = false ∧
      advances d f.start.pivot.extreme t.stop.pivot.extreme = false ∧
      s.dir = d ∧ t.dir ≠ d ∧
      ((t.start.pivot.extreme ≠ f.start.pivot.extreme ∧ advances d.flip b'.stop.pivot.extreme t.stop.pivot.extreme = true) ∨
       (t.start.pivot.extreme = f.start.pivot.extreme ∧ advances d.flip f.stop.pivot.extreme t.stop.pivot.extreme = true)) := by
  simpa using locate_land_aux d f.start.pivot.extreme f.stop.pivot.extreme f f [] xs 0 k
    (by simpa using ch) rfl hr hr (by intro p hp; simp at hp) (by simpa using hit)

theorem modelCutAt_located (d : Dir) (f b : Pen P) (xs pre rest : List (Pen P)) (k : Nat)
    (eq : f :: xs = pre ++ b :: rest)
    (hm : markFirstAbsorb d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k) = pre.length)
    (le : f.start.pivot.first ≤ b.start.pivot.first) (hd : b.dir = f.dir) :
    ∃ c, modelCutAt d f xs k = some c ∧ c.extra = pre.length ∧
      c.head.start = f.start ∧ c.head.stop.pivot = b.stop.pivot := by
  cases pre with
  | nil =>
    simp at eq; cases eq.1
    exact ⟨⟨f, 0⟩, by simp [modelCutAt, hm], rfl, rfl, rfl⟩
  | cons a ps =>
    obtain ⟨g, hg, ha, hb⟩ := splice_ready f b hd le
    have idx : (f :: xs)[(a :: ps).length]? = some b := by rw [eq]; simp
    have hne : (a :: ps).length ≠ 0 := by simp
    refine ⟨⟨g, (a :: ps).length⟩, ?_, rfl, ha, hb⟩
    unfold modelCutAt
    dsimp only
    rw [hm, ite_eq_right hne, idx]
    simp [hg]

theorem modelCutAt_apply_good (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat) (c : WorkCut P)
    (ch : (f :: xs).IsChain penLinks) (hg : ∀ d', penGeometry d' (f :: xs)) (hr : f.dir ≠ d)
    (hit : landIdx d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 xs = some k)
    (hc : modelCutAt d f xs k = some c) :
    (c.apply xs).IsChain penLinks ∧ ∀ d', penGeometry d' (c.apply xs) := by
  obtain ⟨pre, b', mid', s, t, tail, heq, _, hm, hle, hdir, hcap, _⟩ := locate_land_all d f xs k ch hr hit
  obtain ⟨c', hc', hex, hst, hstop⟩ := modelCutAt_located d f b' xs pre (mid' ++ s :: t :: tail) k heq hm hle hdir
  rw [hc] at hc'; cases hc'
  have hch_app : (c.apply xs).IsChain penLinks := (modelCutAt_even_chain d f xs k c ch hr hc).2
  refine ⟨hch_app, ?_⟩
  intro d' q hq qrev
  simp only [WorkCut.apply, List.mem_cons] at hq
  rcases hq with rfl | hmem
  · have hqdir : c.head.dir = f.dir := by simp only [Pen.dir, hst]
    by_cases hdd : d' = d
    · subst hdd
      have hcap' : advances d' f.start.pivot.extreme b'.stop.pivot.extreme = false := by
        rcases hcap with hbf | h0
        · rw [hbf]
          obtain ⟨hn, hf⟩ := hg d' f (by simp) hr
          rw [← hn, ← hf]
          cases d' <;> simp [penNear, penFar, advances, f.range.ordered]
        · exact h0
      have hst_e : c.head.start.pivot.extreme = f.start.pivot.extreme := by rw [hst]
      have hstop_e : c.head.stop.pivot.extreme = b'.stop.pivot.extreme := by rw [hstop]
      unfold penFits
      rw [hst_e, hstop_e]
      cases hd' : d' <;> simp_all [Pen.range, penNear, penFar, advances]
    · have hfd' : f.dir = d' := by
        cases h1 : f.dir <;> cases h2 : d <;> cases h3 : d' <;> simp_all
      exact absurd (hqdir.trans hfd') qrev
  · exact hg d' q (List.mem_cons_of_mem _ (List.mem_of_mem_drop hmem)) qrev

/-! ## 三、`modelWinner` 基础属性与完整结构提取 -/

private theorem modelAtTime_none_of_short (i carry : Nat) (ps : List (Pen P)) (hlen : ps.length < 6) :
    modelAtTime i carry ps = none := by
  unfold modelAtTime
  cases ps with
  | nil => rfl
  | cons a rest =>
    apply List.findSome?_eq_none_iff.mpr
    intro n hn
    simp only [sizes, List.mem_map, List.mem_range] at hn
    obtain ⟨m, hm, rfl⟩ := hn
    have hdrop_len : ((a :: rest).drop (3 + 2 * m)).length < 3 := by
      simp only [List.length_drop, List.length_cons] at hlen hm ⊢; omega
    have hbrk : segmentBreak .main a.dir ((a :: rest).take (3 + 2 * m)) ((a :: rest).drop (3 + 2 * m)) = none := by
      unfold segmentBreak
      cases (stdFeatureSeq a.dir (featureSeq a.dir ((a :: rest).take (3 + 2 * m)))).getLast? with
      | none => rfl
      | some _ =>
        cases h0 : (a :: rest).drop (3 + 2 * m) with
        | nil => rfl
        | cons _ r1 =>
          cases r1 with
          | nil => rfl
          | cons _ r2 =>
            cases r2 with
            | nil => rfl
            | cons _ _ => rw [h0] at hdrop_len; simp at hdrop_len; omega
    simp [hbrk]

theorem modelWinner_none_of_short (i carry : Nat) (ps : List (Pen P)) (hlen : ps.length < 6) :
    modelWinner i carry ps = none := by
  unfold modelWinner
  apply List.findSome?_eq_none_iff.mpr
  intro pre hpre
  obtain ⟨z, hz⟩ := (List.mem_inits _ _).mp hpre
  have hlen_pre : pre.length < 6 := by
    have := congrArg List.length hz; simp at this; omega
  exact modelAtTime_none_of_short i carry pre hlen_pre

theorem modelWinner_base_props (ps : List (Pen P)) (w : WorkWin P)
    (hw : modelWinner 0 0 ps = some w) :
    3 ≤ w.size ∧ w.size % 2 = 1 ∧ w.size + 3 ≤ ps.length ∧
    w.row.seg.firstPen = 0 ∧ w.row.endVertex = w.size ∧
    segmentOfPens 0 w.row.seg.endedBy (ps.take w.size) = some w.row.seg ∧
    ∃ (a f s0 t0 : Pen P) (rest : List (Pen P)) (r : SegTermKind) (k t : Nat),
      t ≤ ps.length ∧ t = w.size + k + 1 ∧
      modelAtTime 0 0 (ps.take t) = some w ∧
      (∀ t' < t, modelAtTime 0 0 (ps.take t') = none) ∧
      ps.head? = some a ∧
      w.row.seg.a = a ∧
      w.row.seg.endedBy = some r ∧
      w.row.confirmIdx = some k ∧
      ps.drop w.size = f :: s0 :: t0 :: rest ∧
      f.dir ≠ a.dir ∧
      overlapsList f.range [s0.range, t0.range] ∧
      segmentBreak .main a.dir (ps.take w.size) ((ps.take t).drop w.size) = some r ∧
      2 ≤ k ∧ k ≤ ps.length - w.size - 1 ∧
      w.cut.extra ≤ k ∧ w.cut.extra ≤ ps.length - w.size - 1 ∧
      w.cut.head.start = f.start ∧ w.cut.head.dir = f.dir ∧
      (if r = .noGap then modelCutAt a.dir f ((ps.take t).drop (w.size + 1)) k else some ⟨f, 0⟩) = some w.cut := by
  obtain ⟨t, ht_le, hat_orig, hmin⟩ := (inits_clock ps (modelAtTime 0 0) w).mp hw
  have hat := hat_orig
  set pre := ps.take t
  have hpre_len : pre.length = t := List.length_take_of_le ht_le
  unfold modelAtTime at hat
  cases hpre_eq : pre with
  | nil => rw [hpre_eq] at hat; contradiction
  | cons a pre_tl =>
    rw [hpre_eq] at hat
    obtain ⟨n, hn_mem, hcand⟩ := List.exists_of_findSome?_eq_some hat
    simp only [sizes, List.mem_map, List.mem_range] at hn_mem
    obtain ⟨m, hm_lt, rfl⟩ := hn_mem
    dsimp only at hcand
    set n := 3 + 2 * m
    set chunk := (a :: pre_tl).take n
    set after := (a :: pre_tl).drop n
    cases hbrk : segmentBreak .main a.dir chunk after with
    | none => rw [hbrk] at hcand; contradiction
    | some r =>
      rw [hbrk] at hcand
      dsimp only at hcand
      cases hseg : segmentOfPens 0 (some r) chunk with
      | none => rw [hseg] at hcand; contradiction
      | some seg =>
        rw [hseg] at hcand
        cases hafter : after with
        | nil => rw [hafter] at hcand; contradiction
        | cons f rest_a =>
          rw [hafter] at hcand
          dsimp only at hcand
          set k := rest_a.length
          cases hcut : (if r = .noGap then modelCutAt a.dir f rest_a k else some ⟨f, 0⟩) with
          | none => rw [hcut] at hcand; contradiction
          | some c =>
            rw [hcut] at hcand
            cases hcand
            obtain ⟨htk_seg, hfp, hseg_end⟩ := segmentOfPens_spec hseg
            have hbrk_copy := hbrk
            unfold segmentBreak at hbrk_copy
            cases hlast : (stdFeatureSeq a.dir (featureSeq a.dir chunk)).getLast? with
            | none => rw [hlast] at hbrk_copy; simp at hbrk_copy
            | some l =>
              rw [hlast, hafter] at hbrk_copy
              cases hrest_a : rest_a with
              | nil => rw [hrest_a] at hbrk_copy; simp at hbrk_copy
              | cons s0 rest2 =>
                cases rest2 with
                | nil => rw [hrest_a] at hbrk_copy; simp at hbrk_copy
                | cons t0 rest3 =>
                  rw [hrest_a] at hbrk_copy
                  dsimp only at hbrk_copy
                  by_cases hg1 : (f.dir = a.dir || s0.dir ≠ a.dir || t0.dir = a.dir ||
                      !decide (overlapsList f.range [s0.range, t0.range])) = true
                  · rw [ite_eq_left hg1] at hbrk_copy; contradiction
                  rw [ite_eq_right hg1] at hbrk_copy
                  by_cases hg2 : (!advances a.dir (if a.dir = .up then l.range.hi else l.range.lo) f.start.pivot.extreme) = true
                  · rw [ite_eq_left hg2] at hbrk_copy; contradiction
                  have hf_dir : f.dir ≠ a.dir := by intro heq; apply hg1; simp [heq]
                  have hov : overlapsList f.range [s0.range, t0.range] := by
                    by_contra hno; apply hg1; simp only [decide_eq_false hno, Bool.not_false, Bool.or_true]
                  have hafter_len : after.length = t - n := by
                    have : after = pre.drop n := by rw [hpre_eq]
                    rw [this, List.length_drop, hpre_len]
                  have hnt_le : n + 3 ≤ t := by
                    have : after.length = rest3.length + 3 := by simp [hafter, hrest_a]
                    omega
                  have hk_eq : k = t - n - 1 := by
                    have : after.length = k + 1 := by simp [hafter, k]
                    omega
                  have ht_eq : t = n + k + 1 := by omega
                  have hchunk_eq : chunk = ps.take n := by
                    have : chunk = pre.take n := by rw [hpre_eq]
                    rw [this, List.take_take, Nat.min_eq_left (by omega)]
                  have hps_head : ps.head? = some a := by
                    have h0 : pre[0]? = some a := by rw [hpre_eq]; rfl
                    rw [List.getElem?_take_of_lt (by omega)] at h0
                    simpa [List.head?_eq_getElem?] using h0
                  have hsega : seg.a = a := by
                    cases hps : ps with
                    | nil => simp [hps] at hps_head
                    | cons p0 ps0 =>
                      rw [hps] at hps_head; cases hps_head
                      rw [hchunk_eq, hps] at htk_seg
                      have h1 : (a :: ps0).take n = a :: ps0.take (n - 1) := by
                        have : n = (n - 1) + 1 := by omega
                        conv_lhs => rw [this, List.take_succ_cons]
                      rw [h1] at htk_seg
                      exact (List.cons.inj htk_seg).1.symm
                  have hafter_pre : after = (ps.take t).drop n := by
                    change (a :: pre_tl).drop n = pre.drop n; rw [hpre_eq]
                  have hdrop_ps : ∃ rest', ps.drop n = f :: s0 :: t0 :: rest' := by
                    have hpre_sub : after <+: ps.drop n := hafter_pre ▸ (List.take_prefix t ps).drop n
                    rw [hafter, hrest_a] at hpre_sub
                    obtain ⟨z, hz⟩ := hpre_sub
                    exact ⟨rest3 ++ z, by simpa [List.cons_append] using hz.symm⟩
                  obtain ⟨rest', hdrop_ps'⟩ := hdrop_ps
                  have htail_eq : rest_a = (ps.take t).drop (n + 1) := by
                    have h2 := congrArg List.tail hafter_pre
                    simpa [hafter, List.tail_drop] using h2
                  have hk_ge2 : 2 ≤ k := by simp [k, hrest_a]
                  have ⟨hce_k, hce_len, hce_st, hce_dir⟩ :
                      c.extra ≤ k ∧ c.extra ≤ ps.length - n - 1 ∧ c.head.start = f.start ∧ c.head.dir = f.dir := by
                    by_cases hrng : r = .noGap
                    · rw [ite_eq_left hrng] at hcut
                      obtain ⟨h1, _, h3, h4⟩ := modelCutAt_bounds a.dir f rest_a k c hcut
                      exact ⟨h1, by omega, h3, h4⟩
                    · rw [ite_eq_right hrng] at hcut; cases hcut
                      exact ⟨Nat.zero_le _, Nat.zero_le _, rfl, rfl⟩
                  refine ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, hfp, by simp,
                    by rw [hseg_end, ← hchunk_eq]; exact hseg,
                    a, f, s0, t0, rest', r, k, t, ht_le, ht_eq, hat_orig, hmin, hps_head, hsega, hseg_end, rfl,
                    hdrop_ps', hf_dir, hov, by simpa [chunk, after, hchunk_eq, ← hpre_eq] using hbrk,
                    hk_ge2, by dsimp; omega, hce_k, hce_len, hce_st, hce_dir, by simpa [htail_eq] using hcut⟩

theorem modelWinner_extract (ps : List (Pen P)) (w : WorkWin P)
    (ch : ps.IsChain penLinks) (hg : ∀ d', penGeometry d' ps)
    (hw : modelWinner 0 0 ps = some w) :
    3 ≤ w.size ∧ w.size % 2 = 1 ∧ w.size + 3 ≤ ps.length ∧
    w.row.seg.firstPen = 0 ∧ w.row.endVertex = w.size ∧
    segmentOfPens 0 w.row.seg.endedBy (ps.take w.size) = some w.row.seg ∧
    ∃ (a f s0 t0 : Pen P) (rest : List (Pen P)) (r : SegTermKind) (k t : Nat),
      t ≤ ps.length ∧ t = w.size + k + 1 ∧
      modelAtTime 0 0 (ps.take t) = some w ∧
      (∀ t' < t, modelAtTime 0 0 (ps.take t') = none) ∧
      ps.head? = some a ∧
      w.row.seg.a = a ∧
      w.row.seg.endedBy = some r ∧
      w.row.confirmIdx = some k ∧
      ps.drop w.size = f :: s0 :: t0 :: rest ∧
      f.dir ≠ a.dir ∧
      overlapsList f.range [s0.range, t0.range] ∧
      segmentBreak .main a.dir (ps.take w.size) ((ps.take t).drop w.size) = some r ∧
      k ≤ ps.length - w.size - 1 ∧
      ((r = .noGap ∧ w.cut.extra ≤ k ∧
          modelCutAt a.dir f (ps.drop (w.size + 1)) k = some w.cut ∧
          landIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 (ps.drop (w.size + 1)) = some k ∧
          ∃ (mid' : List (Pen P)) (s' t' : Pen P) (tail' : List (Pen P)),
            w.cut.apply (ps.drop (w.size + 1)) = w.cut.head :: (mid' ++ s' :: t' :: tail') ∧
            k - w.cut.extra = mid'.length + 2 ∧
            mid'.length % 2 = 0 ∧
            skips a.dir f.start.pivot.extreme w.cut.head.stop.pivot.extreme mid' ∧
            advances a.dir f.start.pivot.extreme s'.stop.pivot.extreme = false ∧
            s'.dir = a.dir ∧ t'.dir ≠ a.dir ∧
            s'.stop.pivot = t'.start.pivot ∧
            (w.cut.apply (ps.drop (w.size + 1))).IsChain penLinks ∧
            (∀ d', penGeometry d' (w.cut.apply (ps.drop (w.size + 1))))) ∨
       (r ≠ .noGap ∧ w.cut = ⟨f, 0⟩)) := by
  obtain ⟨h3, hodd, hn3, hfp, hev, hseg, a, f, s0, t0, rest, r, k, t,
    ht_le, ht_eq, hat_orig, hmin, hps_hd, hsega, hend, hci, hdrop_ps, hf_dir, hov, hbrk_ps,
    hkge2, hkle, hcek, _, _, _, hcut_t⟩ := modelWinner_base_props ps w hw
  have hdrop_n : ps.drop w.size = f :: ps.drop (w.size + 1) := by
    have htl := congrArg List.tail hdrop_ps
    simp only [List.tail_drop, List.tail_cons] at htl
    rw [hdrop_ps, htl]
  have htail_take : (ps.take t).drop (w.size + 1) = (ps.drop (w.size + 1)).take k := by
    rw [List.drop_take]; congr 1; omega
  have hafter_eq : (ps.take t).drop w.size = f :: (ps.drop (w.size + 1)).take k := by
    rw [List.drop_take, show t - w.size = k + 1 by omega, hdrop_n, List.take_succ_cons]
  refine ⟨h3, hodd, hn3, hfp, hev, hseg, a, f, s0, t0, rest, r, k, t,
    ht_le, ht_eq, hat_orig, hmin, hps_hd, hsega, hend, hci, hdrop_ps, hf_dir, hov, hbrk_ps, hkle, ?_⟩
  by_cases hrng : r = .noGap
  · subst hrng
    left
    rw [ite_eq_left rfl, htail_take] at hcut_t
    have hcut_ps : modelCutAt a.dir f (ps.drop (w.size + 1)) k = some w.cut :=
      modelCutAt_take_eq a.dir f (ps.drop (w.size + 1)) k w.cut hcut_t
    have ch_full : (f :: ps.drop (w.size + 1)).IsChain penLinks := hdrop_n ▸ ch.drop w.size
    have hg_full : ∀ d', penGeometry d' (f :: ps.drop (w.size + 1)) := fun d' q hq =>
      hg d' q (List.mem_of_mem_drop (hdrop_n.symm ▸ hq))
    have hbrk_copy := hbrk_ps
    unfold segmentBreak at hbrk_copy
    cases hlast : (stdFeatureSeq a.dir (featureSeq a.dir (ps.take w.size))).getLast? with
    | none => rw [hlast] at hbrk_copy; simp at hbrk_copy
    | some l =>
      rw [hlast, hafter_eq] at hbrk_copy
      have htk_eq : (ps.drop (w.size + 1)).take k = s0 :: t0 :: (rest.take (k - 2)) := by
        have h1 : ps.drop (w.size + 1) = s0 :: t0 :: rest := by
          have := congrArg List.tail hdrop_ps
          simpa [List.tail_drop] using this
        rw [h1]
        conv_lhs => rw [show k = (k - 2) + 2 by omega]
        rw [List.take_succ_cons, List.take_succ_cons]
      rw [htk_eq] at hbrk_copy
      dsimp only at hbrk_copy
      by_cases hg1 : (f.dir = a.dir || s0.dir ≠ a.dir || t0.dir = a.dir ||
          !decide (overlapsList f.range [s0.range, t0.range])) = true
      · rw [ite_eq_left hg1] at hbrk_copy; contradiction
      rw [ite_eq_right hg1] at hbrk_copy
      by_cases hg2 : (!advances a.dir (if a.dir = .up then l.range.hi else l.range.lo) f.start.pivot.extreme) = true
      · rw [ite_eq_left hg2] at hbrk_copy; contradiction
      rw [ite_eq_right hg2] at hbrk_copy
      simp only [ite_true] at hbrk_copy
      have hkind_eq : SegTermKind.noGap = (if hasFeatureGap l ⟨f.range, ⟨(ps.take w.size).length, (ps.take w.size).length, Nat.le_refl _⟩⟩ then .secondFractal else .noGap) :=
        observeBreakMain_kind _ _ _ _ _ _ _ _ _ _ _ hbrk_copy
      rw [← hkind_eq] at hbrk_copy
      set afterTl := (ps.drop (w.size + 1)).take k
      have htail_ne : afterTl ≠ [] := by rw [htk_eq]; simp
      set ys' := afterTl.dropLast
      set pLast := afterTl.getLast htail_ne
      have hys_eq : afterTl = ys' ++ [pLast] := (List.dropLast_append_getLast htail_ne).symm
      have hlen_afterTl : afterTl.length = k := by
        simp only [afterTl, List.length_take, List.length_drop]; omega
      have hys_len : ys'.length + 1 = k := by
        have h1 := congrArg List.length hys_eq
        simp only [List.length_append, List.length_cons, List.length_nil] at h1
        omega
      have ch_after : (f :: (ys' ++ [pLast])).IsChain penLinks := by
        rw [← hys_eq]
        have : (f :: ps.drop (w.size + 1)).take (k + 1) = f :: afterTl := rfl
        exact this ▸ ch_full.take (k + 1)
      have hg_after : penGeometry a.dir (f :: (ys' ++ [pLast])) := by
        intro q hq rev
        rw [← hys_eq] at hq
        rcases List.mem_cons.mp hq with rfl | hmem
        · exact hg_full a.dir q (by simp) rev
        · exact hg_full a.dir q (List.mem_cons_of_mem _ (List.mem_of_mem_take hmem)) rev
      have hnewHit : observeBreakMain a.dir .noGap f.start.pivot.extreme f.stop.pivot.extreme
          ((ps.take w.size).length + 1) [modelElem f (ps.take w.size).length] [] false false (ys' ++ [pLast]) = some .noGap := by
        rw [← hys_eq, show afterTl = s0 :: t0 :: rest.take (k - 2) from htk_eq]
        exact hbrk_copy
      have hold : observeBreakMain a.dir .noGap f.start.pivot.extreme f.stop.pivot.extreme
          ((ps.take w.size).length + 1) [modelElem f (ps.take w.size).length] [] false false ys' = none := by
        by_cases hshort : ys'.length ≤ 1
        · exact short_obsLand_none a.dir f ys' ((ps.take w.size).length + 1) (ps.take w.size).length
            ((List.isChain_append.mp (show ((f :: ys') ++ [pLast]).IsChain penLinks from ch_after)).1)
            hf_dir hshort
        · cases hobs : observeBreakMain a.dir .noGap f.start.pivot.extreme f.stop.pivot.extreme
              ((ps.take w.size).length + 1) [modelElem f (ps.take w.size).length] [] false false ys' with
          | none => rfl
          | some r' =>
            exfalso
            have hr' : r' = .noGap := observeBreakMain_kind _ _ _ _ _ _ _ _ _ _ _ hobs
            subst hr'
            cases hys' : ys' with
            | nil => simp [hys'] at hshort
            | cons s' ys1 =>
              cases ys1 with
              | nil => simp [hys'] at hshort
              | cons u' rest1' =>
                have hsu : s' = s0 ∧ u' = t0 := by
                  have h1 : (s' :: u' :: rest1') ++ [pLast] = s0 :: t0 :: rest.take (k - 2) := by
                    rw [← hys', ← hys_eq, htk_eq]
                  simp at h1; exact ⟨h1.1, h1.2.1⟩
                obtain ⟨rfl, rfl⟩ := hsu
                set pre' := ps.take (t - 1)
                have hprev_none : modelAtTime 0 0 pre' = none := hmin (t - 1) (by omega)
                have hpre'_len : pre'.length = t - 1 := List.length_take_of_le (by omega)
                have hpre'_head : pre'.head? = some a := by
                  have h0 : pre'[0]? = some a := by
                    rw [List.getElem?_take_of_lt (by omega)]
                    simpa [List.head?_eq_getElem?] using hps_hd
                  simpa [List.head?_eq_getElem?] using h0
                have hpre'_chunk : pre'.take w.size = ps.take w.size := by
                  simp [pre', List.take_take, show min w.size (t - 1) = w.size by omega]
                have hpre'_drop : pre'.drop w.size = f :: ys' := by
                  rw [List.drop_take, show t - 1 - w.size = ys'.length + 1 by omega, hdrop_n, List.take_succ_cons]
                  congr 1
                  have h1 : afterTl.take ys'.length = ys' := by
                    rw [hys_eq, List.take_left]
                  simpa [afterTl, List.take_take, show min ys'.length k = ys'.length by omega] using h1
                have hbrk' : segmentBreak .main a.dir (ps.take w.size) (f :: ys') = some .noGap := by
                  unfold segmentBreak
                  rw [hlast, hys']
                  dsimp only
                  rw [ite_eq_right hg1, ite_eq_right hg2]
                  simp only [ite_true]
                  rw [← hkind_eq]
                  simpa [hys', modelElem] using hobs
                have hn_in' : w.size ∈ sizes pre'.length := by
                  simp only [sizes, List.mem_map, List.mem_range]
                  exact ⟨(w.size - 3) / 2, by rw [hpre'_len]; omega, by omega⟩
                have ch_ys' : (f :: ys').IsChain penLinks :=
                  (List.isChain_append.mp (show ((f :: ys') ++ [pLast]).IsChain penLinks from ch_after)).1
                obtain ⟨c0, hc0⟩ := modelCutAt_exists a.dir f ys' ys'.length ch_ys' hf_dir
                unfold modelAtTime at hprev_none
                cases hpre'_c : pre' with
                | nil => rw [hpre'_c] at hpre'_head; simp at hpre'_head
                | cons a' tl' =>
                  rw [hpre'_c] at hprev_none hpre'_head hpre'_chunk hpre'_drop hpre'_len
                  simp at hpre'_head; subst a'
                  have hfn := List.findSome?_eq_none_iff.mp hprev_none w.size (by simpa [hpre'_c] using hn_in')
                  simp only [hpre'_chunk, hpre'_drop, hbrk', hend ▸ hseg, ite_true, hc0] at hfn
                  contradiction
      have hland_after : landIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 afterTl = some k := by
        rw [hys_eq, ← hys_len]
        have sub : f :: ys' <+: f :: (ys' ++ [pLast]) := ⟨[pLast], rfl⟩
        have hold' := hold
        have hnew' := hnewHit
        rw [observeBreakMain_noGap_eq_scanLand a.dir f ys' _ _
            ((List.isChain_append.mp (show ((f :: ys') ++ [pLast]).IsChain penLinks from ch_after)).1)
            (fun q h => hg_after q (sub.mem h)) hf_dir, ← landIdx_spec a.dir _ _ _ 1] at hold'
        rw [observeBreakMain_noGap_eq_scanLand a.dir f _ _ _ ch_after hg_after hf_dir,
            ← landIdx_spec a.dir _ _ _ 1] at hnew'
        obtain ⟨k0, hk0, _⟩ := Option.map_eq_some_iff.mp hnew'
        have hlast_k := landIdx_last a.dir _ _ _ 1 ys' pLast k0 (Option.map_eq_none_iff.mp hold') hk0
        simpa [show k0 = ys'.length + 1 by omega] using hk0
      have hland_ps : landIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 (ps.drop (w.size + 1)) = some k := by
        have hsp : afterTl ++ (ps.drop (w.size + 1)).drop k = ps.drop (w.size + 1) := List.take_append_drop k _
        rw [← hsp]; exact landIdx_append a.dir _ _ _ 1 k _ _ hland_after
      obtain ⟨preL, b', mid', s', t', tail', heq_loc, hk_loc, hm_loc, hle_loc, hdir_loc, _, hsk_loc,
        hs'_not, _, hs'_dir, ht'_dir, _⟩ := locate_land_all a.dir f (ps.drop (w.size + 1)) k ch_full hf_dir hland_ps
      obtain ⟨c', hc', hex_loc, _, hstop_loc⟩ := modelCutAt_located a.dir f b' (ps.drop (w.size + 1)) preL
        (mid' ++ s' :: t' :: tail') k heq_loc hm_loc hle_loc hdir_loc
      rw [hcut_ps] at hc'; cases hc'
      obtain ⟨hch_app, hhg_app⟩ := modelCutAt_apply_good a.dir f (ps.drop (w.size + 1)) k w.cut ch_full hg_full hf_dir hland_ps hcut_ps
      have happly_loc : w.cut.apply (ps.drop (w.size + 1)) = w.cut.head :: (mid' ++ s' :: t' :: tail') := by
        dsimp only [WorkCut.apply]
        congr 1
        have h1 := congrArg (List.drop (preL.length + 1)) heq_loc
        simpa [hex_loc, List.drop_append, List.drop_eq_nil_of_le (show preL.length ≤ preL.length + 1 by omega)] using h1
      have hst'_link : s'.stop.pivot = t'.start.pivot := by
        have h1 : (b' :: (mid' ++ s' :: t' :: tail')).IsChain penLinks :=
          (List.isChain_append.mp (heq_loc ▸ ch_full)).2.1
        have h2 : (s' :: t' :: tail').IsChain penLinks :=
          (List.isChain_append.mp (show ((b' :: mid') ++ (s' :: t' :: tail')).IsChain penLinks from h1)).2.1
        exact (List.isChain_cons_cons.mp h2).1
      have hmid'_even : mid'.length % 2 = 0 := by
        have h1 : (b' :: (mid' ++ s' :: t' :: tail')).IsChain penLinks :=
          (List.isChain_append.mp (heq_loc ▸ ch_full)).2.1
        have hb'_opp : b'.dir ≠ a.dir := hdir_loc ▸ hf_dir
        clear * - h1 hb'_opp hs'_dir
        induction mid' using List.twoStepInduction generalizing b' with
        | nil => rfl
        | singleton v =>
          obtain ⟨bv, hvs⟩ := List.isChain_cons_cons.mp h1
          obtain ⟨vs, _⟩ := List.isChain_cons_cons.mp hvs
          have vd := other_dir (dir_next bv) hb'_opp
          have sd : s'.dir ≠ a.dir := by simpa [vd, ne_comm] using dir_next vs
          exact absurd hs'_dir sd
        | cons_cons v u ms ih _ =>
          obtain ⟨bv, hvu⟩ := List.isChain_cons_cons.mp h1
          obtain ⟨vu, hms⟩ := List.isChain_cons_cons.mp hvu
          have vd := other_dir (dir_next bv) hb'_opp
          have ud : u.dir ≠ a.dir := by simpa [vd, ne_comm] using dir_next vu
          have h2 := ih u hms ud
          simp; omega
      exact ⟨rfl, hcek, hcut_ps, hland_ps, mid', s', t', tail', happly_loc, by omega, hmid'_even,
        hstop_loc ▸ hsk_loc, hs'_not, hs'_dir, ht'_dir, hst'_link, hch_app, hhg_app⟩
  · right
    rw [ite_eq_right hrng] at hcut_t
    exact ⟨hrng, (Option.some.inj hcut_t).symm⟩

/-! ## 四、工作行证明模型的燃料无关确定性与完整良构定理 -/

private theorem modelReduceB1_len_step (ps : List (Pen P)) (w : WorkWin P)
    (hw : modelWinner 0 0 ps = some w) :
    let k := w.row.confirmIdx.getD 0
    let (qs, h) := modelReduceB1 w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))
    qs.length + w.size + w.cut.extra + h = ps.length := by
  obtain ⟨h3, _, hle, _, _, _, _, _, _, _, _, r, k, _, _, _, _, _, _, _, hend, hci, _, _, _, _, _, _, _, hce2, _⟩ :=
    modelWinner_base_props ps w hw
  dsimp only
  rw [hci, Option.getD_some, hend]
  by_cases hr : r = .noGap
  · subst hr
    simp only [modelReduceB1, ite_true]
    have hlen := editConfirmOnce_len (k - w.cut.extra) (w.cut.apply (ps.drop (w.size + 1)))
    have hca : (w.cut.apply (ps.drop (w.size + 1))).length = ps.length - w.size - w.cut.extra := by
      simp only [WorkCut.apply, List.length_cons, List.length_drop]; omega
    omega
  · have hne : some r ≠ some .noGap := fun h => hr (Option.some.inj h)
    simp only [modelReduceB1, ite_eq_right hne, WorkCut.apply, List.length_cons, List.length_drop]
    omega

/-- 证明模型工作循环的燃料无关性：当两燃料均不小于当前余列长度时，工作循环输出相等。 -/
theorem modelWalk_fuel_indep (pos : Nat → Nat) (ps : List (Pen P)) (f1 f2 : Nat)
    (h1 : ps.length ≤ f1) (h2 : ps.length ≤ f2) :
    modelWalk pos ps f1 = modelWalk pos ps f2 := by
  induction f1 generalizing pos ps f2 with
  | zero =>
    have hnil : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    cases f2 with
    | zero => rfl
    | succ f2' => simp [modelWalk, modelWinner_none_of_short, openRow, sizes]
  | succ f1 ih =>
    cases f2 with
    | zero =>
      have hnil : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      simp [modelWalk, modelWinner_none_of_short, openRow, sizes]
    | succ f2 =>
      simp only [modelWalk]
      cases hw : modelWinner 0 0 ps with
      | none => rfl
      | some w =>
        have hlen := modelReduceB1_len_step ps w hw
        obtain ⟨h3, _⟩ := modelWinner_base_props ps w hw
        dsimp only at hlen ⊢
        cases hred : modelReduceB1 w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (ps.drop (w.size + 1)) with
        | mk qs h =>
          rw [hred] at hlen
          dsimp only at hlen ⊢
          congr 1
          exact ih _ _ f2 (by omega) (by omega)

/-- 证明模型工作行轨迹的燃料无关确定性（无需笔表共端或几何前提，任意起点）。 -/
theorem modelRowTrace_deterministic (pens : List (Pen P)) (start fuel : Nat)
    (hf : (pens.drop start).length ≤ fuel) :
    modelWalk (start + ·) (pens.drop start) fuel = modelRowTrace pens start :=
  modelWalk_fuel_indep (start + ·) (pens.drop start) fuel (pens.drop start).length hf (le_refl _)

theorem openRow_spec (ps : List (Pen P)) (r : WorkRow P) (h : openRow 0 0 ps = some r) :
    3 ≤ r.endVertex ∧ r.endVertex % 2 = 1 ∧ r.endVertex ≤ ps.length ∧
    r.seg.firstPen = 0 ∧ r.seg.endedBy = none ∧
    3 + r.seg.more.length = r.endVertex ∧
    segmentOfPens 0 none (ps.take r.endVertex) = some r.seg ∧
    (∀ a, ps.head? = some a → r.seg.a.dir = a.dir) := by
  unfold openRow at h
  obtain ⟨n, hn_mem, hn_some⟩ := List.exists_of_findSome?_eq_some h
  rw [List.mem_reverse] at hn_mem
  simp only [sizes, List.mem_map, List.mem_range] at hn_mem
  obtain ⟨m, hm, rfl⟩ := hn_mem
  cases hseg : segmentOfPens 0 none (ps.take (3 + 2 * m)) with
  | none => simp [hseg] at hn_some
  | some s =>
    rw [hseg] at hn_some; simp only [Option.map_some, Option.some.injEq] at hn_some
    subst hn_some
    obtain ⟨htk, hfp, hend⟩ := segmentOfPens_spec hseg
    have hlen : 3 + s.more.length = 3 + 2 * m := by
      have := congrArg List.length htk
      simp [List.length_take] at this; omega
    have hm_le : 3 + 2 * m ≤ ps.length := by omega
    refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, hfp, hend,
      by dsimp only; omega, by simpa using hseg, ?_⟩
    intro a ha
    cases ps with
    | nil => simp at ha
    | cons x xs =>
      simp at ha; subst x
      have h0 : (a :: xs).take (3 + 2 * m) = a :: xs.take (2 + 2 * m) := by
        rw [show 3 + 2 * m = (2 + 2 * m) + 1 by omega, List.take_succ_cons]
      rw [h0] at htk
      rw [(List.cons.inj htk).1]

private theorem modelWalk_wellformed_chain (pensLen : Nat) (pos : Nat → Nat)
    (ps : List (Pen P)) (fuel : Nat)
    (ch : ps.IsChain penLinks) (hg : ∀ d', penGeometry d' ps) (hp : PosInv pensLen pos ps.length) :
    let rs := modelWalk pos ps fuel
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      pos 0 ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧
      (r.endVertex - r.seg.firstPen) % 2 = 1 ∧ r.endVertex ≤ pensLen) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen ∧ r₁.seg.a.dir ≠ r₂.seg.a.dir) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = pos 0 ∧ some r.seg.a.dir = ps.head?.map Pen.dir) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome) := by
  induction fuel generalizing pos ps with
  | zero => simp [modelWalk]
  | succ f ih =>
    simp only [modelWalk]
    cases hw : modelWinner 0 0 ps with
    | none =>
      cases ho : openRow 0 0 ps with
      | none => simp
      | some r =>
        obtain ⟨h3, hodd, hle, _, _, hlen, _, hdir⟩ := openRow_spec ps r ho
        have hstep := hp.step 0 r.endVertex (Nat.zero_le _) hle
        have hbd := hp.bound r.endVertex hle
        have hpar := hp.parity r.endVertex hle
        refine ⟨?_, List.isChain_singleton _, ?_, by simp⟩
        · intro x hx; simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at hx
          subst hx
          refine ⟨by simp [rowAt], by simp [rowAt]; omega, by simp [rowAt],
            by simp [rowAt]; omega, by simp [rowAt]; omega, by simp [rowAt]; exact hbd⟩
        · intro x hx; simp only [Option.toList_some, List.map_cons, List.map_nil, List.head?_cons,
            Option.mem_def, Option.some.injEq] at hx
          subst hx
          refine ⟨by simp [rowAt], ?_⟩
          cases hhd : ps.head? with
          | none =>
            have hnil : ps = [] := List.head?_eq_none_iff.mp hhd
            subst hnil; simp at hle; omega
          | some a => simp [rowAt, hdir a hhd]
    | some w =>
      obtain ⟨h3, hodd, hn3, _, hev, _, a, f0, s0, t0, rest, r, k, t,
        _, _, _, _, hhead, hsega, hend, hci, hdrop, hfdir, _, _, hkle, hcase⟩ :=
        modelWinner_extract ps w ch hg hw
      have hlen_step := modelReduceB1_len_step ps w hw
      dsimp only at hlen_step
      have hdrop_n : ps.drop w.size = f0 :: ps.drop (w.size + 1) := by
        have htl := congrArg List.tail hdrop
        simp only [List.tail_drop, List.tail_cons] at htl
        rw [hdrop, htl]
      have hch_f : (f0 :: ps.drop (w.size + 1)).IsChain penLinks := hdrop_n ▸ ch.drop w.size
      set res := modelReduceB1 w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))
      set pos' := shift pos w.size w.cut.extra (k - w.cut.extra) res.2
      have ⟨hqs_ch, hqs_hg, hqs_head, he_even, hh_even, hqs_len, hce_le⟩ :
          res.1.IsChain penLinks ∧ (∀ d', penGeometry d' res.1) ∧
          res.1.head?.map Pen.dir = some f0.dir ∧
          w.cut.extra % 2 = 0 ∧ res.2 % 2 = 0 ∧
          res.1.length + w.size + w.cut.extra + res.2 = ps.length ∧
          w.cut.extra ≤ k := by
        rcases hcase with ⟨rfl, hcek, hcut_ps, _, mid', s', t', tail', happly, hk_eq, _, _, _, _, _, _, hch_app, hhg_app⟩ | ⟨hne, hceq⟩
        · have he_ev := (modelCutAt_even_chain a.dir f0 (ps.drop (w.size + 1)) k w.cut hch_f hfdir hcut_ps).1
          have hst := (modelCutAt_bounds a.dir f0 (ps.drop (w.size + 1)) k w.cut hcut_ps).2.2.1
          have hres_eq : res = editConfirmOnce (k - w.cut.extra) (w.cut.apply (ps.drop (w.size + 1))) := by
            simp [res, hend, modelReduceB1]
          have hch' : res.1.IsChain penLinks := by
            rw [hres_eq]; exact (editConfirmOnce_good .up _ _ hch_app (hhg_app .up)).1
          have hhg' : ∀ d', penGeometry d' res.1 := fun d' => by
            rw [hres_eq]; exact (editConfirmOnce_good d' _ _ hch_app (hhg_app d')).2.1
          have hhd' : res.1.head?.map Pen.dir = some f0.dir := by
            rw [hres_eq]
            have hst_ed := (editConfirmOnce_good .up (k - w.cut.extra) (w.cut.apply (ps.drop (w.size + 1))) hch_app (hhg_app .up)).2.2
            have hhd_app : (w.cut.apply (ps.drop (w.size + 1))).head?.map Pen.start = some f0.start := by
              simp [WorkCut.apply, hst]
            rw [hhd_app] at hst_ed
            cases h1 : (editConfirmOnce (k - w.cut.extra) (w.cut.apply (ps.drop (w.size + 1)))).1 with
            | nil => simp [h1] at hst_ed
            | cons q _ =>
              simp only [h1, List.head?_cons, Option.map_some, Option.some.injEq] at hst_ed ⊢
              simp only [Pen.dir, hst_ed]
          have hh_ev : res.2 % 2 = 0 := by rw [hres_eq]; exact editConfirmOnce_even _ _
          exact ⟨hch', hhg', hhd', he_ev, hh_ev, by simpa [res, hci] using hlen_step, hcek⟩
        · have hres1 : res.1 = f0 :: ps.drop (w.size + 1) := by
            simp [res, hend, modelReduceB1, hne, hceq, WorkCut.apply]
          have hres2 : res.2 = 0 := by simp [res, hend, modelReduceB1, hne]
          rw [← hdrop_n] at hres1
          exact ⟨hres1 ▸ ch.drop w.size, fun d' q hq => hg d' q (List.mem_of_mem_drop (hres1 ▸ hq)),
            by rw [hres1, hdrop]; rfl, by simp [hceq], by simp [hres2],
            by simpa [res, hci] using hlen_step, by simp [hceq]⟩
      have hp' : PosInv pensLen pos' res.1.length :=
        { step := fun u v huv hv => by
            dsimp only [pos', shift]
            have hle_ps : w.size + v + (if 0 < v then w.cut.extra else 0) + (if k - w.cut.extra < v then res.2 else 0) ≤ ps.length := by
              split_ifs <;> omega
            have hstep' := hp.step
              (w.size + u + (if 0 < u then w.cut.extra else 0) + (if k - w.cut.extra < u then res.2 else 0))
              (w.size + v + (if 0 < v then w.cut.extra else 0) + (if k - w.cut.extra < v then res.2 else 0))
              (by split_ifs <;> omega) hle_ps
            split_ifs at hstep' ⊢ <;> omega
          bound := fun v hv => by
            dsimp only [pos', shift]
            exact hp.bound _ (by split_ifs <;> omega)
          parity := fun v hv => by
            have h0_eq : pos' 0 = pos w.size := by simp [pos', shift]
            rw [h0_eq]
            dsimp only [pos', shift]
            have h1 := hp.parity (w.size + v + (if 0 < v then w.cut.extra else 0) + (if k - w.cut.extra < v then res.2 else 0)) (by split_ifs <;> omega)
            have h0 := hp.parity w.size (by omega)
            have hstep_w := hp.step 0 w.size (Nat.zero_le _) (by omega)
            have hstep_v := hp.step w.size (w.size + v + (if 0 < v then w.cut.extra else 0) + (if k - w.cut.extra < v then res.2 else 0)) (by split_ifs <;> omega) (by split_ifs <;> omega)
            split_ifs at h1 hstep_v ⊢ <;> omega }
      have hrec := ih pos' res.1 hqs_ch hqs_hg hp'
      dsimp only at hrec
      obtain ⟨hall_tl, hch_tl, hhd_tl, hdl_tl⟩ := hrec
      have hstep0 := hp.step 0 w.size (Nat.zero_le _) (by omega)
      have hbd0 := hp.bound w.size (by omega)
      have hpar0 := hp.parity w.size (by omega)
      have hshift0 : pos' 0 = pos w.size := by simp [pos', shift]
      have hhd_eq : (rowAt pos w.row).seg.firstPen = pos 0 ∧ (rowAt pos w.row).endVertex = pos w.size := by
        simp [rowAt, hev]
      have hwalk_eq : modelWalk (shift pos w.size w.cut.extra (w.row.confirmIdx.getD 0 - w.cut.extra)
          (modelReduceB1 w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (ps.drop (w.size + 1))).2)
          (modelReduceB1 w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (ps.drop (w.size + 1))).1 f =
          modelWalk pos' res.1 f := by
        simp only [pos', res, hci, Option.getD_some]
      dsimp only
      rw [hwalk_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · have heven := w.row.seg.evenTail
          refine ⟨by dsimp [rowAt]; omega, by dsimp [rowAt]; omega, by simp [rowAt],
            by rw [hhd_eq.1, hhd_eq.2]; omega, by rw [hhd_eq.1, hhd_eq.2]; omega,
            by rw [hhd_eq.2]; exact hbd0⟩
        · obtain ⟨ha, hb, hc, hd, he, hf'⟩ := hall_tl x hmem
          rw [hshift0] at hc
          exact ⟨ha, hb, by omega, hd, he, hf'⟩
      · cases htl : modelWalk pos' res.1 f with
        | nil => exact List.isChain_singleton _
        | cons r2 rs2 =>
          rw [htl] at hch_tl hhd_tl
          obtain ⟨hr2_fp, hr2_dir⟩ := hhd_tl r2 (by simp)
          rw [hshift0] at hr2_fp
          rw [hqs_head] at hr2_dir
          have hr2_dir_eq : r2.seg.a.dir = f0.dir := Option.some.inj hr2_dir
          exact List.isChain_cons_cons.mpr ⟨⟨by rw [hhd_eq.2, hr2_fp],
            by simp only [rowAt, hsega, hr2_dir_eq]; exact hfdir.symm⟩, hch_tl⟩
      · intro x hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        subst hx
        exact ⟨hhd_eq.1, by simp [rowAt, hhead, hsega]⟩
      · intro x hx
        cases htl : modelWalk pos' res.1 f with
        | nil => rw [htl] at hx; simp at hx
        | cons r2 rs2 =>
          rw [htl] at hx hdl_tl
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil r2 rs2), List.mem_cons] at hx
          rcases hx with rfl | hmem
          · simp [rowAt, hend]
          · exact hdl_tl x hmem

/-- 证明模型工作行轨迹的完整良构定理（前提：共端链 `penLinks`、双向几何 `penGeometry` 与 `start ≤ pens.length`）。
任意起点版本见 `Chan.Proofs.SegLand.modelRowTrace_wellformed_any_start`。 -/
theorem modelRowTrace_wellformed (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain penLinks) (hg : ∀ d', penGeometry d' pens) (hstart : start ≤ pens.length) :
    let rs := modelRowTrace pens start
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      start ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧
      (r.endVertex - r.seg.firstPen) % 2 = 1 ∧ r.endVertex ≤ pens.length) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen ∧ r₁.seg.a.dir ≠ r₂.seg.a.dir) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = start) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome) := by
  have hp : PosInv pens.length (start + ·) (pens.drop start).length :=
    ⟨⟨fun u v huv _ => by omega, fun v hv => by simp [List.length_drop] at hv; omega⟩,
     fun v _ => by simp⟩
  have h := modelWalk_wellformed_chain pens.length (start + ·) (pens.drop start) (pens.drop start).length
    (ch.drop start) (fun d' q hq => hg d' q (List.mem_of_mem_drop hq)) hp
  exact ⟨h.1, h.2.1, fun r hr => (h.2.2.1 r hr).1, h.2.2.2⟩

end Chan.Proofs.SegLand
