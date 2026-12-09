module

public import Chan.Defs.Dynamics.Divergence
public import Chan.Defs.Path.History
public import Chan.Defs.Limits.Liveness
import Chan.Proofs.DivergenceLimitsExtremeRef
import Chan.Proofs.DivergenceLimitsNestedRightEnd
import Chan.Proofs.SignalBasics

/-! # 背驰与区间套基础性质

本文件收录 `Chan/Defs/Dynamics/Divergence.lean` 背驰谓词族及其上游力度读数（`Chan/Defs/Dynamics/ForceSpec.lean` 的 `evalForce`、`forceWeaker`）的定理，主题包括力度读数与在线背驰的前缀性、趋势背驰与盘整背驰的作用域互斥、终结三标签的互斥与位置门、`trendSide` 与 `classifyTrend` 的对齐、一类点与离开段、区间套链与价格层两可延拓，以及事后确认的投影。
各条的前提以签名为准。 -/

namespace Chan.Proofs.DivergenceBasics

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry Chan.Defs.Limits

@[expose] public section

/-! ### 一、力度读数与 `DivOnline` 的前缀因果及 `divJudge` 合窗与镜像规格 -/

private theorem take_eq_of_le {α : Type _} {h₁ h₂ : List α} {m n : Nat}
    (hmn : m ≤ n) (hpre : h₁.take n = h₂.take n) :
    h₁.take m = h₂.take m := by
  have h := congrArg (List.take m) hpre
  simpa [List.take_take, Nat.min_eq_left hmn] using h

private theorem extract_take_eq {α : Type _} (h : List α) (w : Span) (n : Nat)
    (hwn : w.last + 1 ≤ n) :
    (h.take n).extract w.first (w.last + 1) = h.extract w.first (w.last + 1) := by
  simp only [List.extract_eq_take_drop]
  rw [List.drop_take, List.take_take]
  have hmin : min (w.last + 1 - w.first) (n - w.first) = w.last + 1 - w.first := by omega
  rw [hmin]

private def evalSpan (pot : CausalPotential) (k : ReadingKind) (e : EndpointConv)
    (w : Span) (h : List ℚ) (side : Dir) : Option ℚ :=
  if w.last ≥ h.length then none else
    let value := fun t x => orientValue side (pot.sample (h.take t) x)
    let points := (h.extract w.first (w.last + 1)).mapIdx (fun i x => value (w.first + i) x)
    match points with
    | [] => none
    | first :: rest =>
      match e with
      | .interiorOnly => some (readSamples k first rest)
      | .fromRest => some (readSamples k 0 points)
      | .withPredecessor =>
        if w.first = 0 then none else
          let prev := w.first - 1
          do
            let x ← h[prev]?
            some (readSamples k (value prev x) points)

private theorem evalForce_eq_evalSpan (spec : ForceSpec) (h : List ℚ) (side : Dir)
    (leg : ForceLeg) :
    evalForce spec h side leg =
      evalSpan spec.potential spec.reading spec.endpoint
        (match leg with | .earlier => spec.window.earlier | .later => spec.window.later) h side := by
  cases leg <;> rfl

private theorem evalSpan_causal (pot : CausalPotential) (k : ReadingKind) (e : EndpointConv)
    (w : Span) (h₁ h₂ : List ℚ) (side : Dir) (n : Nat)
    (hwn : w.last + 1 ≤ n) (hpre : h₁.take n = h₂.take n) :
    evalSpan pot k e w h₁ side = evalSpan pot k e w h₂ side := by
  unfold evalSpan
  have hlen_eq : min n h₁.length = min n h₂.length := by
    have := congrArg List.length hpre
    simpa [List.length_take] using this
  by_cases h1 : w.last ≥ h₁.length
  · have h2 : w.last ≥ h₂.length := by omega
    simp [h1, h2]
  · have h2 : ¬ w.last ≥ h₂.length := by omega
    simp only [h1, h2, ↓reduceIte]
    have hex : h₁.extract w.first (w.last + 1) = h₂.extract w.first (w.last + 1) := by
      rw [← extract_take_eq h₁ w n hwn, ← extract_take_eq h₂ w n hwn, hpre]
    have hpts :
        (h₁.extract w.first (w.last + 1)).mapIdx
            (fun i x => orientValue side (pot.sample (h₁.take (w.first + i)) x)) =
          (h₂.extract w.first (w.last + 1)).mapIdx
            (fun i x => orientValue side (pot.sample (h₂.take (w.first + i)) x)) := by
      apply List.ext_getElem
      · simp [hex]
      · intro i hi₁ _
        simp only [List.length_mapIdx] at hi₁
        have hilen : i < w.last + 1 - w.first := by
          rw [List.extract_eq_take_drop, List.length_take, List.length_drop] at hi₁
          omega
        have htk : h₁.take (w.first + i) = h₂.take (w.first + i) :=
          take_eq_of_le (by omega) hpre
        have hget : (h₁.extract w.first (w.last + 1))[i]'hi₁ =
            (h₂.extract w.first (w.last + 1))[i]'(by simpa [hex] using hi₁) := by
          simp [hex]
        simp only [List.getElem_mapIdx, htk, hget]
    rw [hpts]
    generalize (h₂.extract w.first (w.last + 1)).mapIdx
        (fun i x => orientValue side (pot.sample (h₂.take (w.first + i)) x)) = pts
    cases pts with
    | nil => rfl
    | cons first rest =>
      cases e with
      | interiorOnly => rfl
      | fromRest => rfl
      | withPredecessor =>
        by_cases hf0 : w.first = 0
        · simp [hf0]
        · simp only [hf0, ↓reduceIte]
          have hord := w.ordered
          have hprev_lt : w.first - 1 < n := by omega
          have hgetp : h₁[w.first - 1]? = h₂[w.first - 1]? := by
            have := congrArg (fun l => l[w.first - 1]?) hpre
            simpa [List.getElem?_take_of_lt hprev_lt] using this
          have htkp : h₁.take (w.first - 1) = h₂.take (w.first - 1) :=
            take_eq_of_le (by omega) hpre
          rw [hgetp, htkp]

/-- 若两条价格历史在后比较窗终点及之前逐项相同，则同一力度配置在同一方向和同一比较段上的 `evalForce` 读数相同。 -/
theorem evalForce_causal (spec : ForceSpec) (h₁ h₂ : List ℚ) (side : Dir) (leg : ForceLeg)
    (hpre : h₁.take (spec.window.later.last + 1) = h₂.take (spec.window.later.last + 1)) :
    evalForce spec h₁ side leg = evalForce spec h₂ side leg := by
  rw [evalForce_eq_evalSpan, evalForce_eq_evalSpan]
  apply evalSpan_causal spec.potential spec.reading spec.endpoint _ h₁ h₂ side
    (spec.window.later.last + 1) _ hpre
  cases leg with
  | earlier => exact Nat.succ_le_succ (le_trans spec.window.ordered spec.window.later.ordered)
  | later => exact le_refl _

/-- 若两条价格历史在后比较窗终点及之前逐项相同，则同一比较档、力度配置和方向上的 `forceWeaker` 结果相同。 -/
theorem forceWeaker_causal (mode : ForceCompareMode) (spec : ForceSpec)
    (h₁ h₂ : List ℚ) (side : Dir)
    (hpre : h₁.take (spec.window.later.last + 1) = h₂.take (spec.window.later.last + 1)) :
    forceWeaker mode spec h₁ side = forceWeaker mode spec h₂ side := by
  unfold forceWeaker
  rw [evalForce_causal spec h₁ h₂ side .earlier hpre, evalForce_causal spec h₁ h₂ side .later hpre]

/-- 若两条价格历史在 `spec.window.later.last` 及之前逐项相同，则对任意候选窗口 `w`，`DivGeometry.passes` 的结果相同。 -/
theorem passes_causal (mode : ForceCompareMode) (spec : ForceSpec)
    (h₁ h₂ : List ℚ) (side : Dir) (w : ForceWindow)
    (hpre : h₁.take (spec.window.later.last + 1) = h₂.take (spec.window.later.last + 1)) :
    passes mode spec h₁ side w = passes mode spec h₂ side w := by
  unfold passes
  cases hm : matchesWindow spec.window w with
  | false => simp
  | true =>
    unfold matchesWindow at hm
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    have hlat : spec.window.later = w.later := hm.1.2
    have hme : MakesNewExtreme h₁ side w.earlier w.later = MakesNewExtreme h₂ side w.earlier w.later := by
      simpa [Chan.Proofs.DivergenceLimitsExtremeRef.makesNewExtremeWith] using
        Chan.Proofs.DivergenceLimitsExtremeRef.makesNewExtremeWith_causal .earlierOnly 0 h₁ h₂ side w
          (by intro h; cases h) (hlat ▸ hpre)
    simp only [Bool.true_and, hme, forceWeaker_causal mode spec h₁ h₂ side hpre]

/-- 对任意力度配方与比较档，`divJudge` 按定义满足 `DivJudgeIndepOfIndex`：`divJudge` 定义体忽略连接段下标参数，改变该参数不改变返回值。 -/
theorem divJudge_indepOfIndex (recipe : ForceRecipe) (mode : ForceCompareMode) :
    DivJudgeIndepOfIndex recipe mode :=
  fun _ _ _ _ _ _ => rfl

private theorem orientValue_flip_neg (side : Dir) (x : ℚ) :
    orientValue side.flip (-x) = orientValue side x := by
  cases side <;> simp [Dir.flip, orientValue]

private theorem evalSpan_mirror (pot : CausalPotential) (hanti : MirrorAntiSym pot)
    (k : ReadingKind) (e : EndpointConv) (w : Span) (h : List ℚ) (side : Dir) :
    evalSpan pot k e w (h.map Neg.neg) side.flip = evalSpan pot k e w h side := by
  unfold evalSpan
  rw [List.length_map]
  by_cases hlen : w.last ≥ h.length
  · simp [hlen]
  · simp only [hlen, ↓reduceIte]
    have hex : (h.map Neg.neg).extract w.first (w.last + 1) =
        (h.extract w.first (w.last + 1)).map Neg.neg := by
      simp [List.extract_eq_take_drop, List.map_drop, List.map_take]
    have hpts :
        ((h.map Neg.neg).extract w.first (w.last + 1)).mapIdx
            (fun i x => orientValue side.flip (pot.sample ((h.map Neg.neg).take (w.first + i)) x)) =
          (h.extract w.first (w.last + 1)).mapIdx
            (fun i x => orientValue side (pot.sample (h.take (w.first + i)) x)) := by
      rw [hex]
      apply List.ext_getElem
      · simp
      · intro i hi₁ _
        simp only [List.length_mapIdx, List.length_map] at hi₁
        simp only [List.getElem_mapIdx, List.getElem_map, ← List.map_take]
        rw [hanti, orientValue_flip_neg]
    rw [hpts]
    generalize (h.extract w.first (w.last + 1)).mapIdx
        (fun i x => orientValue side (pot.sample (h.take (w.first + i)) x)) = pts
    cases pts with
    | nil => rfl
    | cons first rest =>
      cases e with
      | interiorOnly => rfl
      | fromRest => rfl
      | withPredecessor =>
        by_cases hf0 : w.first = 0
        · simp [hf0]
        · simp only [hf0, ↓reduceIte, List.getElem?_map]
          cases h[w.first - 1]? with
          | none => rfl
          | some x =>
            simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, ← List.map_take]
            rw [hanti, orientValue_flip_neg]

private theorem map_takeWhile_eq {α β : Type _} (f : α → β) (q : β → Bool) :
    ∀ {xs ys : List α}, xs.map f = ys.map f →
      (xs.takeWhile (fun x => q (f x))).map f = (ys.takeWhile (fun y => q (f y))).map f
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases h with ⟨hxy, hrest⟩
    simp only [List.takeWhile_cons, hxy]
    cases q (f y) with
    | false => rfl
    | true => simp [hxy, map_takeWhile_eq f q hrest]

/-- 对任意力度配方与比较档，`divJudge` 满足镜像规格 `DivJudgeMirrorEquiv`：当势满足反号等变且分解与中枢按规格镜像时，取反价格后的判定与原判定相等。 -/
theorem divJudge_mirrorEquiv (recipe : ForceRecipe) (mode : ForceCompareMode) :
    DivJudgeMirrorEquiv recipe mode := by
  intro hanti h d d' z z' i j hsteps hclose hcent hzs hze _ _
  have hsrc : d'.steps.map Seg.source = d.steps.map Seg.source := by
    have h1 := congrArg (List.map Prod.fst) hsteps
    simpa [List.map_map, Function.comp_def] using h1
  have hstep_src : ∀ k : Nat, d'.steps[k]?.map Seg.source = d.steps[k]?.map Seg.source := by
    intro k
    rw [← List.getElem?_map, ← List.getElem?_map, hsrc]
  have htw_map :
      (d'.ledger.centers.takeWhile (fun p => decide (p.start < z'.start))).map
          (fun p => (p.start, p.stop)) =
        (d.ledger.centers.takeWhile (fun p => decide (p.start < z.start))).map
          (fun p => (p.start, p.stop)) := by
    rw [hzs]
    exact map_takeWhile_eq (fun p : Center ℚ => (p.start, p.stop))
      (fun ab => decide (ab.1 < z.start)) hcent
  have hprev_eq :
      ((d'.ledger.centers.takeWhile (fun p => decide (p.start < z'.start))).getLast?).map
          (fun p => (p.start, p.stop)) =
        ((d.ledger.centers.takeWhile (fun p => decide (p.start < z.start))).getLast?).map
          (fun p => (p.start, p.stop)) := by
    rw [← List.getLast?_map, ← List.getLast?_map, htw_map]
  unfold divJudge
  simp only [Id.run, pure]
  cases hc' : d'.steps[j]? with
  | none =>
    cases hc : d.steps[j]? with
    | none => rfl
    | some cSeg =>
      have := hstep_src j
      rw [hc', hc] at this
      simp at this
  | some cSeg' =>
    cases hc : d.steps[j]? with
    | none =>
      have := hstep_src j
      rw [hc', hc] at this
      simp at this
    | some cSeg =>
      have hcsrc : cSeg'.source = cSeg.source := by
        have := hstep_src j
        rw [hc', hc] at this
        simpa using this
      rw [hclose j]
      cases hcl : d.closingDir? j with
      | none => rfl
      | some side =>
        simp only [Option.map_some, hze]
        by_cases hj : j < z.stop
        · simp [hj]
        · simp only [hj, ↓reduceIte]
          cases hp' : (d'.ledger.centers.takeWhile (fun p => decide (p.start < z'.start))).getLast? with
          | none =>
            cases hp : (d.ledger.centers.takeWhile (fun p => decide (p.start < z.start))).getLast? with
            | none => rfl
            | some prev =>
              rw [hp', hp] at hprev_eq
              simp at hprev_eq
          | some prev' =>
            cases hp : (d.ledger.centers.takeWhile (fun p => decide (p.start < z.start))).getLast? with
            | none =>
              rw [hp', hp] at hprev_eq
              simp at hprev_eq
            | some prev =>
              have hp_st : prev'.start = prev.start ∧ prev'.stop = prev.stop := by
                rw [hp', hp] at hprev_eq
                simpa using hprev_eq
              dsimp only
              have hcstart :
                  d'.steps[z.stop]?.map (·.source.first) = d.steps[z.stop]?.map (·.source.first) := by
                have := congrArg (Option.map Span.first) (hstep_src z.stop)
                simpa [Option.map_map, Function.comp_def] using this
              rw [hcstart]
              cases d.steps[z.stop]?.map (·.source.first) with
              | none => rfl
              | some cStart =>
                dsimp only
                rw [hcsrc]
                cases hcs : span? cStart cSeg.source.last with
                | none => rfl
                | some c =>
                  dsimp only
                  simp only [trendWindowOfDecomp?, DivGeometry.window?, hp_st.2, hzs,
                    bind, Option.bind]
                  by_cases hgap : prev.stop < z.start
                  · simp only [guard, hgap, ↓reduceIte, pure]
                    cases hfb' : d'.steps[prev.stop]? with
                    | none =>
                      cases hfb : d.steps[prev.stop]? with
                      | none => rfl
                      | some fb =>
                        have := hstep_src prev.stop
                        rw [hfb', hfb] at this
                        simp at this
                    | some fb' =>
                      cases hfb : d.steps[prev.stop]? with
                      | none =>
                        have := hstep_src prev.stop
                        rw [hfb', hfb] at this
                        simp at this
                      | some fb =>
                        dsimp only
                        have hfbsrc : fb'.source = fb.source := by
                          have := hstep_src prev.stop
                          rw [hfb', hfb] at this
                          simpa using this
                        cases hlb' : d'.steps[z.start - 1]? with
                        | none =>
                          cases hlb : d.steps[z.start - 1]? with
                          | none => rfl
                          | some lb =>
                            have := hstep_src (z.start - 1)
                            rw [hlb', hlb] at this
                            simp at this
                        | some lb' =>
                          cases hlb : d.steps[z.start - 1]? with
                          | none =>
                            have := hstep_src (z.start - 1)
                            rw [hlb', hlb] at this
                            simp at this
                          | some lb =>
                            dsimp only
                            have hlbsrc : lb'.source = lb.source := by
                              have := hstep_src (z.start - 1)
                              rw [hlb', hlb] at this
                              simpa using this
                            rw [hfbsrc, hlbsrc]
                            cases hb : span? fb.source.first lb.source.last with
                            | none => rfl
                            | some b =>
                              dsimp only
                              by_cases hbc : b.last ≤ c.first
                              · simp only [hbc, ↓reduceDIte]
                                rw [← List.map_take]
                                set past := h.take (cSeg.source.last + 1)
                                have hme :
                                    MakesNewExtreme (past.map Neg.neg) side.flip b c =
                                      MakesNewExtreme past side b c := by
                                  let w₀ : ForceWindow := ⟨b, c, none, hbc⟩
                                  simpa [Chan.Proofs.DivergenceLimitsExtremeRef.makesNewExtremeWith, w₀] using
                                    Chan.Proofs.DivergenceLimitsExtremeRef.makesNewExtremeWith_mirror
                                      .earlierOnly 0 past side w₀
                                have hfw :
                                    forceWeaker mode
                                      (recipe.atWindow ⟨b, c, some ((z'.b :: z'.c :: z'.more).foldl (fun raw seg => raw.join seg.source) z'.a.source, z'.core), hbc⟩)
                                      (past.map Neg.neg) side.flip =
                                    forceWeaker mode
                                      (recipe.atWindow ⟨b, c, some ((z.b :: z.c :: z.more).foldl (fun raw seg => raw.join seg.source) z.a.source, z.core), hbc⟩)
                                      past side := by
                                  unfold forceWeaker
                                  simp only [evalForce_eq_evalSpan, ForceRecipe.atWindow]
                                  rw [evalSpan_mirror recipe.potential hanti recipe.reading recipe.endpoint b past side,
                                    evalSpan_mirror recipe.potential hanti recipe.reading recipe.endpoint c past side]
                                rw [hme, hfw]
                              · simp [hbc]
                  · simp [guard, hgap]

/-- 把整条历史 `H` 截到零基下标 `i`（含）再交给 `DivOnline`，所得函数满足 `Chan.Defs.Path.DelayedCausal` 延迟 0；
在自由 `DivAnalysis` 下 `DivOnline` 只接收有限前缀，本条仅按类型与截断幂等成立，
不含动力学内容（后比较段右端落在当下见 `Chan.Proofs.DivergenceLimitsNestedRightEnd.divSegment_last_eq_now`）。 -/
theorem divOnline_delayedCausal (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode) :
    Chan.Defs.Path.DelayedCausal
      (fun (H : List ℚ) (i : Nat) =>
        DivOnline rule analyse depth since (H.take (i + 1)) side spec mode) 0 := by
  intro h i _
  simp [List.take_take]

/-! ### 二、趋势背驰与盘整背驰的作用域互斥 -/

/-- 在同一帧 `f` 与同一走势起点 `since` 上，若 `trendWindow?` 返回非空比较窗（作用域至少两枢），则对任意方向 `side₂`，盘整比较窗列表 `consolWindows` 必为空。 -/
theorem trendWindow_consolWindows_disjoint {rule : BlockRule.{0}} {depth : Nat} {h : List ℚ}
    (f : DivFrame rule depth h) (since : Nat) (side₁ side₂ : Dir) (w : ForceWindow)
    (ht : trendWindow? f since side₁ = some w) :
    consolWindows f since side₂ = [] := by
  unfold trendWindow? at ht
  simp only [bind, Option.bind] at ht
  unfold consolWindows consolWindowPair
  simp only [Id.run, pure]
  cases hsc : sameScope f.stage since h.length with
  | nil => simp [hsc, trendSide, guard] at ht
  | cons z zs =>
    cases zs with
    | nil => simp [hsc, trendSide, guard] at ht
    | cons z₂ zs₂ => rfl

/-- 在同一规则、分析器、层深、走势起点 `since` 与历史前缀 `h` 上，趋势背驰 `TrendDiv` 与盘整背驰 `ConsolDiv` 作用域互斥（即使两侧方向、力度配置与比较档不同）。 -/
theorem trendDiv_consolDiv_disjoint (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h : List ℚ)
    (side₁ side₂ : Dir) (spec₁ spec₂ : ForceSpec) (mode₁ mode₂ : ForceCompareMode)
    (ht : TrendDiv rule analyse depth since h side₁ spec₁ mode₁ = true) :
    ConsolDiv rule analyse depth since h side₂ spec₂ mode₂ = false := by
  unfold TrendDiv at ht
  unfold ConsolDiv
  cases hf : analyse depth h with
  | none => simp [hf] at ht
  | some f =>
    rw [hf] at ht
    simp only [Option.any_some] at ht ⊢
    cases htw : trendWindow? f since side₁ with
    | none => simp [htw] at ht
    | some w =>
      rw [trendWindow_consolWindows_disjoint f since side₁ side₂ w htw]
      rfl

/-! ### 三、趋势终结三标签互斥与情形一、二位置门排斥 -/

/-- 在同一组参数下，`trendEndClassify` 对两个不同标签 `l₁ ≠ l₂` 不能同时返回 `true`；
本条由 `trendEndClassify` 将单值 `Option TrendEndCase`（`confirmedCase?`）与 `some label` 判等而按定义成立，
不证明三种终结条件的动力学条件本身互斥。 -/
theorem trendEndClassify_disjoint (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h tail : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode) (l₁ l₂ : TrendEndCase)
    (hne : l₁ ≠ l₂)
    (h₁ : trendEndClassify rule analyse depth since h tail side spec mode l₁ = true) :
    trendEndClassify rule analyse depth since h tail side spec mode l₂ = false := by
  unfold trendEndClassify at h₁ ⊢
  simp only [decide_eq_true_eq] at h₁
  simp [h₁, hne]

private theorem ahead_irrefl (side : Dir) (x : ℚ) : ahead side x x = false := by
  cases side <;> simp [ahead]

private theorem progresses_implies_first_lt_last (h : List ℚ) (w : Span) (side : Dir)
    (hp : progresses h w side = true) : w.first < w.last := by
  unfold progresses at hp
  cases h1 : h[w.first]? with
  | none => simp [h1] at hp
  | some p =>
    cases h2 : h[w.last]? with
    | none => simp [h1, h2] at hp
    | some q =>
      simp only [h1, h2] at hp
      have hne : w.first ≠ w.last := by
        intro heq
        rw [heq, h2] at h1
        injection h1 with hpq
        subst hpq
        rw [ahead_irrefl] at hp
        exact Bool.noConfusion hp
      exact Nat.lt_of_le_of_ne w.ordered hne

private theorem trendWindowOfDecomp_later {d : Decomposition ℚ} {prev z : Center ℚ} {c : Span}
    {w : ForceWindow} (h : trendWindowOfDecomp? d prev z c = some w) : w.later = c := by
  unfold trendWindowOfDecomp? DivGeometry.window? at h
  simp only [bind, Option.bind] at h
  cases h1 : (guard (prev.stop < z.start) : Option Unit) with
  | none => simp [h1] at h
  | some _ =>
    rw [h1] at h; dsimp only at h
    cases h2 : d.steps[prev.stop]? with
    | none => simp [h2] at h
    | some fb =>
      rw [h2] at h; dsimp only at h
      cases h3 : d.steps[z.start - 1]? with
      | none => simp [h3] at h
      | some lb =>
        rw [h3] at h; dsimp only at h
        cases h4 : span? fb.source.first lb.source.last with
        | none => simp [h4] at h
        | some b =>
          rw [h4] at h; dsimp only at h
          split at h
          · injection h with hEq; subst hEq; rfl
          · simp at h

private theorem trendWindow_extract {r : BlockRule.{0}} {k : Nat} {h : List ℚ}
    {f : DivFrame r k h} {since : Nat} {side : Dir} {w : ForceWindow}
    (htw : trendWindow? f since side = some w) :
    ∃ z now,
      (sameScope f.stage since h.length).getLast? = some z ∧
      h.getLast? = some now ∧
      progresses h w.later side = true ∧
      ahead side now (edge side z.core) = true := by
  unfold trendWindow? at htw
  simp only [bind, Option.bind] at htw
  cases h0 : (guard (trendSide side (sameScope f.stage since h.length) = true) : Option Unit) with
  | none => simp [h0] at htw
  | some _ =>
    rw [h0] at htw; dsimp only at htw
    cases hrev : (sameScope f.stage since h.length).reverse with
    | nil => simp [hrev] at htw
    | cons z tail1 =>
      cases tail1 with
      | nil => simp [hrev] at htw
      | cons prev rest =>
        rw [hrev] at htw; dsimp only at htw
        cases ho : f.opened with
        | none => simp [ho] at htw
        | some openAt =>
          rw [ho] at htw; dsimp only at htw
          cases hc : span? ((f.stage.steps[z.stop]?.map (·.source.first)).getD openAt) (h.length - 1) with
          | none => simp [hc] at htw
          | some c =>
            rw [hc] at htw; dsimp only at htw
            cases htd : trendWindowOfDecomp? f.stage prev z c with
            | none => simp [htd] at htw
            | some w' =>
              rw [htd] at htw; dsimp only at htw
              cases hnow : h.getLast? with
              | none => simp [hnow] at htw
              | some now =>
                rw [hnow] at htw; dsimp only at htw
                by_cases hcond : (progresses h w'.earlier side && progresses h c side &&
                    ahead side now (edge side z.core)) = true
                · simp only [guard, hcond, ↓reduceIte, pure] at htw
                  injection htw with hwEq
                  subst hwEq
                  simp only [Bool.and_eq_true] at hcond
                  have hgl : (sameScope f.stage since h.length).getLast? = some z := by
                    rw [← List.head?_reverse, hrev]; rfl
                  have hwlat : w'.later = c := trendWindowOfDecomp_later htd
                  exact ⟨z, now, hgl, rfl, hwlat ▸ hcond.1.2, hcond.2⟩
                · simp only [guard, hcond] at htw
                  simp at htw

/-- 趋势背驰成立时，`spec` 指名的后比较段不退化：起点严格早于终点（由 `trendWindow?` 的推进门得出）。 -/
theorem trendDiv_later_first_lt_last (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode)
    (ht : TrendDiv rule analyse depth since h side spec mode = true) :
    spec.window.later.first < spec.window.later.last := by
  unfold TrendDiv at ht
  cases hf : analyse depth h with
  | none => simp [hf] at ht
  | some f =>
    rw [hf] at ht; simp only [Option.any_some] at ht
    cases htw : trendWindow? f since side with
    | none => simp [htw] at ht
    | some w =>
      rw [htw] at ht; simp only [Option.any_some] at ht
      unfold passes matchesWindow at ht
      simp only [Bool.and_eq_true, beq_iff_eq] at ht
      have hlat : spec.window.later = w.later := ht.1.1.1.2
      obtain ⟨_, _, _, _, hprog, _⟩ := trendWindow_extract htw
      rw [hlat]
      exact progresses_implies_first_lt_last h w.later side hprog

/-- 当 `TrendDiv` 成立时，对任意自然数 `endZ`，
`endZ ≤ spec.window.later.first`（`confirmedCase?` 情形一的位置门）与 `spec.window.later.last ≤ endZ`（情形二的位置门）不能同时成立；
该排斥不依赖 `confirmedCase?` 的分支次序，本条不涉及情形三与前两者的关系。 -/
theorem divergentExit_internalReversal_gates_disjoint (rule : BlockRule.{0})
    (analyse : DivAnalysis rule) (depth since : Nat) (h : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode) (endZ : Nat)
    (ht : TrendDiv rule analyse depth since h side spec mode = true) :
    ¬ (endZ ≤ spec.window.later.first ∧ spec.window.later.last ≤ endZ) := by
  have hlt := trendDiv_later_first_lt_last rule analyse depth since h side spec mode ht
  omega

/-! ### 四、`trendSide` 与 `classifyTrend` 对齐 -/

private theorem not_gapUp_and_gapDown {a b : Bar ℚ}
    (hu : gapUp a b) (hd : gapDown a b) : False := by
  have h1 : a.hi < b.lo := hu
  have h2 : b.hi < a.lo := hd
  have h3 : a.lo ≤ a.hi := a.ordered
  have h4 : b.lo ≤ b.hi := b.ordered
  exact not_lt.mpr (le_trans h4 (le_trans (le_of_lt h2) h3)) h1

/-- 当 `DivGeometry.trendSide` 的中枢列表输入取为完成块 `b` 的中枢列表 `b.centers` 时，其布尔输出与 `classifyTrend b = some (trendKind side)` 一致。 -/
theorem trendSide_eq_classifyTrend (xs : List (Seg ℚ)) (b : Finished xs) (side : Dir) :
    trendSide side b.centers = decide (classifyTrend b = some (trendKind side)) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  unfold trendSide classifyTrend
  cases hb : b.centers with
  | nil => simp
  | cons z₁ rest =>
    cases rest with
    | nil => cases side <;> simp [trendKind]
    | cons z₂ zs =>
      simp only [List.length_cons, ge_iff_le, Nat.le_add_left, decide_true, Bool.true_and]
      set pairs := (z₁ :: z₂ :: zs).zip (z₁ :: z₂ :: zs).tail
      have hUpEq :
          (pairs.all fun (a, b) => decide (gapUp a.zZone.hull b.zZone.hull)) =
            (pairs.all fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) := rfl
      have hDownEq :
          (pairs.all fun (a, b) => decide (gapDown a.zZone.hull b.zZone.hull)) =
            (pairs.all fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) := rfl
      cases side with
      | up =>
        simp only [trendKind]
        rw [hUpEq]
        cases (pairs.all fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) with
        | true => simp
        | false =>
          cases (pairs.all fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) <;> simp
      | down =>
        simp only [trendKind]
        rw [hDownEq]
        cases hU : (pairs.all fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) with
        | true =>
          have hDf : (pairs.all fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) = false := by
            rw [List.all_eq_true] at hU
            have h12 : gapUp z₁.zZone.hull z₂.zZone.hull :=
              of_decide_eq_true (hU (z₁, z₂) (by simp [pairs]))
            apply Bool.eq_false_iff.mpr
            intro hD
            rw [List.all_eq_true] at hD
            exact not_gapUp_and_gapDown h12 (of_decide_eq_true (hD (z₁, z₂) (by simp [pairs])))
          simp [hDf]
        | false =>
          cases (pairs.all fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) <;> simp

/-- 当分解 `d` 的作用域中枢列表 `sameScope d since n` 与完成块 `b` 的中枢列表 `b.centers` 相等时，
`trendSide side (sameScope d since n)` 与 `decide (classifyTrend b = some (trendKind side))` 相等。 -/
theorem trendSide_sameScope_eq_classifyTrend (d : Decomposition ℚ) (since n : Nat)
    (b : Finished d.steps) (side : Dir)
    (halign : sameScope d since n = b.centers) :
    trendSide side (sameScope d since n) = decide (classifyTrend b = some (trendKind side)) := by
  rw [halign]
  exact trendSide_eq_classifyTrend d.steps b side

/-! ### 五、一类点与终结情形一、转折后继分类、小转大条件抽取、区间套嵌套与价格层两可延拓 -/

/-- 若分解 `d` 中每个结束于切点 `cut` 且分类为 `trendKind side` 的完成块均没有位于末枢之后的独立离开段（即 `b.stop ≤ z.stop`），则反向一类点 `firstPoint d judge side.flip cut` 必为 `false`。 -/
theorem no_firstPoint_without_independent_exit (d : Decomposition ℚ)
    (judge : StrengthJudge ℚ) (side : Dir) (cut : Nat)
    (hno : ∀ b ∈ d.ledger.completed,
      b.stop = cut → classifyTrend b = some (trendKind side) →
      ∀ z, b.centers.getLast? = some z → b.stop ≤ z.stop) :
    firstPoint d judge side.flip cut = false := by
  apply Bool.eq_false_iff.mpr
  intro hfp
  obtain ⟨_, _, _, b, hb, hbstop, hct, z, _, _, _, _, hrev, _, _, hzlt, _⟩ :=
    Chan.Proofs.SignalBasics.firstPoint_implies_structure_and_judge d judge side.flip cut hfp
  have hct' : classifyTrend b = some (trendKind side) := by
    cases side <;> simpa [Dir.flip, trendKind] using hct
  have hgl : b.centers.getLast? = some z := by
    rw [← List.head?_reverse, hrev]
    rfl
  have hle := hno b hb hbstop hct' z hgl
  omega

private theorem extract_getLast?_eq_getElem? {α : Type _} {xs ys : List α} {a b : Nat}
    (hex : xs.extract a b = ys) (hab : a < b) (hblen : b ≤ xs.length) :
    ys.getLast? = xs[b - 1]? := by
  have hlen : ys.length = b - a := by
    rw [← hex, List.extract_eq_take_drop, List.length_take, List.length_drop]
    omega
  have hne : ys ≠ [] := by
    intro hnil
    rw [hnil] at hlen
    simp at hlen
    omega
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
  have hidx_lt : b - 1 < xs.length := by omega
  rw [List.getElem?_eq_getElem hidx_lt]
  congr 1
  have hy_get : ys[ys.length - 1]'(by omega) = (xs.extract a b)[b - a - 1]'(by
      rw [hex]; omega) := by
    subst hex
    simp [hlen]
  rw [hy_get]
  simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop]
  congr 1
  omega

/-- 若 `confirmedCase?` 给出情形一标签 `some .divergentExit`，则在线趋势背驰 `TrendDiv` 与事后确认 `DivConfirmed` 均成立，且存在延拓帧 `g`、同向趋势完成块 `finished` 与其末枢 `z'` 满足 `z'.stop < finished.stop`（即存在位于末枢之后的独立离开段）。 -/
theorem confirmedCase_divergentExit_has_independent_exit
    (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h tail : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (hcase : confirmedCase? rule analyse depth since h tail side spec mode = some .divergentExit) :
    TrendDiv rule analyse depth since h side spec mode = true ∧
    DivConfirmed rule analyse depth since h tail side spec mode = true ∧
    ∃ (g : DivFrame rule depth (h ++ tail)) (finished : Finished g.stage.steps) (z' : Center ℚ),
      analyse depth (h ++ tail) = some g ∧
      finished ∈ g.stage.ledger.completed ∧
      finished.first = since ∧
      classifyTrend finished = some (trendKind side) ∧
      finished.centers.getLast? = some z' ∧
      z'.stop < finished.stop := by
  unfold confirmedCase? at hcase
  cases hf : analyse depth h with
  | none => simp [hf] at hcase
  | some f =>
    rw [hf] at hcase; dsimp only at hcase
    cases hg : analyse depth (h ++ tail) with
    | none => simp [hg] at hcase
    | some g =>
      rw [hg] at hcase; dsimp only at hcase
      simp only [bind, Option.bind_eq_some_iff] at hcase
      obtain ⟨_, _, z, _, z', _, finished, hfin, endZ, hend, hbody⟩ := hcase
      by_cases h1 :
          (decide (endZ ≤ spec.window.later.first) &&
            g.stage.steps[finished.stop - 1]?.any (fun s => s.source.last == spec.window.later.last) &&
            TrendDiv rule analyse depth since h side spec mode &&
            DivConfirmed rule analyse depth since h tail side spec mode) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        obtain ⟨⟨⟨hend_le, hlast_any⟩, htrend⟩, hconf⟩ := h1
        have hfin_mem : finished ∈ g.stage.ledger.completed :=
          List.mem_of_find?_eq_some hfin
        have hfin_pred := List.find?_some hfin
        simp only [decide_eq_true_eq] at hfin_pred
        obtain ⟨hfin_first, hfin_ct, hfin_last⟩ := hfin_pred
        have hfin_ct' : classifyTrend finished = some (trendKind side) := by
          cases side <;> simpa [trendKind] using hfin_ct
        have hz'_mem : z' ∈ finished.centers := by
          obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.mp hfin_last
          rw [hpre]
          exact List.mem_append_right _ List.mem_cons_self
        have hins := finished.inside z' hz'_mem
        have hz'_lt : z'.stop < finished.stop := by
          by_contra hnot
          have hzeq : z'.stop = finished.stop := by omega
          have hz'_start_lt : z'.start < z'.stop := by
            simp [Center.stop, Center.cover]
          have hcov_last : z'.cover.getLast? = g.stage.steps[finished.stop - 1]? := by
            rw [← hzeq]
            exact extract_getLast?_eq_getElem? hins.2.2 hz'_start_lt
              (le_trans hins.2.1 finished.bounded.2)
          unfold lastRaw? at hend
          rw [hcov_last] at hend
          cases hs : g.stage.steps[finished.stop - 1]? with
          | none => simp [hs] at hend
          | some s =>
            rw [hs] at hend hlast_any
            simp only [Option.map_some, Option.some.injEq] at hend
            simp only [Option.any_some, beq_iff_eq] at hlast_any
            have hlt := trendDiv_later_first_lt_last rule analyse depth since h side spec mode htrend
            omega
        exact ⟨htrend, hconf, g, finished, z', rfl, hfin_mem, hfin_first, hfin_ct', hfin_last, hz'_lt⟩
      · split at hbody
        · exact absurd ‹_› h1
        · split at hbody
          · simp [pure] at hbody
          · simp only [Option.bind_eq_some_iff] at hbody
            obtain ⟨_, _, _, _, _, _, hret⟩ := hbody
            simp [pure] at hret

/-- 若 `DivGeometry.oldTrend? d side turn = some span`，则账本中存在相邻完成块 `(a, b)` 满足 `a.stop = b.first`、`a` 分类为原方向趋势，且异类后继 `b` 恰分类为盘整或反向趋势二者之一。 -/
theorem oldTrend?_implies_post_turn_classification (d : Decomposition ℚ)
    (side : Dir) (turn : Nat) (span : Span)
    (hold : oldTrend? d side turn = some span) :
    ∃ a b,
      (a, b) ∈ d.ledger.completed.zip d.ledger.completed.tail ∧
      a.stop = b.first ∧
      classifyTrend a = some (trendKind side) ∧
      (classifyTrend b = some .consolidation ∨ classifyTrend b = some (trendKind side.flip)) := by
  unfold oldTrend? at hold
  simp only [bind, Option.bind_eq_some_iff] at hold
  obtain ⟨⟨a, b⟩, hfind, _⟩ := hold
  have hmem : (a, b) ∈ d.ledger.completed.zip d.ledger.completed.tail :=
    List.mem_of_find?_eq_some hfind
  have hpred := List.find?_some hfind
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
  obtain ⟨⟨⟨hstop, hca⟩, hcb⟩, _⟩ := hpred
  refine ⟨a, b, hmem, hstop, hca, ?_⟩
  cases hkb : classifyTrend b with
  | none => simp [hkb] at hcb
  | some k =>
    rw [hkb] at hcb
    simp only [Option.any_some, bne_iff_ne, ne_eq] at hcb
    cases side <;> cases k <;> simp [Dir.flip, trendKind] at hcb ⊢

/-- 若 `SmallDivTriggersBigTurn` 返回 `true`，则按定义可展开得到 `small < big`、`h.length - 1 ≤ turn`、
存在 `n < tail.length` 使 `tail.take (n + 1)` 满足小级 `DivConfirmed`，以及大级与次级延拓帧 `g`、`sub`、
大级 `oldTrend? g.stage side turn = some span`（满足 `span.first ≤ spec.window.later.first`）和该跨度内最后一个次级中枢 `z` 上的反向离开下标 `i` 与回试段 `retest`（满足 `h.length - 1 ≤ retest.source.last`，
对应 `subBreak` 在 `thirdOnly := true` 下的条件）。 -/
theorem smallDivTriggersBigTurn_implies_sublevel_third
    (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (small big since turn : Nat) (h tail : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (htrig : SmallDivTriggersBigTurn rule analyse small big since turn h tail side spec mode = true) :
    small < big ∧
    h.length - 1 ≤ turn ∧
    (∃ n < tail.length,
      DivConfirmed rule analyse small since h (tail.take (n + 1)) side spec mode = true) ∧
    ∃ (g : DivFrame rule big (h ++ tail)) (sub : DivFrame rule (big - 1) (h ++ tail))
      (span : Span) (z : Center ℚ) (i : Nat) (retest : Seg ℚ),
      analyse big (h ++ tail) = some g ∧
      analyse (big - 1) (h ++ tail) = some sub ∧
      oldTrend? g.stage side turn = some span ∧
      span.first ≤ spec.window.later.first ∧
      (sub.stage.ledger.centers.filter fun v =>
        decide (span.first ≤ v.a.source.first ∧ v.c.source.last ≤ span.last)).getLast? = some z ∧
      z.departureIndex? side.flip sub.stage.steps = some i ∧
      sub.stage.steps[i + 1]? = some retest ∧
      h.length - 1 ≤ retest.source.last := by
  unfold SmallDivTriggersBigTurn at htrig
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at htrig
  obtain ⟨⟨⟨hlt, hturn⟩, ⟨n, hn, hconf⟩⟩, hmatch⟩ := htrig
  refine ⟨hlt, hturn, ⟨n, hn, hconf⟩, ?_⟩
  cases hg : analyse big (h ++ tail) with
  | none => simp [hg] at hmatch
  | some g =>
    cases hsub : analyse (big - 1) (h ++ tail) with
    | none => simp [hg, hsub] at hmatch
    | some sub =>
      rw [hg, hsub] at hmatch; dsimp only at hmatch
      cases hold : oldTrend? g.stage side turn with
      | none => simp [hold] at hmatch
      | some span =>
        rw [hold] at hmatch
        simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hmatch
        obtain ⟨hspan_le, hsb⟩ := hmatch
        unfold subBreak at hsb
        simp only [Id.run, pure] at hsb
        cases hz : (sub.stage.ledger.centers.filter fun v =>
            decide (span.first ≤ v.a.source.first ∧ v.c.source.last ≤ span.last)).getLast? with
        | none => rw [hz] at hsb; simp at hsb
        | some z =>
          rw [hz] at hsb; dsimp only at hsb
          cases hdep : z.departureIndex? side.flip sub.stage.steps with
          | none => rw [hdep] at hsb; simp at hsb
          | some i =>
            rw [hdep] at hsb; dsimp only at hsb
            cases hret : sub.stage.steps[i + 1]? with
            | none => rw [hret] at hsb; simp at hsb
            | some retest =>
              rw [hret] at hsb
              simp only [Option.any_some, decide_eq_true_eq] at hsb
              by_cases hre : h.length - 1 ≤ retest.source.last
              · exact ⟨g, sub, span, z, i, retest, rfl, rfl, hold, hspan_le, hz, hdep, hret, hre⟩
              · simp [hre] at hsb

/-- 对单元素链 `[(k, s)]`，`NestedDivChain` 按定义与 `DivSegment` 的布尔返回值相等（无相邻对与尾项约束）。 -/
theorem nestedDivChain_singleton_iff (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (k : Nat) (s : Span) :
    NestedDivChain rule analyse since h side spec mode [(k, s)] =
      DivSegment rule analyse k since h side spec mode s := by
  simp [NestedDivChain, DivGeometry.checkedChain]

/-- 对单元素链 `[(k, s)]`，`StrictNestedDivChain` 按定义与 `DivSegment` 的布尔返回值相等（无相邻对与尾项约束）。 -/
theorem strictNestedDivChain_singleton_iff (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (k : Nat) (s : Span) :
    StrictNestedDivChain rule analyse since h side spec mode [(k, s)] =
      DivSegment rule analyse k since h side spec mode s := by
  simp [StrictNestedDivChain, DivGeometry.checkedChain]

private theorem adjacent_implies_pairwise {α : Type _} {R : α → α → Prop}
    (htrans : ∀ {a b c}, R a b → R b c → R a c) :
    ∀ {xs : List α}, (∀ p ∈ xs.zip xs.tail, R p.1 p.2) → xs.Pairwise R
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: rest, hadj => by
    have hxy : R x y := hadj (x, y) (by simp)
    have hrest : (y :: rest).Pairwise R :=
      adjacent_implies_pairwise (R := R) (xs := y :: rest) htrans
        (fun p hp => hadj p (List.mem_cons_of_mem _ hp))
    rw [List.pairwise_cons]
    refine ⟨?_, hrest⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hzt
    · exact hxy
    · exact htrans hxy ((List.pairwise_cons.mp hrest).1 z hzt)

private theorem pairwise_strict_fst_length_le :
    ∀ {k₀ : Nat} {s₀ : Span} {tl : List (Nat × Span)},
      ((k₀, s₀) :: tl).Pairwise (fun x y => y.1 < x.1 ∧ SpanWithin y.2 x.2) →
      ((k₀, s₀) :: tl).length ≤ k₀ + 1
  | _, _, [], _ => by simp
  | k₀, _, (k₁, s₁) :: rest, hpw => by
    rw [List.pairwise_cons] at hpw
    have hlt : k₁ < k₀ := (hpw.1 (k₁, s₁) List.mem_cons_self).1
    have ih := pairwise_strict_fst_length_le hpw.2
    simp only [List.length_cons] at ih ⊢
    omega

/-- 若 `NestedDivChain` 在 `chain` 上成立，则 `chain` 非空，首项 `(k₀, s₀)` 满足 `DivSegment`，链上任意前后两项均层深严格下降且跨度非严格嵌套，并且链长不超过 `k₀ + 1`。 -/
theorem nestedDivChain_pairwise_nested (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (chain : List (Nat × Span))
    (hnest : NestedDivChain rule analyse since h side spec mode chain = true) :
    ∃ k₀ s₀ tl,
      chain = (k₀, s₀) :: tl ∧
      DivSegment rule analyse k₀ since h side spec mode s₀ = true ∧
      chain.Pairwise (fun x y => y.1 < x.1 ∧ SpanWithin y.2 x.2) ∧
      chain.length ≤ k₀ + 1 := by
  unfold NestedDivChain DivGeometry.checkedChain at hnest
  simp only [Bool.and_eq_true, List.all_eq_true] at hnest
  obtain ⟨⟨hhead, _⟩, hadj⟩ := hnest
  cases chain with
  | nil => simp at hhead
  | cons hd tl =>
    rcases hd with ⟨k₀, s₀⟩
    simp only [List.head?_cons, Option.any_some] at hhead
    have hpw : ((k₀, s₀) :: tl).Pairwise (fun x y => y.1 < x.1 ∧ SpanWithin y.2 x.2) := by
      apply adjacent_implies_pairwise
      · intro a b c hab hbc
        exact ⟨lt_trans hbc.1 hab.1, le_trans hab.2.1 hbc.2.1, le_trans hbc.2.2 hab.2.2⟩
      · intro p hp
        rcases p with ⟨⟨k, u⟩, ⟨j, v⟩⟩
        exact of_decide_eq_true (hadj ((k, u), (j, v)) hp)
    exact ⟨k₀, s₀, tl, rfl, hhead, hpw, pairwise_strict_fst_length_le hpw⟩

/-- 若 `StrictNestedDivChain` 在 `chain` 上成立，则链上任意前后两项均层深严格下降且跨度真包含（`SpanWithin y.2 x.2 ∧ x.2 ≠ y.2`）。 -/
theorem strictNestedDivChain_pairwise_strict (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (chain : List (Nat × Span))
    (hstrict : StrictNestedDivChain rule analyse since h side spec mode chain = true) :
    chain.Pairwise (fun x y => y.1 < x.1 ∧ SpanWithin y.2 x.2 ∧ x.2 ≠ y.2) := by
  unfold StrictNestedDivChain at hstrict
  simp only [Bool.and_eq_true, List.all_eq_true] at hstrict
  obtain ⟨_, hadj⟩ := hstrict
  apply adjacent_implies_pairwise
  · intro a b c hab hbc
    refine ⟨lt_trans hbc.1 hab.1, ⟨le_trans hab.2.1.1 hbc.2.1.1, le_trans hbc.2.1.2 hab.2.1.2⟩, ?_⟩
    intro heq
    apply hab.2.2
    have h1 : a.2.first = b.2.first := by
      have ha1 := hab.2.1.1
      have hb1 := hbc.2.1.1
      rw [← heq] at hb1
      omega
    have h2 : a.2.last = b.2.last := by
      have ha2 := hab.2.1.2
      have hb2 := hbc.2.1.2
      rw [← heq] at hb2
      omega
    rcases a with ⟨_, ⟨af, al, _⟩⟩
    rcases b with ⟨_, ⟨bf, bl, _⟩⟩
    simp only at h1 h2 ⊢
    subst h1 h2
    rfl
  · intro p hp
    rcases p with ⟨⟨k, u⟩, ⟨j, v⟩⟩
    obtain ⟨hk, hsub, hne⟩ := of_decide_eq_true (hadj ((k, u), (j, v)) hp)
    exact ⟨Nat.lt_of_lt_of_eq (Nat.lt_succ_self j) hk.symm, hsub, hne⟩

private theorem touches_edge (z : Center ℚ) (side : Dir) : touches z (edge side z.core) = true := by
  cases side <;> simp [touches, edge, z.core.ordered]

private theorem list_min_le_mem : ∀ {xs : List ℚ} {mn x : ℚ},
    xs.min? = some mn → x ∈ xs → mn ≤ x
  | [], _, _, h, _ => by simp at h
  | [a], mn, x, h, hx => by
    simp only [List.min?_cons, Option.elim, Option.some.injEq] at h
    subst h
    have := List.mem_singleton.mp hx
    subst this
    exact le_refl _
  | a :: b :: rest, mn, x, h, hx => by
    rw [List.min?_cons] at h
    cases htail : (b :: rest).min? with
    | none =>
      have : (b :: rest) ≠ [] := by simp
      exact False.elim (List.min?_eq_none_iff.mp htail |> this)
    | some m =>
      rw [htail] at h
      simp only [Option.elim, Option.some.injEq] at h
      subst h
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (list_min_le_mem htail hmem)

private theorem list_mem_le_max : ∀ {xs : List ℚ} {mx x : ℚ},
    xs.max? = some mx → x ∈ xs → x ≤ mx
  | [], _, _, h, _ => by simp at h
  | [a], mx, x, h, hx => by
    simp only [List.max?_cons, Option.elim, Option.some.injEq] at h
    subst h
    have := List.mem_singleton.mp hx
    subst this
    exact le_refl _
  | a :: b :: rest, mx, x, h, hx => by
    rw [List.max?_cons] at h
    cases htail : (b :: rest).max? with
    | none =>
      have : (b :: rest) ≠ [] := by simp
      exact False.elim (List.max?_eq_none_iff.mp htail |> this)
    | some m =>
      rw [htail] at h
      simp only [Option.elim, Option.some.injEq] at h
      subst h
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_max_left _ _
      · exact le_trans (list_mem_le_max htail hmem) (le_max_right _ _)

private theorem mem_samples_last (h : List ℚ) (w : Span) (hlen : w.last < h.length) (now : ℚ)
    (hlast : w.last + 1 = h.length) (hnow : h.getLast? = some now) :
    now ∈ samples h w := by
  have hne : h ≠ [] := by
    intro hemp; subst hemp; simp at hlen
  have hnow_eq : h[h.length - 1]'(by omega) = now := by
    rw [List.getLast?_eq_some_getLast hne] at hnow
    injection hnow with hq
    rw [← hq, List.getLast_eq_getElem]
  unfold samples
  rw [List.extract_eq_take_drop]
  rw [List.mem_iff_getElem]
  have hord := w.ordered
  refine ⟨w.last - w.first, ?_, ?_⟩
  · rw [List.length_take, List.length_drop]
    omega
  · rw [List.getElem_take, List.getElem_drop]
    have hidx : w.first + (w.last - w.first) = h.length - 1 := by omega
    simp only [hidx]
    exact hnow_eq

private theorem bounds_mem_le_max {h : List ℚ} {w : Span} {lo hi x : ℚ}
    (hb : bounds? h w = some (lo, hi)) (hx : x ∈ samples h w) : lo ≤ x ∧ x ≤ hi := by
  unfold bounds? at hb
  by_cases hge : w.last ≥ h.length
  · simp [hge] at hb
  · simp only [hge, ↓reduceIte, bind, Option.bind] at hb
    cases hmin : (samples h w).min? with
    | none => simp [hmin] at hb
    | some mn =>
      rw [hmin] at hb; dsimp only at hb
      cases hmax : (samples h w).max? with
      | none => simp [hmax] at hb
      | some mx =>
        rw [hmax] at hb
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact ⟨list_min_le_mem hmin hx, list_mem_le_max hmax hx⟩

private theorem not_ahead_edge_cap (side : Dir) (z : Center ℚ) (now : ℚ) (lo hi : ℚ)
    (hahead : ahead side now (edge side z.core) = true)
    (hin : lo ≤ now ∧ now ≤ hi) :
    !ahead side (edge side z.core) (extremum side (lo, hi)) = true := by
  cases side
  · unfold ahead edge at hahead
    unfold ahead edge extremum
    have hlt : z.core.hi < now := of_decide_eq_true hahead
    have hle : z.core.hi ≤ hi := le_trans (le_of_lt hlt) hin.2
    have hnot : ¬ (hi < z.core.hi) := not_lt.mpr hle
    simp [hnot]
  · unfold ahead edge at hahead
    unfold ahead edge extremum
    have hlt : now < z.core.lo := of_decide_eq_true hahead
    have hle : lo ≤ z.core.lo := le_trans hin.1 (le_of_lt hlt)
    have hnot : ¬ (z.core.lo < lo) := not_lt.mpr hle
    simp [hnot]

private theorem divOnline_extract_frame_last_center
    (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (hon : DivOnline rule analyse depth since h side spec mode = true) :
    ∃ (f : DivFrame rule depth h) (z : Center ℚ) (now : ℚ) (limits : ℚ × ℚ),
      analyse depth h = some f ∧
      (sameScope f.stage since h.length).getLast? = some z ∧
      h.getLast? = some now ∧
      ahead side now (edge side z.core) = true ∧
      bounds? h spec.window.later = some limits ∧
      spec.window.later.last + 1 = h.length := by
  have hseg : DivSegment rule analyse depth since h side spec mode spec.window.later = true := by
    simp [DivSegment, hon]
  have ⟨_, hlast⟩ :=
    Chan.Proofs.DivergenceLimitsNestedRightEnd.divSegment_last_eq_now
      rule analyse depth since h side spec mode spec.window.later hseg
  unfold DivOnline TrendDiv ConsolDiv at hon
  simp only [Bool.or_eq_true] at hon
  rcases hon with ht | hc
  · cases hf : analyse depth h with
    | none => simp [hf] at ht
    | some f =>
      rw [hf] at ht; simp only [Option.any_some] at ht
      cases htw : trendWindow? f since side with
      | none => simp [htw] at ht
      | some w =>
        rw [htw] at ht; simp only [Option.any_some] at ht
        unfold passes matchesWindow MakesNewExtreme at ht
        simp only [Bool.and_eq_true, beq_iff_eq] at ht
        have hlat : spec.window.later = w.later := ht.1.1.1.2
        have hb_some : ∃ lim, bounds? h spec.window.later = some lim := by
          rw [hlat]
          have hmne := ht.1.2
          cases hba : bounds? h w.earlier <;> cases hbc : bounds? h w.later <;> simp_all
        obtain ⟨limits, hblim⟩ := hb_some
        obtain ⟨z, now, hgl, hnow, _, hahead⟩ := trendWindow_extract htw
        exact ⟨f, z, now, limits, rfl, hgl, hnow, hahead, hblim, hlast⟩
  · cases hf : analyse depth h with
    | none => simp [hf] at hc
    | some f =>
      rw [hf] at hc; simp only [Option.any_some] at hc
      rw [List.any_eq_true] at hc
      obtain ⟨w, hwmem, hpass⟩ := hc
      unfold passes matchesWindow MakesNewExtreme at hpass
      simp only [Bool.and_eq_true, beq_iff_eq] at hpass
      have hlat : spec.window.later = w.later := hpass.1.1.1.2
      have hb_some : ∃ lim, bounds? h spec.window.later = some lim := by
        rw [hlat]
        have hmne := hpass.1.2
        cases hba : bounds? h w.earlier <;> cases hbc : bounds? h w.later <;> simp_all
      obtain ⟨limits, hblim⟩ := hb_some
      unfold consolWindows consolWindowPair at hwmem
      simp only [Id.run, pure] at hwmem
      cases hsc : sameScope f.stage since h.length with
      | nil => simp [hsc] at hwmem
      | cons z zs =>
        cases zs with
        | cons z2 zs2 => simp [hsc] at hwmem
        | nil =>
          simp only [hsc] at hwmem
          cases ho : f.opened with
          | none => simp [ho] at hwmem
          | some j =>
            rw [ho] at hwmem; dsimp only at hwmem
            cases hcs : span? j (h.length - 1) with
            | none => simp [hcs] at hwmem
            | some c =>
              rw [hcs] at hwmem; dsimp only at hwmem
              cases hbc : bounds? h c with
              | none => simp [hbc] at hwmem
              | some pq =>
                rw [hbc] at hwmem; dsimp only at hwmem
                cases hnow : h.getLast? with
                | none => simp [hnow] at hwmem
                | some now =>
                  rw [hnow] at hwmem; dsimp only at hwmem
                  by_cases hcond : (progresses h c side && ahead side now (edge side z.core) &&
                    (decide (pq.1 ≤ z.core.hi ∧ z.core.lo ≤ pq.2) ||
                      f.stage.steps.getLast?.any fun prev => decide (overlaps z.core prev.range))) = true
                  · simp only [Bool.and_eq_true] at hcond
                    have hgl : (sameScope f.stage since h.length).getLast? = some z := by
                      rw [hsc]; rfl
                    exact ⟨f, z, now, limits, rfl, hgl, rfl, hcond.1.2, hblim, hlast⟩
                  · rw [ite_eq_right_iff.mpr (fun hc => False.elim (hcond hc))] at hwmem
                    simp at hwmem

/-- 同一分析帧末枢上的价格层两可延拓：当 `DivOnline` 成立时，存在 `analyse depth h = some f` 与其作用域末枢 `z`，
使得既有非空尾段 `tail₁` 其全部样本满足 `touches z` 且 `DivTouchedCore` 为 `true`，
又对任意长度 `m` 存在长度为 `m` 的尾段 `tail₂` 其全部样本严格越过离开侧核沿 `edge side z.core` 且对任意 `n` 有 `DivConfirmed` 在 `tail₂.take n` 上为 `false`；
本条在自由 `DivAnalysis` 上只陈述价格层延拓，不陈述延拓出下一个中枢。 -/
theorem divOnline_two_way_extension (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (hon : DivOnline rule analyse depth since h side spec mode = true) :
    ∃ (f : DivFrame rule depth h) (z : Center ℚ),
      analyse depth h = some f ∧
      (sameScope f.stage since h.length).getLast? = some z ∧
      (∃ tail₁ : List ℚ, tail₁ ≠ [] ∧ tail₁.all (touches z) = true ∧
        DivTouchedCore rule analyse depth since h tail₁ side spec mode = true) ∧
      (∀ m : Nat, ∃ tail₂ : List ℚ, tail₂.length = m ∧
        tail₂.all (fun p => ahead side p (edge side z.core)) = true ∧
        ∀ n, DivConfirmed rule analyse depth since h (tail₂.take n) side spec mode = false) := by
  obtain ⟨f, z, now, limits, hf, hgl, hnow, hahead, hblim, hlast⟩ :=
    divOnline_extract_frame_last_center rule analyse depth since h side spec mode hon
  refine ⟨f, z, hf, hgl, ?_, ?_⟩
  · refine ⟨[edge side z.core], by simp, by simp [touches_edge], ?_⟩
    unfold DivTouchedCore DivGeometry.confirmedBy
    rw [hon, hf, hblim]
    dsimp only
    rw [hgl]
    simp only [Bool.true_and, Option.any_some, List.any_cons, List.any_nil, Bool.or_false,
      List.all_cons, List.all_nil, Bool.and_true, touches_edge]
    have hmem := mem_samples_last h spec.window.later (by omega) now hlast hnow
    have hin := bounds_mem_le_max hblim hmem
    exact not_ahead_edge_cap side z now limits.1 limits.2 hahead hin
  · intro m
    refine ⟨List.replicate m now, List.length_replicate, ?_, ?_⟩
    · rw [List.all_eq_true]
      intro p hp
      rw [List.mem_replicate] at hp
      rw [hp.2]
      exact hahead
    · intro n
      unfold DivConfirmed DivCrossedCore DivGeometry.confirmedBy
      rw [hon, hf, hblim]
      dsimp only
      rw [hgl]
      simp only [Bool.true_and, Option.any_some, Bool.and_eq_false_iff]
      left
      rw [List.any_eq_false]
      intro p hp
      have hp' := List.mem_of_mem_take hp
      rw [List.mem_replicate] at hp'
      rw [hp'.2, hahead]
      simp

/-! ### 六、事后确认定义的合取分量投影 -/

private theorem confirmedBy_return_projection
    (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (returned : Center ℚ → ℚ → Bool)
    (depth since : Nat) (h tail : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (hconf : DivGeometry.confirmedBy rule analyse returned depth since h tail side spec mode = true) :
    DivOnline rule analyse depth since h side spec mode = true ∧
    ∃ (f : DivFrame rule depth h) (z : Center ℚ),
      analyse depth h = some f ∧
      (sameScope f.stage since h.length).getLast? = some z ∧
      tail.any (returned z) = true := by
  unfold DivGeometry.confirmedBy at hconf
  simp only [Bool.and_eq_true] at hconf
  obtain ⟨hon, hmatch⟩ := hconf
  refine ⟨hon, ?_⟩
  cases hf : analyse depth h with
  | none => simp [hf] at hmatch
  | some f =>
    cases hb : bounds? h spec.window.later with
    | none => simp [hf, hb] at hmatch
    | some limits =>
      rw [hf, hb] at hmatch; dsimp only at hmatch
      simp only [Bool.and_eq_true] at hmatch
      cases hz : (sameScope f.stage since h.length).getLast? with
      | none => simp [hz] at hmatch
      | some z =>
        rw [hz] at hmatch
        simp only [Option.any_some] at hmatch
        exact ⟨f, z, rfl, hz, hmatch.1⟩

/-- 按 `DivConfirmed`（经 `DivGeometry.confirmedBy`）定义直接展开合取分量可得：若 `DivConfirmed = true`，
则 `DivOnline = true` 且存在分析帧 `f` 与其作用域末枢 `z`，使得 `tail` 存在样本不再严格越过离开侧核沿 `edge side z.core`；
本条仅为定义分量投影，不是动力学推导。 -/
theorem divConfirmed_return_by_projection (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h tail : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (hconf : DivConfirmed rule analyse depth since h tail side spec mode = true) :
    DivOnline rule analyse depth since h side spec mode = true ∧
    ∃ (f : DivFrame rule depth h) (z : Center ℚ),
      analyse depth h = some f ∧
      (sameScope f.stage since h.length).getLast? = some z ∧
      tail.any (fun p => !ahead side p (edge side z.core)) = true :=
  confirmedBy_return_projection rule analyse
    (fun z p => !ahead side p (edge side z.core)) depth since h tail side spec mode hconf

/-- 按 `DivTouchedCore`（经 `DivGeometry.confirmedBy`）定义直接展开合取分量可得：若 `DivTouchedCore = true`，
则 `DivOnline = true` 且存在分析帧 `f` 与其作用域末枢 `z`，使得 `tail` 存在样本满足 `touches z`（落入末枢闭核）；
本条仅为定义分量投影，不是动力学推导。 -/
theorem divTouchedCore_return_by_projection (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h tail : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (htouch : DivTouchedCore rule analyse depth since h tail side spec mode = true) :
    DivOnline rule analyse depth since h side spec mode = true ∧
    ∃ (f : DivFrame rule depth h) (z : Center ℚ),
      analyse depth h = some f ∧
      (sameScope f.stage since h.length).getLast? = some z ∧
      tail.any (touches z) = true :=
  confirmedBy_return_projection rule analyse touches depth since h tail side spec mode htouch

end

end Chan.Proofs.DivergenceBasics
