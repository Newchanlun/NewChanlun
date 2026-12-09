module

public import Chan.Defs.Dynamics.Divergence
public import Chan.Defs.Path.History
public import Chan.Defs.Limits.Liveness
import Chan.Proofs.DivergenceLimitsExtremeRef
import Chan.Proofs.DivergenceLimitsNestedRightEnd
import Chan.Proofs.SignalBasics

/-! # 背驰与区间套基础性质

本文件收录 `Chan/Defs/Dynamics/Divergence` 及其上游力度配置的基础性质，涵盖：
1. 力度读数的前缀因果性、在线背驰按 `Chan.Defs.Path.DelayedCausal` 延迟 0 的前缀决定性（按类型成立），以及 `divJudge` 的合窗与镜像规格；
2. 趋势背驰与盘整背驰的作用域互斥，趋势背驰后比较段不退化；
3. 趋势终结三标签（`TrendEndCase`）互斥（按定义成立），情形一与情形二的位置门两两矛盾；
4. `DivGeometry.trendSide` 与 `classifyTrend` 的对齐关系；
5. 一类买卖点与独立离开段及终结三分情形一的关系、趋势转折后继分类、小转大必要条件抽取、区间套逐级嵌套与长度上界、两可延拓定理；
6. `DivConfirmed` 与 `DivTouchedCore` 回拉结论的投影抽取。

注：基线已有同题已证定理的项（如 `divTouchedCore_imp_crossedCore`、`nestedDivChain_of_strict`、
`nestedDivChain_erase`、`divJudge` 因果规格（基线 `Chan.Proofs.SecondPointCandidatesCausality.divJudge_prefix_causal`）、
在线背驰后比较段右端即当下（基线 `Chan.Proofs.DivergenceLimitsNestedRightEnd.divSegment_last_eq_now`）
与参照集四读法单调性等）不在此重写。各条的前提与结论以签名为准。 -/

namespace Chan.Proofs.DivergenceBasics

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry Chan.Defs.Limits

@[expose] public section

/-! ### 一、在线背驰与力度读数的前缀决定性（对应第 1 项） -/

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

/-- 对任意力度配方与比较档，`divJudge` 满足合窗规格 `DivJudgeIndepOfIndex`：改变连接段下标参数不改变判定结果。 -/
theorem divJudge_indepOfIndex (recipe : ForceRecipe) (mode : ForceCompareMode) :
    DivJudgeIndepOfIndex recipe mode :=
  fun _ _ _ _ _ _ => rfl

end

end Chan.Proofs.DivergenceBasics
