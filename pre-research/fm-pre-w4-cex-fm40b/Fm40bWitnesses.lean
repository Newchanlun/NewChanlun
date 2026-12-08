module

public import Chan.Defs.Dynamics.StructImpulse
public import Chan.Proxy.Macd
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace ChanTest.StructImpulseWitnesses

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Dynamics

/-- 来源跨度 `[a, b]`、从价 `p` 走到价 `q` 的一段；方向按端价取。 -/
def leg (a b : Nat) (ab : a < b) (p q : ℚ) : ImpulseLeg :=
  let s := Seg.ofBounds (if p ≤ q then .up else .down) ⟨min p q, max p q, min_le_max⟩
    ⟨a, b, Nat.le_of_lt ab⟩ p q
    ⟨min_le_left .., le_max_left ..⟩ ⟨min_le_right .., le_max_right ..⟩
  ⟨s, DirectedEndpoints.fromSeg s, ab⟩

/-- 单段窗。 -/
def single (a : ImpulseLeg) : ImpulseWindow := ⟨a, [], List.IsChain.singleton _⟩

/-- 上、下、上三段：0 到 5，5 到 4，4 到 6，每段历时一格。速度依次是 5、-1、2。 -/
def legA : ImpulseLeg := leg 0 1 (by decide) 0 5

/-- 见 `legA`。 -/
def legB : ImpulseLeg := leg 1 2 (by decide) 5 4

/-- 见 `legA`。 -/
def legC : ImpulseLeg := leg 2 3 (by decide) 4 6

def wABC : ImpulseWindow := ⟨legA, [legB, legC], by decide +kernel⟩

def wBC : ImpulseWindow := ⟨legB, [legC], by decide +kernel⟩

/-- 另一条可作 `wBC` 前驱的段：从 0 到 9，历时一格，速度 9。 -/
def legA' : ImpulseLeg := leg 0 1 (by decide) 0 9

/-! ## 六种读数在同一个窗上的取值 -/

theorem six_readings_on_wBC :
    [impulseIn .endpointDiff .up wBC, impulseIn .posVar .up wBC,
      impulsePre .endpointDiff .up legA wBC (by decide +kernel),
      impulsePre .posVar .up legA wBC (by decide +kernel),
      impulseZero .endpointDiff .up 0 wBC, impulseZero .posVar .up 0 wBC] =
      [3, 3, -3, 3, 2, 3] := by decide +kernel

/-! ## 只读窗内的读数不可加；从静止起算的读数不可加 -/

theorem impulseIn_not_additive :
    [impulseIn .endpointDiff .up wABC, impulseIn .endpointDiff .up (single legA),
      impulseIn .endpointDiff .up wBC] = [-3, 0, 3] := by decide +kernel

theorem impulseZero_not_additive :
    [impulseZero .endpointDiff .up 0 wABC, impulseZero .endpointDiff .up 0 (single legA),
      impulseZero .endpointDiff .up 0 wBC] = [2, 5, 2] := by decide +kernel

/-! ## 带前驱的读数随前驱而变 -/

theorem impulsePre_depends_on_predecessor :
    [impulsePre .endpointDiff .up legA wBC (by decide +kernel),
      impulsePre .endpointDiff .up legA' wBC (by decide +kernel)] = [-3, -7] := by decide +kernel

/-! ## 末态速度与正变差在有回吐的窗上不同 -/

theorem fromRest_two_readings_differ :
    impulseFromRest .up wABC = ⟨2, 8⟩ ∧ impulseFromRest .up (single legA) = ⟨5, 5⟩ := by decide +kernel

/-! ## 回吐趋于消失时读数不趋于并成一段后的读数 -/

/-- 回吐幅度为 `eps` 的三段窗：0 到 5，5 到 `5 - eps`，`5 - eps` 到 6，每段历时一格。 -/
def dip (eps : ℚ) (h : 0 < eps) : ImpulseWindow :=
  ⟨leg 0 1 (by decide) 0 5,
    [leg 1 2 (by decide) 5 (5 - eps), leg 2 3 (by decide) (5 - eps) 6], by
      have hd : ¬ (5 : ℚ) ≤ 5 - eps := by linarith
      have hu : (5 : ℚ) - eps ≤ 6 := by linarith
      simp [ImpulseLeg.followedBy, leg, Seg.ofBounds, hd, hu, List.isChain_cons_cons]⟩

def dipTenth : ImpulseWindow :=
  ⟨leg 0 1 (by decide) 0 5,
    [leg 1 2 (by decide) 5 (49 / 10), leg 2 3 (by decide) (49 / 10) 6], by decide +kernel⟩

def dipThousandth : ImpulseWindow :=
  ⟨leg 0 1 (by decide) 0 5,
    [leg 1 2 (by decide) 5 (4999 / 1000), leg 2 3 (by decide) (4999 / 1000) 6], by decide +kernel⟩

theorem readings_jump_across_merge :
    impulseFromRest .up dipTenth = ⟨11 / 10, 31 / 5⟩ ∧
      impulseFromRest .up dipThousandth = ⟨1001 / 1000, 3001 / 500⟩ ∧
      impulseFromRest .up (single (leg 0 3 (by decide) 0 6)) = ⟨2, 2⟩ := by decide +kernel

/-- 回吐幅度正且任意小时，三段读数确为这两条仿射式。 -/
theorem readings_dip_formula (eps : ℚ) (h : 0 < eps) :
    impulseFromRest .up (dip eps h) = ⟨1 + eps, 6 + 2 * eps⟩ := by
  have h₁ : -eps - (5 : ℚ) ≤ 0 := by linarith
  have h₂ : 0 ≤ 6 - ((5 : ℚ) - eps) + eps := by linarith
  simp [dip, leg, Seg.ofBounds, impulseFromRest, impulseZero, readSamples,
    ImpulseLeg.speedAlong, segSlope, orientValue, DirectedEndpoints.fromSeg]
  constructor
  · ring
  · rw [max_eq_right h₁, max_eq_left h₂]
    ring

/-- 三段路径任意逼近零回吐时，和合并成一段相比，两项读数都保持统一正间隔。 -/
theorem readings_uniform_gap_across_merge (eps : ℚ) (h : 0 < eps) (small : eps ≤ 1 / 10) :
    let smallDip := impulseFromRest .up (dip eps h)
    let merged := impulseFromRest .up (single (leg 0 3 (by decide) 0 6))
    9 / 10 ≤ merged.terminalSpeed - smallDip.terminalSpeed ∧
      4 ≤ smallDip.positiveVariation - merged.positiveVariation := by
  have hm : impulseFromRest .up (single (leg 0 3 (by decide) 0 6)) = ⟨2, 2⟩ := by decide +kernel
  dsimp only
  rw [readings_dip_formula eps h, hm]
  constructor <;> dsimp <;> linarith

/-! ## A、B、C、G：合法窗上的口径分离 -/

def threeLegs (x y z : ImpulseLeg)
    (h : [x, y, z].IsChain ImpulseLeg.followedBy) : ImpulseWindow := ⟨x, [y, z], h⟩

/-- A：复核折点，前驱采用所报告的速度。段内端点差判后段较弱，带前驱端点差却判后段较强。 -/
theorem caseA_predecessor_reverses_comparison :
    let b := threeLegs (leg 2 10 (by decide) 100 108) (leg 10 16 (by decide) 108 105)
      (leg 16 24 (by decide) 105 121) (by decide +kernel)
    let c := threeLegs (leg 45 57 (by decide) 110 116) (leg 57 63 (by decide) 116 114)
      (leg 63 78 (by decide) 114 123) (by decide +kernel)
    let pb := leg 0 2 (by decide) 101 100
    let pc := leg 40 45 (by decide) 120 110
    [impulseIn .endpointDiff .up b, impulseIn .endpointDiff .up c,
      impulsePre .endpointDiff .up pb b (by decide +kernel),
      impulsePre .endpointDiff .up pc c (by decide +kernel)] = [1, 1 / 10, 5 / 2, 13 / 5] := by
  decide +kernel

/-- B：两条上行腿都更慢的后窗，段内端点差却比前窗大；静止起算的端点差反向。 -/
theorem caseB_slow_acceleration_reverses_comparison :
    let b := threeLegs (leg 0 1 (by decide) 0 3) (leg 1 2 (by decide) 3 2)
      (leg 2 6 (by decide) 2 6) (by decide +kernel)
    let c := threeLegs (leg 7 9 (by decide) 5 6) (leg 9 10 (by decide) 6 (11 / 2))
      (leg 10 12 (by decide) (11 / 2) (71 / 10)) (by decide +kernel)
    [impulseIn .endpointDiff .up b, impulseIn .endpointDiff .up c,
      impulseZero .endpointDiff .up 0 b, impulseZero .endpointDiff .up 0 c] =
      [-2, 3 / 10, 1, 4 / 5] := by
  decide +kernel

/-- C：六格涨三十的单腿被窗内读数读成零；从静止起算则保留速度五。 -/
theorem caseC_single_leg_masks_speed :
    let b := single (leg 1 7 (by decide) 0 30)
    let c := threeLegs (leg 8 10 (by decide) 29 30) (leg 10 11 (by decide) 30 (59 / 2))
      (leg 11 13 (by decide) (59 / 2) (307 / 10)) (by decide +kernel)
    [impulseIn .endpointDiff .up b, impulseIn .endpointDiff .up c,
      impulseZero .endpointDiff .up 0 b, impulseZero .endpointDiff .up 0 c] =
      [0, 1 / 10, 5, 3 / 5] := by
  decide +kernel

/-- G：同一逐格折线，后窗末腿钝化，窗内端点差降低，但位移、均速及标准红柱和都上升。 -/
theorem caseG_last_leg_slows_but_red_area_rises :
    let b := threeLegs (leg 1 2 (by decide) (199 / 2) 101) (leg 2 3 (by decide) 101 (201 / 2))
      (leg 3 4 (by decide) (201 / 2) 102) (by decide +kernel)
    let c := threeLegs (leg 5 7 (by decide) (203 / 2) (215 / 2))
      (leg 7 8 (by decide) (215 / 2) 107) (leg 8 9 (by decide) 107 (1073 / 10)) (by decide +kernel)
    let qs : List ℚ := [100, 199 / 2, 101, 201 / 2, 102, 203 / 2, 209 / 2, 215 / 2, 107, 1073 / 10]
    let bars := fun t => (Chan.Proxy.macdSeq (Chan.Proxy.MacdParams.firstValue 12 26 9 (by decide))
      (qs.getD · 0) t).hist
    [impulseIn .endpointDiff .up b, impulseIn .endpointDiff .up c] = [0, -27 / 10] ∧
    (102 : ℚ) - 199 / 2 < 1073 / 10 - 203 / 2 ∧
    ((102 : ℚ) - 199 / 2) / 3 < (1073 / 10 - 203 / 2) / 4 ∧
    Chan.Proxy.posSum bars 1 4 < Chan.Proxy.posSum bars 5 9 := by
  dsimp only
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel

/-- 同一上行结构、同一历时，端价及基速分别相加；跨越增量的零界时正变差不相加。 -/
theorem fixed_shape_positive_variation_not_additive :
    [impulseZero .posVar .up 2 (single (leg 0 1 (by decide) 0 1)),
      impulseZero .posVar .up 2 (single (leg 0 1 (by decide) 0 3)),
      impulseZero .posVar .up 4 (single (leg 0 1 (by decide) 0 4))] = [0, 1, 0] := by
  decide +kernel

/-- 实际段速度峰可以为负；从静止起算的正变差此时等于包含零样本的峰。 -/
theorem negative_single_peak_not_equal_positive_variation :
    let l := leg 0 1 (by decide) 1 0
    l.speedAlong .up = -1 ∧ impulseFromRest .up (single l) = ⟨-1, 0⟩ := by
  decide +kernel

end ChanTest.StructImpulseWitnesses
