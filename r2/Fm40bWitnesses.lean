module

public import Fm40bStmts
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

/-! ## 三难的反侧见证：所有数值均由受锁读数求得 -/

open Chan.Proofs.StructImpulseBasics

/-- 速度为 -1、2 的两段：两类窗内读数都是 3，两个单段的读数均为零。 -/
theorem inside_cut_fails_both :
    [ReadingKind.endpointDiff, .posVar].map (fun k =>
      (impulseIn k .up wBC, impulseIn k .up (single legB) + impulseIn k .up (single legC))) =
      [(3,0),(3,0)] := by decide +kernel

/-- 逐单段从零取端点差再相加：切分前后相等，单段 C 取 2。 -/
theorem summed_singles_separate :
    [sumSingles .up 9 wBC, sumSingles .up 5 (single legB), sumSingles .up (-1) (single legC),
      impulseZero .endpointDiff .up 0 (single legB) + impulseZero .endpointDiff .up 0 (single legC)]
      = [1,-1,2,1] := by decide +kernel

/-- 同一单段 C：两个真实相邻前驱给出不同值，以本段首速起算则为零。 -/
theorem incoming_separates_scopes :
    let p := leg 1 2 (by decide) 7 4
    [ReadingKind.endpointDiff, .posVar].map (fun k =>
      [impulsePre k .up legB (single legC) (by decide +kernel),
       impulsePre k .up p (single legC) (by decide +kernel),
       impulseZero k .up (legC.speedAlong .up) (single legC),
       impulseZero k .up 0 (single legC)]) = [[3,5,0,2],[3,5,0,2]] := by decide +kernel

/-- 同一零基速重置并非传入前窗末速，两类读数在同一切口都失去可加性。 -/
theorem fixed_rest_fails_both :
    [ReadingKind.endpointDiff, .posVar].map (fun k =>
      [impulseZero k .up 0 wBC, impulseZero k .up 0 (single legB),
       impulseZero k .up 0 (single legC), impulsePre k .up legB (single legC) (by decide +kernel)])
      = [[2,-1,2,3],[3,0,2,3]] := by decide +kernel

/-- 零基速作单段检查点时，扣除各单段贡献的函数仍可加且会读窗外。 -/
theorem compensated_zero_separates :
    let F := compensated .up (fun _ => 0)
    [F 0 (single legC), F (-1) (single legC), F 5 wBC, F 5 (single legB)] =
      [0,1,-4,-5] := by decide +kernel

/-- 裸速度列 [-1,2] 非降且峰为正，但从静止出发的正变差为 3。 -/
theorem raw_unimodal_positive_peak_is_insufficient :
    speeds .up wBC = [-1,2] ∧ (impulseFromRest .up wBC).positiveVariation = 3 := by decide +kernel

/-- 独立核验同号分片：两个实际窗各有一升一降，两个非零权重，合成正变差为 5。 -/
theorem common_branch_nontrivial :
    let x := leg 1 2 (by decide) 0 2
    let y := leg 2 3 (by decide) 2 1
    let z := leg 1 2 (by decide) 0 3
    let t := leg 2 3 (by decide) 3 1
    let m := leg 1 2 (by decide) 0 5
    let n := leg 2 3 (by decide) 5 2
    let a : ImpulseWindow := ⟨x,[y],by decide +kernel⟩
    let b : ImpulseWindow := ⟨z,[t],by decide +kernel⟩
    let c : ImpulseWindow := ⟨m,[n],by decide +kernel⟩
    WindowPriceMix 1 1 c a b ∧
    [speedIncrements 0 (speeds .up a),speedIncrements 0 (speeds .up b),
      speedIncrements 0 (speeds .up c)] = [[2,-3],[3,-5],[5,-8]] ∧
      [impulseZero .posVar .up 0 a, impulseZero .posVar .up 0 b, impulseZero .posVar .up 0 c] =
        [2,3,5] := by
  dsimp only [WindowPriceMix, LegPriceMix]
  decide +kernel

/-- 原参数判例的闭实例；两个全称式的原证明在配套脚本中按原签名机检。 -/
theorem dip_formula_closed :
    impulseFromRest .up (dip (1 / 100) (by decide +kernel)) = ⟨101 / 100, 301 / 50⟩ ∧
      impulseFromRest .up (dip 2 (by decide)) = ⟨3,10⟩ := by decide +kernel

theorem uniform_gap_closed :
    let x := impulseFromRest .up (dip (1 / 10) (by decide +kernel))
    let y := impulseFromRest .up (single (leg 0 3 (by decide) 0 6))
    y.terminalSpeed - x.terminalSpeed = 9 / 10 ∧
      4 ≤ x.positiveVariation - y.positiveVariation := by decide +kernel

end ChanTest.StructImpulseWitnesses

namespace Chan.Proofs.StructImpulseBasics
open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Dynamics ChanTest.StructImpulseWitnesses

/-- B 的补充路径。所有结构段与红柱读取同一价格列；八项依次是两窗的窗内端点差、
    前驱端点差、均速与末价，另存两窗的红柱正和。 -/
def caseBPathReadings : List ℚ × ℚ × ℚ :=
  let qs : List ℚ := [1/2,0,3,2,3,4,5,6,6,6,6,6,11/2,5,11/2,6,11/2,63/10,71/10]
  let price := fun (i : Nat) => qs.getD i 0
  let b := threeLegs (leg 1 2 (by decide) (price 1) (price 2)) (leg 2 3 (by decide) (price 2) (price 3)) (leg 3 7 (by decide) (price 3) (price 7)) (by decide +kernel)
  let c := threeLegs (leg 13 15 (by decide) (price 13) (price 15)) (leg 15 16 (by decide) (price 15) (price 16)) (leg 16 18 (by decide) (price 16) (price 18)) (by decide +kernel)
  let pb := (leg 0 1 (by decide) (price 0) (price 1))
  let pc := (leg 11 13 (by decide) (price 11) (price 13))
  let bars := fun t => (Chan.Proxy.macdSeq (Chan.Proxy.MacdParams.firstValue 12 26 9 (by decide)) price t).hist
  ([impulseIn .endpointDiff .up b, impulseIn .endpointDiff .up c,
    impulsePre .endpointDiff .up pb b (by decide +kernel), impulsePre .endpointDiff .up pc c (by decide +kernel),
    (price 7 - price 1) / 6, (price 18 - price 13) / 5,
    price 7, price 18], Chan.Proxy.posSum bars 1 7, Chan.Proxy.posSum bars 13 18)

/-- C 的补充路径。所有结构段与红柱读取同一价格列；八项依次是两窗的窗内端点差、
    前驱端点差、均速与末价，另存两窗的红柱正和。 -/
def caseCPathReadings : List ℚ × ℚ × ℚ :=
  let qs : List ℚ := [1/2,0,5,10,15,20,25,30,30,30,30,30,29,59/2,30,59/2,301/10,307/10]
  let price := fun (i : Nat) => qs.getD i 0
  let b := single (leg 1 7 (by decide) (price 1) (price 7))
  let c := threeLegs (leg 12 14 (by decide) (price 12) (price 14)) (leg 14 15 (by decide) (price 14) (price 15)) (leg 15 17 (by decide) (price 15) (price 17)) (by decide +kernel)
  let pb := (leg 0 1 (by decide) (price 0) (price 1))
  let pc := (leg 11 12 (by decide) (price 11) (price 12))
  let bars := fun t => (Chan.Proxy.macdSeq (Chan.Proxy.MacdParams.firstValue 12 26 9 (by decide)) price t).hist
  ([impulseIn .endpointDiff .up b, impulseIn .endpointDiff .up c,
    impulsePre .endpointDiff .up pb b (by decide +kernel), impulsePre .endpointDiff .up pc c (by decide +kernel),
    (price 7 - price 1) / 6, (price 17 - price 12) / 5,
    price 7, price 17], Chan.Proxy.posSum bars 1 7, Chan.Proxy.posSum bars 12 17)

end Chan.Proofs.StructImpulseBasics

namespace ChanTest.StructImpulseWitnesses
open Chan.Proofs.StructImpulseBasics

theorem caseB_original_comparators :
    caseBPathReadings.1 = [-2,3/10,3/2,13/10,1,21/50,6,71/10] ∧
      0 < caseBPathReadings.2.2 ∧ caseBPathReadings.2.2 < caseBPathReadings.2.1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem caseC_original_comparators :
    caseCPathReadings.1 = [0,1/10,11/2,8/5,5,17/50,30,307/10] ∧
      0 < caseCPathReadings.2.2 ∧ caseCPathReadings.2.2 < caseCPathReadings.2.1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end ChanTest.StructImpulseWitnesses
