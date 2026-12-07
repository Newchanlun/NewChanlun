module

public import ChanTest.Fm10dBaseRegressions

/-!
# 票 #2321 历史回归原件 `Fm10dRegression.lean` 全量入库（下篇，Refs #2557）

本模块接续 `ChanTest.Fm10dBaseRegressions`，收录 Mac 本机历史回归原件
`Fm10dRegression.lean`（599 行，sha256 `a29a2ad8b66dfc8c09cb2ced0c0282bf17cdbec009be705ffa30d4a618393a31`）
的后 46 条断言（第 47 至 92 条，含震荡延拓、`interiorTie`、`saturatePivots` 隔离修补、R3/B-1-R2 等值帧不弹出、
9 条 `fable_*` 具名定理、`f1` 至 `f10` 边界锁与 `w8Touch`）。与上篇合计完整覆盖全部 92 条断言。
-/

@[expose] public section

namespace ChanTest.Fm10dBaseRegressionsB

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base ChanTest.Fm10dBaseRegressions

-- 两轮后仍保留最先成的笔，并逐次确认其余四笔。
def oscillationKeys : List (Dir × Int × Int × Nat × Nat) :=
  [(.up,0,15,5,9),(.down,2,15,9,13),(.up,2,17,13,17),(.down,2,17,17,21),(.up,2,18,21,25)]
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 335 行，震荡延拓）。四组规则与破平组合在 `tieDropEarlierOscillates` 前 15、19、23、27 根上，`keysFor` 分别等于 `oscillationKeys` 的前 2、3、4、5 项。 -/
theorem tieDropEarlierOscillates_prefix_stability : penRuns.all (fun (r, tie) =>
    [15,19,23,27].all (fun n =>
      decide (keysFor r tie (tieDropEarlierOscillates.take n) =
        oscillationKeys.take ((n - 11) / 4 + 1)))) = true := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 339 行）。核验四组合在 tieDropEarlierOscillates 全列上满足 dualPenOK。 -/
theorem tieDropEarlierOscillates_dualPenOK : penRuns.all (fun (r, tie) => dualPenOK r tie tieDropEarlierOscillates) = true := by decide +kernel

-- 两个底均可接同一前顶（中心 1）与后顶（中心 13）。
def interiorTie := points [17,18,13,9,5,0,3,6,3,0,4,8,12,15,13]
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 343 行，内部等值底）。核验 interiorTie 中中心 1 到 5/9 及 5/9 到 13 四条边均合法。 -/
theorem interiorTie_valid_edges : acceptsEdge interiorTie 1 5 = true ∧ acceptsEdge interiorTie 1 9 = true ∧
    acceptsEdge interiorTie 5 13 = true ∧ acceptsEdge interiorTie 9 13 = true := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 345 行）。核验 oldPenRule 在 interiorTie 上取早选中心 5、取晚选中心 9。 -/
theorem interiorTie_oldPen_tie_break : pend interiorTie .preferEarlier = [(.down,0,18,1,5),(.up,0,15,5,13)] ∧
    pend interiorTie .preferLater = [(.down,0,18,1,9),(.up,0,15,9,13)] := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 347 行）。核验四组合在 interiorTie 上满足 dualPenOK。 -/
theorem interiorTie_dualPenOK : penRuns.all (fun (r, tie) => dualPenOK r tie interiorTie) = true := by decide +kernel

-- 删去较强历史顶，只剩不可直连的异性首帧，仍不能清掉旧栈。
def loneAnchor := badRewind.drop 4
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 351 行，孤立锚点）。核验四组合在删去前 4 根后的 loneAnchor 上稳定成两笔且满足 dualPenOK。 -/
theorem loneAnchor_pens_and_dual : penRuns.all (fun (r, tie) =>
    decide (keysFor r tie loneAnchor = [(.up,8,15,1,5),(.down,5,15,5,9)]) &&
    dualPenOK r tie loneAnchor) = true := by decide +kernel

-- 隔离饱和阶段：故意只交入旧实现会留下的那个不可连底。
def repairsEqualEndpoint {P : Type} [LinearOrder P]
    (r : PenRule) (tie : PenTiePolicy) (xs : List (Bar P)) (stuck : Nat) (expected : List Nat) : Bool :=
  let ms := indexed xs
  let allPivots := scanLocalFractals ms
  let edge := fun a b => decide (ValidPenPair r ms a b)
  let start := allPivots.filter (·.center == stuck)
  let result := penPivots.saturatePivots tie edge allPivots (2 * allPivots.length ^ 2 + 1) start
  decide (result.map LocalFractal.center = expected) && decide (ValidPenDecomp r ms result)

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 365 行，隔离饱和修补）。核验 saturatePivots 从单孤点 [1] 出发在 tieDropEarlier 及其镜像上修补至 [5, 9] 并满足 ValidPenDecomp。 -/
theorem saturatePivots_repairs_tieDropEarlier : penRuns.all (fun (r, tie) =>
    repairsEqualEndpoint r tie tieDropEarlier 1 [5,9] &&
    repairsEqualEndpoint r tie (tieDropEarlier.map mirrorBar) 1 [5,9]) = true := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 368 行，隔离饱和修补）。核验 saturatePivots 从单孤点 [5] 出发在 tieDropLater 及其镜像上修补至 [1, 7] 并满足 ValidPenDecomp。 -/
theorem saturatePivots_repairs_tieDropLater : penRuns.all (fun (r, tie) =>
    repairsEqualEndpoint r tie tieDropLater 5 [1,7] &&
    repairsEqualEndpoint r tie (tieDropLater.map mirrorBar) 5 [1,7]) = true := by decide +kernel

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 372 行）。核验 segmentBase up 在 badRewind 与其前 15 根上输出相等且异于空输入输出。 -/
theorem badRewind_segmentBase_eq_take15 : (segmentBase up).build badRewind = (segmentBase up).build (badRewind.take 15) ∧
    (segmentBase up).build badRewind ≠ (segmentBase up).build [] := by decide +kernel

def onlineMirrored (r : PenRule) (tie : PenTiePolicy) (xs : List (Bar Int))
    (d : Dir) (phase : PenPhase) : Bool :=
  decide (penOnlineState r (indexed xs) tie = some ⟨d,phase⟩) &&
    decide (penOnlineState r (indexed (xs.map mirrorBar)) tie = some ⟨d.flip,phase⟩)

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 380 行）。核验四组合在 badRewind 上在线状态为 .up/.forming 且镜像对称。 -/
theorem badRewind_onlineMirrored : penRuns.all (fun (r, tie) => onlineMirrored r tie badRewind .up .forming) = true := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 381 行）。核验四组合在 tieDropEarlier、tieDropLater、tieDropEarlierOscillates 上在线状态均为 .down/.extending 且镜像对称。 -/
theorem tieDrop_family_onlineMirrored : penRuns.all (fun (r, tie) => [tieDropEarlier,tieDropLater,tieDropEarlierOscillates].all
    (fun xs => onlineMirrored r tie xs .down .extending)) = true := by decide +kernel

-- 补齐 R1 中与成笔相关的镜像，含无笔与单端点。
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 385 行，R1 镜像补全）。核验四组合在 w4、w5a、w8a、w8b、w8Pending 上均满足 dualPenOK。 -/
theorem w4_to_w8Pending_all_runs_dualPenOK : penRuns.all (fun (r, tie) =>
    [w4.map MergedBar.range,w5a.map MergedBar.range,w8a,w8b,w8Pending].all
      (dualPenOK r tie)) = true := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 388 行，R1 镜像补全）。核验四组合在 w7b 与 multiRewind 上均满足 dualPenOK。 -/
theorem w7b_multiRewind_all_runs_dualPenOK : penRuns.all (fun (r, tie) =>
    [w7b,multiRewind].all (dualPenOK r tie)) = true := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 390 行）。核验 w8a 镜像在 penOnlineState oldPenRule 下返回 none。 -/
theorem w8a_mirror_onlineState_none : (penOnlineState oldPenRule (indexed (w8a.map mirrorBar))).isNone = true := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 391 行）。核验 newPenRule 在 interiorTie 上取早选中心 5、取晚选中心 9。 -/
theorem interiorTie_newPen_tie_break : keysFor newPenRule .preferEarlier interiorTie =
      [(.down,0,18,1,5),(.up,0,15,5,13)] ∧
    keysFor newPenRule .preferLater interiorTie =
      [(.down,0,18,1,9),(.up,0,15,9,13)] := by decide +kernel

-- R3 / B-1-R2：等值历史帧既不能弹出，也不能在连边失败后穿透。
def equalRewindDestroy := points [5,0,6,12,16,20,10,0,4,8,12,15,13]
def badRewindEq := points [19,20,17,14,11,8,10,12,14,15,12,9,7,5,12,20,18,15,12,10,11]
def badRewindEqWithB0 := points [1,0,5,10,15] ++ badRewindEq
def equalPassThroughWithB4 := points
  [1,0,4,8,12,15,14,13,11,10,12,15,18,20,16,12,8,5,9,13,16,18,14,10,7,4,12,20,18,15,12,10,11]

def badRewindEqKeys : List (Dir × Int × Int × Nat × Nat) :=
  [(.down,8,20,1,5),(.up,8,15,5,9),(.down,5,15,9,13)]
def equalPassThroughKeys : List (Dir × Int × Int × Nat × Nat) :=
  [(.up,0,15,1,5),(.down,10,15,5,9),(.up,10,20,9,13),
   (.down,5,20,13,17),(.up,5,18,17,21),(.down,4,18,21,25)]

def rewindPensOK (r : PenRule) (tie : PenTiePolicy) (xs : List (Bar Int))
    (expected : List (Dir × Int × Int × Nat × Nat)) : Bool :=
  decide (keysFor r tie xs = expected) && dualPenOK r tie xs

-- segmentBase 的公开接口用默认破平；另验两种破平的成笔链送入同一划段器。
def rewindSegmentsOK (r : PenRule) (tie : PenTiePolicy) (xs : List (Bar Int))
    (start : Nat) (expected : List (Dir × Int × Int)) : Bool :=
  let original := ((segmentBase up r (start := start)).build xs).seq
  let mirror := xs.map mirrorBar
  let mirrored := ((segmentBase down r (start := start)).build mirror).seq
  decide (segCases original = expected) &&
    decide (mirrored.items = original.items.map dualSeg) &&
    decide ((parseSegments strict (parsePens r (indexed xs) tie) start).items = original.items) &&
    decide ((parseSegments strict (parsePens r (indexed mirror) tie) start).items = mirrored.items)

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 424 行，R3/B-1-R2 等值帧不弹出）。核验四组合在 equalRewindDestroy 前 7、9 根及全列上均稳定得单笔 [(.up, 0, 20, 1, 5)] 且满足对偶检查。 -/
theorem equalRewindDestroy_pens_all_runs : penRuns.all (fun (r, tie) =>
    [equalRewindDestroy.take 7, equalRewindDestroy.take 9, equalRewindDestroy].all (fun xs =>
      rewindPensOK r tie xs [(.up,0,20,1,5)])) = true := by decide +kernel

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 428 行，R3/B-1-R2）。核验四组合在 badRewindEq 前 15、17 根及全列上成笔与划段稳定且满足对偶检查。 -/
theorem badRewindEq_pens_and_segments : penRuns.all (fun (r, tie) =>
    [badRewindEq.take 15, badRewindEq.take 17, badRewindEq].all (fun xs =>
      rewindPensOK r tie xs badRewindEqKeys &&
        rewindSegmentsOK r tie xs 0 [(.down,5,20)])) = true := by decide +kernel

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 433 行，R3/B-1-R2）。核验四组合在 badRewindEqWithB0 前 20、22 根及全列上成笔与划段稳定且满足对偶检查。 -/
theorem badRewindEqWithB0_pens_and_segments : penRuns.all (fun (r, tie) =>
    [badRewindEqWithB0.take 20, badRewindEqWithB0.take 22, badRewindEqWithB0].all (fun xs =>
      rewindPensOK r tie xs ((.up,0,20,1,6) :: shiftPenKeys 5 badRewindEqKeys) &&
        rewindSegmentsOK r tie xs 1 [(.down,5,20)])) = true := by decide +kernel

def endsNoGapThenOpen {P : Type} [LinearOrder P] (r : PenRule) (tie : PenTiePolicy)
    (xs : List (Bar P)) : Bool :=
  let trace := segmentTrace strict (parsePens r (indexed xs) tie) 0
  decide (trace.map Segment.endedBy = [some .noGap, none])

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 443 行，R3/B-1-R2 等值不穿透）。核验四组合在 equalPassThroughWithB4 前 27、29 根及全列上成笔、划段及无缺口终结轨迹均稳定且镜像对称。 -/
theorem equalPassThroughWithB4_pens_segments_and_trace : penRuns.all (fun (r, tie) =>
    [equalPassThroughWithB4.take 27, equalPassThroughWithB4.take 29, equalPassThroughWithB4].all
      (fun xs => rewindPensOK r tie xs equalPassThroughKeys &&
        rewindSegmentsOK r tie xs 0 [(.up,0,20),(.down,4,20)] &&
        endsNoGapThenOpen r tie xs && endsNoGapThenOpen r tie (xs.map mirrorBar))) = true := by
  decide +kernel

-- 第 27 根仍顺向延伸；第 28 根起的等值顶至第 29 根才确认为局部分型。
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 451 行）。核验四组合在 equalPassThroughWithB4 前 27 根上在线状态为 .up/.extending 且镜像对称。 -/
theorem equalPassThroughWithB4_take27_onlineMirrored : penRuns.all (fun (r, tie) =>
    onlineMirrored r tie (equalPassThroughWithB4.take 27) .up .extending) = true := by decide +kernel

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 454 行）。核验四组合在 equalPassThroughWithB4 前 29 根及全列上在线状态为 .up/.forming 且镜像对称。 -/
theorem equalPassThroughWithB4_take29_full_onlineMirrored : penRuns.all (fun (r, tie) =>
    [equalPassThroughWithB4.take 29, equalPassThroughWithB4].all
      (fun xs => onlineMirrored r tie xs .up .forming)) = true := by decide +kernel


-- R-8 使用原 R3 数据；下标从 0 开始，按中心位置从原候选图中取链。
def atCenters {P : Type} [LinearOrder P] (xs : List (Bar P)) (centers : List Nat) :=
  (scanLocalFractals (indexed xs)).filter (fun f => centers.contains f.center)

def decomp {P : Type} [LinearOrder P] (r : PenRule) (xs : List (Bar P)) (centers : List Nat) :=
  decide (ValidPenDecomp r (indexed xs) (atCenters xs centers))

def decompDual (r : PenRule) (xs : List (Bar Int)) (centers : List Nat) :=
  decomp r xs centers == decomp r (xs.map mirrorBar) centers

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 469 行，保留原名 `fable_tieDropEarlier`，R-8）。核验现行 ValidPenDecomp oldPenRule 拒绝 tieDropEarlier 的零笔孤点 [1]。 -/
theorem fable_tieDropEarlier :
    ¬ ValidPenDecomp oldPenRule (indexed tieDropEarlier) (atCenters tieDropEarlier [1]) := by
  decide +kernel

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 473 行，保留原名 `fable_tieDropLater`，R-8）。核验现行 ValidPenDecomp oldPenRule 拒绝 tieDropLater 的零笔孤点 [5]。 -/
theorem fable_tieDropLater :
    ¬ ValidPenDecomp oldPenRule (indexed tieDropLater) (atCenters tieDropLater [5]) := by
  decide +kernel

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 477 行，R-8）。核验四组合在 tieDropEarlier 与 tieDropLater 上拒绝孤点、实际输出合法且对偶一致。 -/
theorem fable_tieDrop_all_runs_and_dual : (atCenters tieDropEarlier [1]).map LocalFractal.center = [1] ∧
    (atCenters tieDropLater [5]).map LocalFractal.center = [5] ∧
    penRuns.all (fun (r, tie) =>
      !decomp r tieDropEarlier [1] && !decomp r tieDropLater [5] &&
      parsedValid r tie tieDropEarlier && parsedValid r tie tieDropLater &&
      decompDual r tieDropEarlier [1] && decompDual r tieDropLater [5]) = true := by decide +kernel

def z (ls : List Int) : List (Bar Int) := ls.map fun l => bar l (l + 3)

def f2 := z [55,56,55,54,53,16,17,18,19,32,31,30,29,8,48,47,46,45,24,25,26,27,40,39,38,37,24,25,26,27,40,39]
def f2History : List Nat := [1,5,9,13]
def f2Suffix : List Nat := [14,18,22,26,30]

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 490 行，保留原名 `fable_F2`，留待项 R-2）。核验现行 ValidPenDecomp oldPenRule 拒绝 f2 的后缀候选链 [14, 18, 22, 26, 30]。 -/
theorem fable_F2 :
    ¬ ValidPenDecomp oldPenRule (indexed f2) (atCenters f2 f2Suffix) := by decide +kernel

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 493 行，留待项 R-2）。核验 f2 后缀链虽通过饱和检查但被历史链压过，实际输出为 [1, 5, 9, 13] 共 3 笔且对偶一致。 -/
theorem fable_F2_saturated_but_dominated_and_history : (atCenters f2 f2Suffix).map LocalFractal.center = f2Suffix ∧
    acceptsEdge f2 1 13 = true ∧
    penChoicesSaturated oldPenRule (indexed f2) (scanLocalFractals (indexed f2))
      none (atCenters f2 f2Suffix) = true ∧
    decomp oldPenRule f2 f2History = true ∧
    (penPivots oldPenRule (indexed f2)).map LocalFractal.center = f2History ∧
    (parsePens oldPenRule (indexed f2)).length = 3 ∧
    parsedValid oldPenRule .preferEarlier f2 = true ∧
    decompDual oldPenRule f2 f2History = true ∧ decompDual oldPenRule f2 f2Suffix = true := by decide +kernel

def w8c := bars [(0,10),(2,12),(1,11),(3,13)]
def w8d := bars [(5,15),(4,14),(3,13),(2,12),(1,11),(0,10),(1,11),(2,12),(3,13),
  (4,14),(6,16),(5,15),(7,17),(8,18),(9,19)]
def online (xs : List (Bar Int)) := penOnlineState oldPenRule (indexed xs)

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 508 行，保留原名 `fable_W8c`，见证 W8c）。核验 penOnlineState oldPenRule 在 w8c 上为 some ⟨.up, .extending⟩。 -/
theorem fable_W8c : online w8c = some ⟨.up,.extending⟩ := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 509 行，见证 W8d）。核验 penOnlineState oldPenRule 在 w8d 前 11 根上为 some ⟨.up, .extending⟩。 -/
theorem w8d_take11_online : online (w8d.take 11) = some ⟨.up,.extending⟩ := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 510 行，见证 W8d）。核验 penOnlineState oldPenRule 在 w8d 前 12 根上为 some ⟨.down, .extending⟩。 -/
theorem w8d_take12_online : online (w8d.take 12) = some ⟨.down,.extending⟩ := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 511 行，保留原名 `fable_W8d_13`，见证 W8d）。核验 penOnlineState oldPenRule 在 w8d 前 13 根上为 some ⟨.up, .extending⟩。 -/
theorem fable_W8d_13 : online (w8d.take 13) = some ⟨.up,.extending⟩ := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 512 行，保留原名 `fable_W8d_14`，见证 W8d）。核验 penOnlineState oldPenRule 在 w8d 前 14 根上为 some ⟨.up, .extending⟩。 -/
theorem fable_W8d_14 : online (w8d.take 14) = some ⟨.up,.extending⟩ := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 513 行，保留原名 `fable_W8d_15`，见证 W8d）。核验 penOnlineState oldPenRule 在 w8d 前 15 根上为 some ⟨.up, .extending⟩。 -/
theorem fable_W8d_15 : online (w8d.take 15) = some ⟨.up,.extending⟩ := by decide +kernel

def w8Equal := bars [(2,12),(0,10),(3,13),(1,11),(3,13)]
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 516 行，见证 W8Equal）。核验 penOnlineState oldPenRule 在 w8Equal 上为 some ⟨.up, .forming⟩。 -/
theorem w8Equal_online : online w8Equal = some ⟨.up,.forming⟩ := by decide +kernel

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 518 行）。核验四组合在 w8c、w8d 各截断及 w8Equal 上的在线状态均满足镜像对称。 -/
theorem w8_extended_family_onlineMirrored : penRuns.all (fun (r, tie) =>
    onlineMirrored r tie w8c .up .extending &&
    onlineMirrored r tie (w8d.take 11) .up .extending &&
    onlineMirrored r tie (w8d.take 12) .down .extending &&
    [13,14,15].all (fun n => onlineMirrored r tie (w8d.take n) .up .extending) &&
    onlineMirrored r tie w8Equal .up .forming) = true := by decide +kernel

def f4 := z [1,0,8,0,1,8,0,1,2,3,8,7]
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 526 行，留待项 R-4 见证 F4）。核验 oldPenRule 在 f4 上取早得 1 笔、取晚得 2 笔且两者均满足 dualPenOK。 -/
theorem f4_tie_changes_pen_count : pend f4 = [(.up,0,11,1,5)] ∧
    pend f4 .preferLater = [(.down,0,11,2,6),(.up,0,11,6,10)] ∧
    dualPenOK oldPenRule .preferEarlier f4 = true ∧
    dualPenOK oldPenRule .preferLater f4 = true := by decide +kernel

def f7 := z [39,40,39,38,37,0,1,16,15,0,1]
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 532 行，见证 F7）。核验 oldPenRule 在 f7 前 7 根上取早与取晚均得 [(.down, 0, 43, 1, 5)]。 -/
theorem f7_take7_tie_agrees : pend (f7.take 7) = [(.down,0,43,1,5)] ∧
    pend (f7.take 7) .preferLater = [(.down,0,43,1,5)] := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 534 行，见证 F7）。核验 oldPenRule 在 f7 全列上取早得 [(.down, 0, 43, 1, 5)]、取晚得 [(.down, 0, 43, 1, 9)]。 -/
theorem f7_full_tie_diverges : pend f7 = [(.down,0,43,1,5)] ∧
    pend f7 .preferLater = [(.down,0,43,1,9)] := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 536 行，见证 F7 镜像）。核验 oldPenRule 在 f7 上取早与取晚均满足 dualPenOK。 -/
theorem f7_dualPenOK : dualPenOK oldPenRule .preferEarlier f7 = true ∧
    dualPenOK oldPenRule .preferLater f7 = true := by decide +kernel

def f6 := z [1,0,1,2,3,8,7,6,5,0,16,15]
def explicitDecomps : List (List (Bar Int) × List Nat) :=
  [(f6,[1,5,9]),(f6,[1,10]),(w7a,[1,9]),(w7a,[5,9]),(w7b,[1,5]),(w7b,[7,11]),
   (w7c,[1,11]),(w7c,[3,7,11])]
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 543 行，见证 F6/W7/W6）。核验 f6、w7a、w7b、w7c 的八组显式候选链均合法且对偶一致，w6a 空链与 w6b 跳点链均被拒且对偶一致。 -/
theorem explicitDecomps_valid_and_invalid_with_dual : explicitDecomps.all (fun (xs, cs) =>
    decide ((atCenters xs cs).map LocalFractal.center = cs) &&
    decomp oldPenRule xs cs && decompDual oldPenRule xs cs) = true ∧
    [(w6a,[]),(w6b,[1,13])].all (fun (xs, cs) =>
      !decomp oldPenRule xs cs && decompDual oldPenRule xs cs) = true := by decide +kernel

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 549 行，保留原名 `fable_rangeStep`）。核验单边等值包含对 rangeStep [10, 20] [10, 25] 返回 none。 -/
theorem fable_rangeStep : rangeStep (bar 10 20) (bar 10 25) = none := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 550 行）。核验 rangeStep 在反向单边等值、全等、外包上均返回 none，在严格升/降上分别返回 some .up 与 some .down。 -/
theorem rangeStep_all_orientations : rangeStep (bar 10 25) (bar 10 20) = none ∧
    rangeStep (bar 10 20) (bar 10 20) = none ∧
    rangeStep (bar 10 20) (bar 9 25) = none ∧
    rangeStep (bar 10 20) (bar 11 21) = some .up ∧
    rangeStep (bar 11 21) (bar 10 20) = some .down := by decide +kernel

def w15x := bars [(10,20),(10,18),(10,19),(10,17),(10,18)]
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 557 行，见证 W15 与 W15x）。核验 klineOverlapBase 在 w15 与 w15x 及其镜像、双初始方向下均输出空段列。 -/
theorem w15_w15x_klineOverlapBase_empty_all : [w15,w15x].all (fun xs =>
    (overlapK up xs).items.isEmpty && (overlapK down xs).items.isEmpty &&
    (overlapK down (xs.map mirrorBar)).items.isEmpty &&
    (overlapK up (xs.map mirrorBar)).items.isEmpty) = true := by decide +kernel

-- 同时锁住裁定中描述的首尾滞留、首极性与“不能再强”的边界。
def f1 := z [1,0,48,47,46,45,8,9,10,11,40,39,38,37,16,17,18,19,32,31]
def f3a := z [17,16,17,18,19,32,31,30,29,8,48,47,46,45,24,25]
def f3b := z [39,40,39,38,37] ++ f3a.drop 1
def f5 := z [17,16,17,18,19,32,31,8,9,10,11,16,15,14,13,0,1,24,23,22,21,8,9]
def f9 := z [1,0,16,0,1,2,3,8,0,1]
def f10 := z [17,16,17,18,19,24,23,22,21,16,17,18,19,32,0,1,56,0,1,8,7,6,5,0,1,32,31]

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 570 行，见证 F1/F3a/F3b/F5/F9/F10）。核验首端滞留 f1、起点极性 f3a/f3b、f5、f9 与不相交开关 f10 的实际端点链、备选合法链与对偶一致性。 -/
theorem f1_f3_f5_f9_f10_boundary_locks : [(f1,[1]),(f3a,[1,5,9]),(f3b,[14,18]),(f5,[7,11,15]),(f9,[3,7])].all
    (fun (xs, cs) => decide ((penPivots oldPenRule (indexed xs)).map LocalFractal.center = cs) &&
      dualPenOK oldPenRule .preferEarlier xs) = true ∧
    decomp oldPenRule f1 [2,6,10,14,18] = true ∧
    decomp oldPenRule f3a [10,14] = true ∧
    (penPivots ⟨3,3,true⟩ (indexed f10)).map LocalFractal.center = [19,23] ∧
    dualPenOK ⟨3,3,true⟩ .preferEarlier f10 = true := by decide +kernel

def rejectedRewinds : List (List (Bar Int) × List Nat) :=
  [(badRewind,[15,19]),(badRewindWithB0,[20,24])]

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 581 行，保留原名 `fable_rewindStrictDominance`，R-8）。核验新老笔在 badRewind 与 badRewindWithB0 上均拒绝无严格更优前驱的截断后缀链且对偶一致。 -/
theorem fable_rewindStrictDominance : rejectedRewinds.all (fun (xs, cs) =>
    [oldPenRule,newPenRule].all (fun r => !decomp r xs cs && decompDual r xs cs)) = true := by
  decide +kernel

def allowedRewinds : List (List (Bar Int) × List Nat) :=
  [(equalRewindDestroy,[7,11]),(badRewindEq,[15,19]),(badRewindEqWithB0,[1,20,24])]

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 588 行，R-8）。核验等值端点的三组指定链在新老笔下均合法且对偶一致，而去掉首底 1 的 [20, 24] 在 badRewindEqWithB0 上仍被拒绝。 -/
theorem allowedRewinds_equal_endpoints_valid : allowedRewinds.all (fun (xs, cs) =>
    decide ((atCenters xs cs).map LocalFractal.center = cs) &&
    [oldPenRule,newPenRule].all (fun r => decomp r xs cs && decompDual r xs cs)) = true ∧
    [oldPenRule,newPenRule].all (fun r => !decomp r badRewindEqWithB0 [20,24] &&
      decompDual r badRewindEqWithB0 [20,24]) = true := by decide +kernel

-- 尾端极值被后续 K 线等值触及，不能翻转方向；与方向内等值不创新高分开锁定。
def w8Touch := bars [(0,10),(2,12),(1,11),(2,12)]
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 596 行，等值触及不翻转）。核验四组合在尾端极值被等值触及的 w8Touch 上在线状态为 .down/.forming 且镜像对称。 -/
theorem w8Touch_equal_touch_not_flip : penRuns.all (fun (r, tie) => onlineMirrored r tie w8Touch .down .forming) = true := by
  decide +kernel

end ChanTest.Fm10dBaseRegressionsB
