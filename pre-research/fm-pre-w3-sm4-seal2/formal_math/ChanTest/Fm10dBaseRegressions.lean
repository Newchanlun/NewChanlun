module

public import Chan.Defs.Base.Instance

/-!
# 票 #2321 历史回归原件 `Fm10dRegression.lean` 全量入库（Refs #2557）

本模块将 Mac 本机留存的历史回归原件
`Fm10dRegression.lean`（599 行，sha256 `a29a2ad8b66dfc8c09cb2ced0c0282bf17cdbec009be705ffa30d4a618393a31`）
中的全部 92 条断言（原 9 条具名 `theorem` 与 83 条匿名 `example`）拆为两模块入库（作者记录单文件核检在 `--as=64GiB --nproc=1024` 下创建线程失败，退出 134；拆分后的两模块通过）：
本模块收录前 46 条（W1 至 W16、`badRewind` 与 `tieDrop` 基础段），后 46 条见 `ChanTest.Fm10dBaseRegressionsB`，
逐条保留原断言内容并添加文档串，便于内核验证与逐条公理核查。
本模块记录主干现行定义在具体输入上的取值，以及各声明显式量化的性质。具体见证的结论限于列出的输入和条件。
-/

@[expose] public section

namespace ChanTest.Fm10dBaseRegressions

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base


def bar (lo hi : Int) : Bar Int :=
  ⟨min lo hi, max lo hi, (min_le_left _ _).trans (le_max_left _ _)⟩

def bars (xs : List (Int × Int)) : List (Bar Int) := xs.map fun (lo, hi) => bar lo hi

def indexed {P : Type} [LinearOrder P] (xs : List (Bar P)) : List (MergedBar P) :=
  xs.zipIdx.map fun (b,i) => .singleton b i

def up : InitIncludePolicy := ⟨.up⟩
def down : InitIncludePolicy := ⟨.down⟩

def mirrorBar (b : Bar Int) : Bar (OrderDual Int) := ⟨b.hi, b.lo, b.ordered⟩

structure BarKey where
  lo : Int
  hi : Int
  source : Nat × Nat
  count : Nat
  extrema : Nat × Nat
  deriving DecidableEq

def barKeys {P : Type} [LinearOrder P] (price : P → Int) (xs : List (MergedBar P)) :
    List BarKey :=
  xs.map fun b => ⟨price b.range.lo, price b.range.hi, (b.source.first,b.source.last),
    b.rawCount, (b.lowAt,b.highAt)⟩

def mirrorBarsOK (policy : InitIncludePolicy) (xs : List (Bar Int)) : Bool :=
  decide (barKeys OrderDual.ofDual (klineNormalize ⟨policy.initial.flip⟩ (xs.map mirrorBar)) =
    (barKeys id (klineNormalize policy xs)).map fun k =>
      ⟨k.hi,k.lo,k.source,k.count,k.extrema.swap⟩)

def w1 := bars [(10,20),(12,18),(11,19)]
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 39 行，见证 W1）。核验 klineNormalize 在初始向上与向下策略下对 w1 输出的区间、来源跨度、原始根数与极值下标。 -/
theorem w1_klineNormalize_barKeys : barKeys id (klineNormalize up w1) = [⟨12,20,(0,1),2,(1,0)⟩,⟨11,19,(2,2),1,(2,2)⟩] ∧
    barKeys id (klineNormalize down w1) = [⟨10,18,(0,1),2,(0,1)⟩,⟨11,19,(2,2),1,(2,2)⟩] := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 41 行，见证 W1）。核验 klineNormalize 在上下两种初始策略下的输出均满足 IsInclusionFree。 -/
theorem w1_klineNormalize_inclusionFree : IsInclusionFree (klineNormalize up w1) ∧ IsInclusionFree (klineNormalize down w1) := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 42 行，见证 W1 扩展）。核验四根连续包含序列向上合并为单根 [12, 20]，来源跨度 (0, 3)、原始根数 4、极值下标 (2, 0)。 -/
theorem w1_klineNormalize_equal_cascade : barKeys id (klineNormalize up (bars [(10,20),(10,20),(12,19),(12,20)])) =
    [⟨12,20,(0,3),4,(2,0)⟩] := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 44 行，见证 W1 镜像）。核验 w1 与四根包含序列在序对偶与翻转初始方向下的镜像一致性。 -/
theorem w1_klineNormalize_mirror_ok : mirrorBarsOK up w1 && mirrorBarsOK down w1 &&
    mirrorBarsOK up (bars [(10,20),(10,20),(12,19),(12,20)]) = true := by decide +kernel

def flat := bar 0 10
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 48 行，见证 W2）。核验 classifyTriple 对全等三根、其镜像及混合包含三根均返回 none。 -/
theorem w2_classifyTriple_none_cases : classifyTriple flat flat flat = none ∧
    classifyTriple (mirrorBar flat) (mirrorBar flat) (mirrorBar flat) = none ∧
    classifyTriple (bar 0 5) (bar 2 10) (bar 3 8) = none := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 51 行，见证 W2 对偶）。核验严格上升三根返回 some .rising，其序对偶返回 some .falling。 -/
theorem w2_classifyTriple_rising_falling_dual : classifyTriple (bar 0 2) (bar 1 3) (bar 2 4) = some .rising ∧
    classifyTriple (mirrorBar (bar 0 2)) (mirrorBar (bar 1 3)) (mirrorBar (bar 2 4)) = some .falling := by decide +kernel

def w3 := bars [(2,12),(0,10),(3,13),(1,11)]

def fractalKeys {P : Type} [LinearOrder P] (xs : List (LocalFractal P)) :=
  xs.map fun f => (f.kind, f.center, f.extreme, f.extremeAt, fractalEdge f)

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 59 行，见证 W3）。核验 w3 及其镜像经 scanLocalFractals 扫出的底顶分型键与极值。 -/
theorem w3_scanLocalFractals_and_mirror : fractalKeys (scanLocalFractals (indexed w3)) = [(.bottom,1,0,1,13),(.top,2,13,2,0)] ∧
    fractalKeys (scanLocalFractals (indexed (w3.map mirrorBar))) = [(.top,1,OrderDual.toDual (0 : Int),1,OrderDual.toDual (13 : Int)),
      (.bottom,2,OrderDual.toDual (13 : Int),2,OrderDual.toDual (0 : Int))] := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 62 行，见证 W3）。核验最小间隔规则 ⟨0, 0, false⟩ 在共根分型 w3 上输出空笔表。 -/
theorem w3_parsePens_zero_rule_empty : (parsePens ⟨0,0,false⟩ (indexed w3)).isEmpty = true := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 63 行，见证 W3）。核验 RetainedFractal 结构不变量排斥前驱起点 0 与当前起点 1 相邻共根。 -/
theorem w3_retainedFractal_shared_bar_false (r : RetainedFractal Int) (a : LocalFractal Int)
    (h : r.previous = some a) (ha : a.first = 0) (hb : r.pivot.first = 1) : False := by
  have h₁ := (r.separated a (by simp [h])).2
  omega

def w4 := indexed (bars [(2,5),(0,3),(1,6),(7,10),(9,13),(8,12)])
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 69 行，见证 W4）。核验默认 disjointFractalPenRule 最小原始跨度为 3、在 w4 上得 0 笔，修饰 ⟨3, 0, false⟩ 得 1 笔。 -/
theorem w4_disjointFractalPenRule_counts : (disjointFractalPenRule).minRawSpan = 3 ∧
    (parsePens disjointFractalPenRule w4).length = 0 ∧
    (parsePens (disjointFractalPenRule ⟨3,0,false⟩) w4).length = 1 := by decide +kernel

def w5a := indexed (bars [(12,22),(10,20),(11,21),(4,14),(8,18),(14,24),(12,22)])
def rejectsPair {P : Type} [LinearOrder P] (xs : List (MergedBar P)) (i j : Nat) : Bool :=
  let fs := scanLocalFractals xs
  match fs.find? (·.center == i), fs.find? (·.center == j) with
  | some a, some b => !decide (ValidPenPair oldPenRule xs a b)
  | _, _ => false

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 80 行，见证 W5a）。核验 oldPenRule 拒绝 w5a 中中心 1 到 5 的中途下破候选对。 -/
theorem w5a_rejects_midway_break : rejectsPair w5a 1 5 = true := by decide +kernel
def singleFractal {P : Type} [LinearOrder P] (i : Nat) (l m r : Bar P) :
    Option (LocalFractal P) :=
  (scanFractalsFrom i [.singleton l i, .singleton m (i+1), .singleton r (i+2)]).head?

def rejectsW5b {P : Type} [LinearOrder P] (f : Bar Int → Bar P) : Bool :=
  match singleFractal 0 (f (bar 12 22)) (f (bar 10 20)) (f (bar 12 22)),
      singleFractal 4 (f (bar 8 28)) (f (bar 10 30)) (f (bar 8 28)) with
  | some a, some b => !decide (ValidPenPair oldPenRule [] a b)
  | _, _ => false

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 91 行，见证 W5b）。W5b 旧真值在融合时已变，此处断言主干现行取值：空包络下原序与镜像均被 oldPenRule 拒绝。 -/
theorem w5b_empty_envelope_rejects_both_sides : rejectsW5b id = true ∧ rejectsW5b mirrorBar = true := by decide +kernel

def w6a := bars [(0,5),(2,10),(1,8)]
def w6b := bars [(4,6),(0,2),(3,5),(6,8),(9,11),(12,14),(10,12),(8,10),
  (6,8),(4,6),(8,10),(12,14),(16,18),(20,22),(18,20)]
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 96 行，见证 W6a）。核验 ValidPenDecomp oldPenRule 拒绝含局部分型的 w6a 上的空链。 -/
theorem w6a_rejects_empty_decomp : ¬ ValidPenDecomp oldPenRule (indexed w6a) [] := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 97 行，见证 W6b）。核验 ValidPenDecomp oldPenRule 拒绝 w6b 上跳过中间两点的链 [1, 13]。 -/
theorem w6b_rejects_skipped_interior : ¬ ValidPenDecomp oldPenRule (indexed w6b)
    ((scanLocalFractals (indexed w6b)).filter (fun f => f.center == 1 || f.center == 13)) := by decide +kernel

def w7a := bars [(2,12),(0,10),(1,11),(2,12),(1,11),(0,10),(1,11),(2,12),(3,13),(4,14),(3,13)]
def w7b := bars [(18,19),(19,20),(16,18),(14,16),(12,14),(10,12),(15,18),(23,25),
  (20,22),(17,19),(14,16),(12,13),(14,15)]
def w7c := bars [(2,4),(0,2),(8,10),(13,15),(11,13),(9,11),(7,9),(5,7),(9,11),
  (12,14),(15,17),(18,20),(16,18)]

def penKeys {P : Type} [LinearOrder P] (ps : List (Pen P)) :=
  ps.map fun p => (p.dir,p.range.lo,p.range.hi,p.source.first,p.source.last)

def pend (xs : List (Bar Int)) (tie : PenTiePolicy := .preferEarlier) :=
  penKeys (parsePens oldPenRule (indexed xs) tie)

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 112 行，见证 W7a）。核验 oldPenRule 在 w7a 上默认取早得 [(.up, 0, 14, 1, 9)]，取晚得 [(.up, 0, 14, 5, 9)]。 -/
theorem w7a_parsePens_tie_break : pend w7a = [(.up,0,14,1,9)] ∧ pend w7a .preferLater = [(.up,0,14,5,9)] := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 113 行，见证 W7b）。核验 oldPenRule 在 w7b 上回溯后得 [(.down, 12, 25, 7, 11)]。 -/
theorem w7b_parsePens_backtrack : pend w7b = [(.down,12,25,7,11)] := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 114 行，见证 W7c）。核验 oldPenRule 在 w7c 上默认输出 [(.up, 0, 20, 1, 11)]。 -/
theorem w7c_parsePens_default_output : pend w7c = [(.up,0,20,1,11)] := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 115 行，见证 W7c）。核验 w7c 去掉中心 1 后的另一条候选链也满足 ValidPenDecomp oldPenRule。 -/
theorem w7c_alternate_chain_valid : ValidPenDecomp oldPenRule (indexed w7c)
    ((scanLocalFractals (indexed w7c)).filter (fun f => f.center != 1)) := by decide +kernel

def retained {P : Type} [LinearOrder P] (ps : List (Pen P)) : List (LocalFractal P) :=
  match ps with
  | [] => []
  | a :: _ => a.start.pivot :: ps.map fun p => p.stop.pivot

def parsedValid {P : Type} [LinearOrder P] (r : PenRule) (tie : PenTiePolicy) (xs : List (Bar P)) : Bool :=
  let ms := indexed xs
  let pivots := penPivots r ms tie
  let out := parsePens r ms tie
  decide (ValidPenDecomp r ms pivots) &&
    (if pivots.length < 2 then out.isEmpty else decide (retained out = pivots))

def pivotKeys {P : Type} [LinearOrder P] (price : P → Int) (xs : List (LocalFractal P)) :=
  xs.map fun f => (f.kind, f.center, price f.extreme, f.extremeAt)

def flipKind : FractalKind → FractalKind
  | .top => .bottom
  | .bottom => .top

def dualPenOK (r : PenRule) (tie : PenTiePolicy) (xs : List (Bar Int)) : Bool :=
  let ms := indexed xs
  let mirror := indexed (xs.map mirrorBar)
  let ps := parsePens r ms tie
  let ds := parsePens r mirror tie
  decide (pivotKeys OrderDual.ofDual (penPivots r mirror tie) =
    (pivotKeys id (penPivots r ms tie)).map (fun (k, i, p, j) => (flipKind k, i, p, j))) &&
  decide (penKeys ds = (penKeys ps).map (fun (d,lo,hi,i,j) => (d.flip,hi,lo,i,j))) &&
    parsedValid r tie xs && parsedValid r tie (xs.map mirrorBar)

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 147 行，见证 W3 至 W7c 镜像）。核验 w3、w6a、w6b、w7a、w7b、w7c 在取早及 w7a/b/c 在取晚下的成笔与镜像合法性。 -/
theorem w3_to_w7c_dualPenOK : [w3,w6a,w6b,w7a,w7b,w7c].all (dualPenOK oldPenRule .preferEarlier) = true ∧
    [w7a,w7b,w7c].all (dualPenOK oldPenRule .preferLater) = true := by decide +kernel

def w8a := bars [(0,10),(2,12)]
def w8b := bars [(2,12),(0,10),(3,13),(1,11),(4,14),(6,16)]
def w8Pending := bars [(3,13),(0,10),(5,15),(1,11),(3,13),(4,14)]
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 153 行，见证 W8a/W8b/W8Pending）。核验 penOnlineState oldPenRule 在 w8a、w8b、w8Pending 及其镜像上的取值。 -/
theorem w8a_w8b_w8Pending_onlineState : penOnlineState oldPenRule (indexed w8a) = none ∧
    penOnlineState oldPenRule (indexed w8b) = some ⟨.up,.extending⟩ ∧
    penOnlineState oldPenRule (indexed w8Pending) = some ⟨.up,.forming⟩ ∧
    penOnlineState oldPenRule (indexed (w8b.map mirrorBar)) = some ⟨.down,.extending⟩ ∧
    penOnlineState oldPenRule (indexed (w8Pending.map mirrorBar)) = some ⟨.down,.forming⟩ := by decide +kernel

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 159 行，见证 W8 编码）。核验 PenOnlineState.code 在 w8b 上为 some (1, 1)，在 w8Pending 镜像上为 some (-1, 0)。 -/
theorem w8_onlineState_code_values : (penOnlineState oldPenRule (indexed w8b)).map PenOnlineState.code = some (1,1) ∧
    (penOnlineState oldPenRule (indexed (w8Pending.map mirrorBar))).map PenOnlineState.code =
      some (-1,0) := by decide +kernel

def zigPivots {P : Type} [LinearOrder P] (f : Bar Int → Bar P) (ps : List Int) (dir : Dir) :=
  ps.zipIdx.filterMap fun (q,i) =>
    let wing := if (i % 2 == 0) == (dir == .up) then q+1 else q-1
    singleFractal (4*i) (f (bar wing wing)) (f (bar q q)) (f (bar wing wing))

def zigPens {P : Type} [LinearOrder P] (f : Bar Int → Bar P) (ps : List Int) (d : Dir := .up) :=
  match zigPivots f ps d with
  | [] => []
  | a :: as => connectPivots ⟨a,none,by simp⟩ as

def segCases (xs : AltSeq Int) := xs.items.map fun s => (s.dir,s.range.lo,s.range.hi)
def strict : SegRuleConfig := .main
def relaxed : SegRuleConfig := ⟨.anyThreePens,.eachTurningPoint⟩

def w9 : List Int := [0,10,5,20,10,18,12]
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 178 行，见证 W9）。核验 w9 在 .main 与 ⟨.anyThreePens, .eachTurningPoint⟩ 两种配置下的划段区间投影。 -/
theorem w9_parseSegments_strict_vs_relaxed : segCases (parseSegments strict (zigPens id w9) 0) = [(.up,0,20)] ∧
    segCases (parseSegments relaxed (zigPens id w9) 0) = [(.up,0,20),(.down,10,20)] := by decide +kernel

def w9Pivot : List Int := [0,30,4,16,1,20,6,15,5]
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 182 行，见证 W9Pivot）。核验 w9Pivot 在 .main 得 2 段、两种 .extremeVertex 配置各得 1 段。 -/
theorem w9Pivot_parseSegments_configs : (parseSegments strict (zigPens id w9Pivot) 0).items.length = 2 ∧
    (parseSegments ⟨.thirdPenBreaksFirst,.extremeVertex⟩ (zigPens id w9Pivot) 0).items.length = 1 ∧
    (parseSegments ⟨.anyThreePens,.extremeVertex⟩ (zigPens id w9Pivot) 0).items.length = 1 := by decide +kernel

def one (n : Nat) : Span := ⟨n,n,Nat.le_refl _⟩
def w10 {P : Type} [LinearOrder P] (f : Bar Int → Bar P) : List (FeatureElem P) :=
  [⟨f (bar 10 20),one 1⟩,⟨f (bar 5 15),one 3⟩,⟨f (bar 12 14),one 5⟩]
def featKeys {P : Type} [LinearOrder P] (fs : List (FeatureElem P)) :=
  fs.map fun e => (e.range.lo,e.range.hi,e.penSpan.first,e.penSpan.last)

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 192 行，见证 W10）。核验 stdFeatureSeq 在 w10 的级联消包含、序对偶镜像及带分界 boundary = some 3 的分段标准化。 -/
theorem w10_stdFeatureSeq_dual_and_boundary : featKeys (stdFeatureSeq .up (w10 id)) = [(12,20,1,5)] ∧
    featKeys (stdFeatureSeq .down (w10 mirrorBar)) = [(OrderDual.toDual (20 : Int),OrderDual.toDual (12 : Int),1,5)] ∧
    featKeys (stdFeatureSeq .up (w10 id) (some 3)) = [(10,20,1,1),(12,15,3,5)] := by decide +kernel

def w11 : List Int := [10,20,0,10]
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 197 行，见证 W11）。核验 w11 产 3 笔且 segmentOfPens 拒绝构段（返回 none）。 -/
theorem w11_segmentOfPens_rejects_three_pens : (zigPens id w11).length = 3 ∧
    (segmentOfPens 0 none (zigPens id w11)).isNone = true := by decide +kernel
def w12a : List Int := [10,20,5,15,2]
def w12b : List Int := [0,15,10,30,20,30,19,25,21,28]
def w12c : List Int := [0,20,10,15,5,14,12,18,10,13,8]
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 202 行，见证 W12a/b/c）。核验 w12a（起点 0 与 1）、w12b、w12c 在主配置 .main 下的划段投影。 -/
theorem w12_parseSegments_main_cases : segCases (parseSegments strict (zigPens id w12a) 0) = [(.up,5,20)] ∧
    segCases (parseSegments strict (zigPens id w12a) 1) = [(.down,2,20)] ∧
    segCases (parseSegments strict (zigPens id w12b) 0) = [(.up,0,30)] ∧
    segCases (parseSegments strict (zigPens id w12c) 0) = [(.up,0,20)] := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 206 行，见证 W12a）。核验 segmentTrace .main 在 w12a 上经 standardizeSegment 映射为 [(5, 20)]。 -/
theorem w12a_standardizeSegment : ((segmentTrace strict (zigPens id w12a) 0).map standardizeSegment) = [(5,20)] := by decide +kernel

def segDualOK (cfg : SegRuleConfig) (ps : List Int) : Bool :=
  decide ((parseSegments cfg (zigPens mirrorBar ps) 0).items =
    ((parseSegments cfg (zigPens id ps) 0).items.map dualSeg))

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 212 行，见证 W9 至 W12c 镜像）。核验六组线段样本在三种配置下均满足序对偶镜像等变。 -/
theorem w9_to_w12c_segDualOK : [w9,w9Pivot,w11,w12a,w12b,w12c].all (segDualOK strict) = true ∧
    [w9,w9Pivot,w11,w12a,w12b,w12c].all (segDualOK relaxed) = true ∧
    [w9,w9Pivot,w11,w12a,w12b,w12c].all (segDualOK ⟨.anyThreePens,.extremeVertex⟩) = true := by decide +kernel

def rawZig (xs : List Int) : List (Bar Int) :=
  match xs, xs.getLast? with
  | a :: rest, some z =>
    let left := a*4+1
    let mid := (xs.zip rest).flatMap fun (x,y) =>
      [4*x,3*x+y,2*x+2*y,x+3*y]
    let right := if xs.length % 2 == 1 then z*4+1 else z*4-1
    (left :: (mid ++ [4*z,right])).map fun x => bar x x
  | _, _ => []

-- 回溯不只撤掉末两端：12 无法包住后面的 9，须一直退回首底 0。
def multiRewind := ([1,0,6,12,18,25,22,19,16,12,14,16,18,20,17,14,11,9,17,27,24] :
    List Int).map fun x => bar x x
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 229 行，多步回溯）。核验 multiRewind 前 19 根成 4 笔、全列回退至首底 0 得单笔 (.up, 0, 27, 1, 19) 且满足对偶检查。 -/
theorem multiRewind_pen_backtrack : (pend (multiRewind.take 19)).length = 4 ∧
    pend multiRewind = [(.up,0,27,1,19)] ∧
    dualPenOK oldPenRule .preferEarlier multiRewind = true := by decide +kernel

def acceptsEdge {P : Type} [LinearOrder P] (xs : List (Bar P)) (i j : Nat) : Bool :=
  let ms := indexed xs
  let ps := scanLocalFractals ms
  match ps.find? (·.center == i), ps.find? (·.center == j) with
  | some a, some b => decide (ValidPenPair oldPenRule ms a b)
  | _, _ => false

-- 时间反演只约束成笔关系；选择路径仍由从左至右的 U-1 规定。
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 241 行，时间反演成笔边）。核验 w7c 在正序、反序、反序镜像上中心 1 到 11 均成合法笔对，w5a 反序仍拒绝 1 到 5。 -/
theorem w7c_w5a_time_reversal_edges : acceptsEdge w7c 1 11 = true ∧ acceptsEdge w7c.reverse 1 11 = true ∧
    acceptsEdge (w7c.reverse.map mirrorBar) 1 11 = true ∧
    rejectsPair (indexed ((w5a.map MergedBar.range).reverse)) 1 5 = true := by decide +kernel

def w13 := rawZig w9
def segBase {P : Type} [LinearOrder P] (policy : InitIncludePolicy) (cfg : SegRuleConfig) (x : List (Bar P)) :=
  ((segmentBase policy (cfg := cfg)).build x).seq
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 248 行，见证 W13）。核验 rawZig w9 经 segmentBase 在主配置与宽松配置下的端到端输出及镜像等变。 -/
theorem w13_segmentBase_w9_end_to_end : segCases (((segmentBase up).build w13).seq) = [(.up,0,80)] ∧
    segCases (segBase up relaxed w13) = [(.up,0,80),(.down,40,80)] ∧
    (segBase down relaxed (w13.map mirrorBar)).items = (segBase up relaxed w13).items.map dualSeg := by decide +kernel
-- W13：W12a 也从原始点价 K 线端到端重放，保留调用者指定的原起点。
def w13BreakStart :=
  ([11,10,12,14,17,20,16,12,8,5,7,9,12,15,12,9,5,2,3] : List Int).map fun x => bar x x
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 254 行，见证 W13 起点保持）。核验 w13BreakStart 经 segmentBase .main 输出 [(.up, 5, 20)] 及镜像等变。 -/
theorem w13_segmentBase_w12a_end_to_end : segCases (segBase up strict w13BreakStart) = [(.up,5,20)] ∧
    (segBase down strict (w13BreakStart.map mirrorBar)).items =
      (segBase up strict w13BreakStart).items.map dualSeg := by decide +kernel

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 258 行，基底级别序）。核验 BaseLevel.atMost (tag := .segments) ⟨1⟩ ⟨2⟩ = true。 -/
theorem baseLevel_atMost_segments : BaseLevel.atMost (tag := .segments) ⟨1⟩ ⟨2⟩ = true := by decide +kernel

def w14 := bars [(10,20),(12,18),(11,19),(12,20),(11,19),(12,20)]
def w15 := bars [(10,20),(10,25),(10,18)]
def direct {P : Type} [LinearOrder P] (p : InitIncludePolicy) (x : List (Bar P)) :=
  ((fractalDirectBase p).build x).seq
def overlapK {P : Type} [LinearOrder P] (p : InitIncludePolicy) (x : List (Bar P)) :=
  ((klineOverlapBase p).build x).seq
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 266 行，见证 W14）。核验 fractalDirectBase 在 w14 上向上/向下初始策略的段输出与镜像等变。 -/
theorem w14_fractalDirectBase_policies_and_dual : segCases (direct up w14) = [(.up,11,20),(.down,11,20)] ∧
    segCases (direct down w14) = [(.down,11,20)] ∧
    (direct down (w14.map mirrorBar)).items = (direct up w14).items.map dualSeg := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 269 行，见证 W15）。核验 klineOverlapBase 在 w15 上两种初始策略均为空，并在 w14 上满足镜像等变。 -/
theorem w15_klineOverlapBase_empty_and_w14_dual : (overlapK up w15).items.isEmpty = true ∧ (overlapK down w15).items.isEmpty = true ∧
    (overlapK down (w14.map mirrorBar)).items = (overlapK up w14).items.map dualSeg := by decide +kernel

def tickRuns {P : Type} [LinearOrder P]
    (xs : { ts : List (Tick P) // ts.IsChain (fun a b => a.time < b.time) }) :=
  (tickBase.build xs).seq.items

def w16a : List (Tick Int) := [⟨0,10⟩,⟨1,10⟩,⟨2,15⟩]
def w16b : List (Tick Int) := [⟨0,10⟩,⟨1,15⟩,⟨2,15⟩,⟨3,12⟩]
def w16dual : List (Tick (OrderDual Int)) := w16b.map fun t => ⟨t.time,OrderDual.toDual t.price⟩
def spanKeys (xs : List (Seg Int)) := xs.map fun a => (a.source.first,a.source.last)
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 280 行，见证 W16a/W16b）。核验 tickBase 在 w16a、w16b 上的来源跨度与序对偶镜像等变。 -/
theorem w16_tickBase_spans_and_dual : spanKeys (tickRuns ⟨w16a,by decide⟩) = [(0,2)] ∧
    spanKeys (tickRuns ⟨w16b,by decide⟩) = [(0,2),(2,3)] ∧
    tickRuns ⟨w16dual,by decide⟩ = (tickRuns ⟨w16b,by decide⟩).map dualSeg := by decide +kernel

def points (xs : List Int) : List (Bar Int) := xs.map fun x => bar x x
def penRuns := [oldPenRule, newPenRule].flatMap fun r =>
  [PenTiePolicy.preferEarlier, .preferLater].map (r, ·)

def keysFor (r : PenRule) (tie : PenTiePolicy) (xs : List (Bar Int)) :=
  penKeys (parsePens r (indexed xs) tie)

def badRewind := points [29,30,24,18,13,8,10,12,14,15,12,9,7,5,12,20,18,15,12,10,11]
def badRewindWithB0 := points [1,0,7,14,22] ++ badRewind

def badRewindKeys : List (Dir × Int × Int × Nat × Nat) :=
  [(.down,8,30,1,5),(.up,8,15,5,9),(.down,5,15,9,13)]
def shiftPenKeys (offset : Nat) (ks : List (Dir × Int × Int × Nat × Nat)) :=
  ks.map fun (d, lo, hi, i, j) => (d, lo, hi, i + offset, j + offset)
def badRewindWithB0Keys := (.up,0,30,1,6) :: shiftPenKeys 5 badRewindKeys

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 300 行，R2/R3 badRewind 成笔）。核验新老笔与双破平四组合在 badRewind 前 15 根及全列上均得 badRewindKeys。 -/
theorem badRewind_pens_all_runs : penRuns.all (fun (r, tie) =>
    decide (keysFor r tie (badRewind.take 15) = badRewindKeys) &&
    decide (keysFor r tie badRewind = badRewindKeys)) = true := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 303 行，R2/R3 badRewindWithB0 成笔）。核验四组合在带前缀 B0 的 badRewindWithB0 前 20 根及全列上均得 badRewindWithB0Keys。 -/
theorem badRewindWithB0_pens_all_runs : penRuns.all (fun (r, tie) =>
    decide (keysFor r tie (badRewindWithB0.take 20) = badRewindWithB0Keys) &&
    decide (keysFor r tie badRewindWithB0 = badRewindWithB0Keys)) = true := by decide +kernel

def baseDownOK (r : PenRule) (xs : List (Bar Int)) (start : Nat := 0) : Bool :=
  let original := ((segmentBase up r start).build xs).seq
  let mirrored := ((segmentBase down r start).build (xs.map mirrorBar)).seq
  decide (segCases original = [(.down,5,30)]) &&
    decide (mirrored.items = original.items.map dualSeg)

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 313 行，badRewind 划段）。核验新老笔在 badRewind 与 badRewindWithB0 的截断及全列上经 segmentBase 均得单下行段及镜像等变。 -/
theorem badRewind_segmentBase_all_rules : [oldPenRule,newPenRule].all (fun r =>
    baseDownOK r (badRewind.take 15) && baseDownOK r badRewind &&
    baseDownOK r (badRewindWithB0.take 20) 1 && baseDownOK r badRewindWithB0 1) = true := by decide +kernel

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 317 行）。核验四组合在 badRewind 前 15 根上满足 dualPenOK。 -/
theorem badRewind_take15_dualPenOK : penRuns.all (fun (r, tie) => dualPenOK r tie (badRewind.take 15)) = true := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 318 行）。核验四组合在 badRewind 全列上满足 dualPenOK。 -/
theorem badRewind_full_dualPenOK : penRuns.all (fun (r, tie) => dualPenOK r tie badRewind) = true := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 319 行）。核验四组合在 badRewindWithB0 前 20 根上满足 dualPenOK。 -/
theorem badRewindWithB0_take20_dualPenOK : penRuns.all (fun (r, tie) => dualPenOK r tie (badRewindWithB0.take 20)) = true := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 320 行）。核验四组合在 badRewindWithB0 全列上满足 dualPenOK。 -/
theorem badRewindWithB0_full_dualPenOK : penRuns.all (fun (r, tie) => dualPenOK r tie badRewindWithB0) = true := by decide +kernel

def tieDropEarlier := points [2,0,10,20,10,0,4,8,12,15,13]
def tieDropLater := points [2,0,5,10,5,0,8,15,12]
def tieDropEarlierOscillates := tieDropEarlier ++ points [10,6,2,5,9,13,17,14,10,6,2,6,10,14,18,15]

/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 326 行，R-8 tieDrop）。核验四组合在 tieDropEarlier 得 [(.up, 0, 15, 5, 9)]、在 tieDropLater 得 [(.up, 0, 15, 1, 7)]。 -/
theorem tieDrop_earlier_and_later_pens : penRuns.all (fun (r, tie) =>
    decide (keysFor r tie tieDropEarlier = [(.up,0,15,5,9)]) &&
    decide (keysFor r tie tieDropLater = [(.up,0,15,1,7)])) = true := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 329 行）。核验四组合在 tieDropEarlier 上满足 dualPenOK。 -/
theorem tieDropEarlier_dualPenOK : penRuns.all (fun (r, tie) => dualPenOK r tie tieDropEarlier) = true := by decide +kernel
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 330 行）。核验四组合在 tieDropLater 上满足 dualPenOK。 -/
theorem tieDropLater_dualPenOK : penRuns.all (fun (r, tie) => dualPenOK r tie tieDropLater) = true := by decide +kernel


end ChanTest.Fm10dBaseRegressions
