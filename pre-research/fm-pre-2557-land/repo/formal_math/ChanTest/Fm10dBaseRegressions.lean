module

public import Chan.Defs.Base.Instance

/-!
# 票 #2321 历史回归原件 `Fm10dRegression.lean` 全量入库（Refs #2557）

本模块将 Mac 本机留存的历史回归原件
`Fm10dRegression.lean`（599 行，sha256 `a29a2ad8b66dfc8c09cb2ced0c0282bf17cdbec009be705ffa30d4a618393a31`）
中的全部 92 条断言（原 9 条具名 `theorem` 与 83 条匿名 `example`）全部转为具名定理入库，
逐条保留原断言内容并添加文档串，便于内核验证与逐条公理核查。
所有断言均只陈述主干现行定义在对应输入上的取值。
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

-- 两轮后仍保留最先成的笔，并逐次确认其余四笔。
def oscillationKeys : List (Dir × Int × Int × Nat × Nat) :=
  [(.up,0,15,5,9),(.down,2,15,9,13),(.up,2,17,13,17),(.down,2,17,17,21),(.up,2,18,21,25)]
/-- 来源票 #2321（历史原件 Fm10dRegression.lean 第 335 行，震荡延拓）。核验四组合在 tieDropEarlierOscillates 前 15/19/23/27 根上逐次确认五笔。 -/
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

end ChanTest.Fm10dBaseRegressions
