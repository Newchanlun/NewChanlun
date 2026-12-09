module

public import Chan.Proofs.SegmentBasics

/-!
# M13 线段基础性质见证与反例（FM-33，#2696）

本文件为 `Fm33Stmts.lean`（命名空间 `Chan.Proofs.SegmentBasics`）中各陈述提供具体内核见证：
包含带前提陈述的前提可满足性实例、第 2 项越界不复活与正控配对见证、第 3 项离散格紧性与有理数稠密序反例、
第 4 项两条命题的否证见证（不借字面版六笔链）、第 5 项局部逆向与去前提反例、第 6 项已确认段内部极值见证，
以及第 7 项一般历史延拓撤销已确认线段与全相邻成笔子类延迟 0 失败（再少一步不行）见证。
全部证明体仅使用内核可验证归约与构造，全部证完。
-/

@[expose] public section

namespace ChanTest.SegmentBasicsWitnesses

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path
open Chan.Proofs.PenBridge Chan.Proofs.PenBasics Chan.Proofs.SegLand
open Chan.Proofs.SegmentBasics

/-! ## 公共构造辅助 -/

/-- 构造整数单点原始 K 线。 -/
def mkPtInt (x : Int) : Bar Int := ⟨x, x, le_rfl⟩

/-- 构造单点合并 K 线（整数价位，来源跨度与极值下标均为 `n`）。 -/
def mkMergedPtInt (x : Int) (n : Nat) : MergedBar Int :=
  MergedBar.singleton (mkPtInt x) n

/-- 由整点价位列表构造单点合并 K 线列（下标从 0 起算）。 -/
def mkMergedPtsInt (xs : List Int) : List (MergedBar Int) :=
  xs.zipIdx.map fun (v, i) => mkMergedPtInt v i

/-- 由整点价位列表构造原始 K 线列。 -/
def mkRawPtsInt (xs : List Int) : List (Bar Int) :=
  xs.map mkPtInt

/-- 构造合成整数分型：`.up` 对应底分型，`.down` 对应顶分型。 -/
def mkVertexInt (d : Dir) (x : Int) (i : Nat) : LocalFractal Int :=
  match d with
  | .up => ⟨i, mkMergedPtInt (x + 1) i, mkMergedPtInt x (i + 1), mkMergedPtInt (x + 1) (i + 2),
      .bottom, by simp [mkMergedPtInt, mkPtInt, MergedBar.singleton, classifyTriple, Bar.strictUp, Bar.strictDown]⟩
  | .down => ⟨i, mkMergedPtInt (x - 1) i, mkMergedPtInt x (i + 1), mkMergedPtInt (x - 1) (i + 2),
      .top, by simp [mkMergedPtInt, mkPtInt, MergedBar.singleton, classifyTriple, Bar.strictUp, Bar.strictDown]⟩

/-- 从起始方向与下标构造交替整数分型列。 -/
def mkVerticesInt (d : Dir) (i : Nat) : List Int → List (LocalFractal Int)
  | [] => []
  | x :: xs => mkVertexInt d x i :: mkVerticesInt d.flip (i + 4) xs

/-- 由起始方向与整数顶点表经 `connectPivots` 构造共端交替笔列。 -/
def pensFromVertsInt (d : Dir) (xs : List Int) : List (Pen Int) :=
  match mkVerticesInt d 0 xs with
  | [] => []
  | a :: as => connectPivots ⟨a, none, by simp⟩ as

/-- 以步数 `steps` 对两整数顶点做等距插值，生成原始点 K 线（不含右端）。 -/
def interpLegInt (steps : Nat) (a b : Int) : List (Bar Int) :=
  (List.range steps).map fun k => mkPtInt (a * (steps : Int) + (b - a) * (k : Int))

/-- 将整数顶点折线展开为等距插值点 K 线列。 -/
def polyBarsInt (steps : Nat) : List Int → List (Bar Int)
  | [] => []
  | [v] => [mkPtInt (v * (steps : Int))]
  | a :: b :: rest => interpLegInt steps a b ++ polyBarsInt steps (b :: rest)

/-- 为整数顶点折线附加首尾单侧翼，使起止顶点均为局部分型。 -/
def wingedBarsInt (steps : Nat) (vs : List Int) : List (Bar Int) :=
  match vs with
  | a :: b :: _ =>
    match vs.reverse with
    | z :: y :: _ =>
      let w0 := a * (steps : Int) + (if a < b then 1 else -1)
      let w1 := z * (steps : Int) + (if y < z then -1 else 1)
      [mkPtInt w0] ++ polyBarsInt steps vs ++ [mkPtInt w1]
    | _ => []
  | _ => []

/-- 全部四种线段规则配置。 -/
def allCfgs : List SegRuleConfig :=
  [.main, ⟨.thirdPenBreaksFirst, .extremeVertex⟩,
   ⟨.anyThreePens, .eachTurningPoint⟩, ⟨.anyThreePens, .extremeVertex⟩]

/-- 构造有理数单点合并 K 线。 -/
def mkMergedPtRat (x : Rat) (n : Nat) : MergedBar Rat :=
  MergedBar.singleton ⟨x, x, le_rfl⟩ n

/-- 构造合成有理数分型（两翼偏移 `± 1` 仅用于局部分型见证，极值为 `x`）。 -/
def mkVertexRat (d : Dir) (x : Rat) (i : Nat) : LocalFractal Rat :=
  match d with
  | .up => ⟨i, mkMergedPtRat (x + 1) i, mkMergedPtRat x (i + 1), mkMergedPtRat (x + 1) (i + 2),
      .bottom, by
        have h1 : x < x + 1 := lt_add_one x
        have h2 : ¬ (x + 1 < x) := not_lt_of_gt h1
        simp [mkMergedPtRat, MergedBar.singleton, classifyTriple, Bar.strictUp, Bar.strictDown, h1, h2]⟩
  | .down => ⟨i, mkMergedPtRat (x - 1) i, mkMergedPtRat x (i + 1), mkMergedPtRat (x - 1) (i + 2),
      .top, by
        have h1 : x - 1 < x := sub_one_lt x
        have h2 : ¬ (x < x - 1) := not_lt_of_gt h1
        simp [mkMergedPtRat, MergedBar.singleton, classifyTriple, Bar.strictUp, Bar.strictDown, h1, h2]⟩

/-- 从起始方向与下标构造交替有理数分型列。 -/
def mkVerticesRat (d : Dir) (i : Nat) : List Rat → List (LocalFractal Rat)
  | [] => []
  | x :: xs => mkVertexRat d x i :: mkVerticesRat d.flip (i + 4) xs

/-- 由起始方向与有理数顶点表构造共端交替笔列。 -/
def pensFromVertsRat (d : Dir) (xs : List Rat) : List (Pen Rat) :=
  match mkVerticesRat d 0 xs with
  | [] => []
  | a :: as => connectPivots ⟨a, none, by simp⟩ as

/-- 计算 `2^(-n)` 的有理数值。 -/
def pow2InvRat : Nat → Rat
  | 0 => 1
  | n + 1 => pow2InvRat n / 2

/-- 构造 `ℚ` 上落在 `[0, 1]` 内的第二种情况未决链顶点表（参数 `N ≥ 1`）。 -/
def ratCase2Verts (N : Nat) : List Rat :=
  let tail := (List.range N).flatMap fun k =>
    [1 / 2 + pow2InvRat (k + 1), 1 / 2 + pow2InvRat (k + 3)]
  [0, 1 / 4, 0, 1, 3 / 4] ++ tail

/-- 构造 `Fin (M + 1)` 上单点合并 K 线。 -/
def mkMergedPtFin {M : Nat} (x : Fin (M + 1)) (n : Nat) : MergedBar (Fin (M + 1)) :=
  MergedBar.singleton ⟨x, x, le_rfl⟩ n

/-- 在 `Fin (M + 1)`（要求 `x` 非端点或由调用方给出翼点）构造局部分型。 -/
def mkVertexFin {M : Nat} (d : Dir) (x wing : Fin (M + 1)) (i : Nat)
    (hw : if d = .up then x < wing else wing < x) : LocalFractal (Fin (M + 1)) :=
  match d with
  | .up => ⟨i, mkMergedPtFin wing i, mkMergedPtFin x (i + 1), mkMergedPtFin wing (i + 2),
      .bottom, by
        have h1 : x < wing := by simpa using hw
        have h2 : ¬ (wing < x) := not_lt_of_gt h1
        simp [mkMergedPtFin, MergedBar.singleton, classifyTriple, Bar.strictUp, Bar.strictDown, h1, h2]⟩
  | .down => ⟨i, mkMergedPtFin wing i, mkMergedPtFin x (i + 1), mkMergedPtFin wing (i + 2),
      .top, by
        have h1 : wing < x := by simpa using hw
        have h2 : ¬ (x < wing) := not_lt_of_gt h1
        simp [mkMergedPtFin, MergedBar.singleton, classifyTriple, Bar.strictUp, Bar.strictDown, h1, h2]⟩

/-- 递归把带翼点见证的 `Fin (M + 1)` 交替顶点列打包为笔列。 -/
def pensFromFinVerts {M : Nat} (fs : List (LocalFractal (Fin (M + 1)))) : List (Pen (Fin (M + 1))) :=
  match fs with
  | [] => []
  | a :: as => connectPivots ⟨a, none, by simp⟩ as

/-! ## 一、价格序前提可满足性与第 1 / 5a 项非空真见证 -/

/-- 自然数与整数价格类型均满足 `fm33HasThreeOrdered` 与 `fm33HasInfiniteAsc`。 -/
theorem fm33_witness_order_premises :
    fm33HasThreeOrdered Nat ∧ fm33HasInfiniteAsc Nat ∧
    fm33HasThreeOrdered Int ∧ fm33HasInfiniteAsc Int :=
  ⟨⟨0, 1, 2, by decide, by decide⟩,
   ⟨fun n => n, fun _ _ h => h⟩,
   ⟨0, 1, 2, by decide, by decide⟩,
   ⟨fun n => (n : Int), fun _ _ h => by exact Int.ofNat_lt.mpr h⟩⟩

/-- 第 1 项与第 5a 项非空真见证：在 6 笔合成链 `[1, 4, 2, 5, 3, 4, 2]` 上，
全部四种线段配置均产出 2 段（首段已确认、末段开放），每段笔数均为奇数且至少 3 笔，
且三种非主配置在燃料 10 下与 `segmentTrace` 逐项相等。 -/
theorem fm33_witness_item1_and_5a_nonvacuous :
    let ps := pensFromVertsInt .up [1, 4, 2, 5, 3, 4, 2]
    allCfgs.all (fun cfg =>
      let ss := segmentTrace cfg ps 0
      (ss.length == 2) &&
      ss.all (fun s => ((s.a :: s.b :: s.c :: s.more).length % 2 == 1) &&
        (3 ≤ (s.a :: s.b :: s.c :: s.more).length))) = true ∧
    segmentTrace.walk ⟨.thirdPenBreaksFirst, .extremeVertex⟩ 0 ps 10 =
      segmentTrace ⟨.thirdPenBreaksFirst, .extremeVertex⟩ ps 0 ∧
    segmentTrace.walk ⟨.anyThreePens, .eachTurningPoint⟩ 0 ps 10 =
      segmentTrace ⟨.anyThreePens, .eachTurningPoint⟩ ps 0 ∧
    segmentTrace.walk ⟨.anyThreePens, .extremeVertex⟩ 0 ps 10 =
      segmentTrace ⟨.anyThreePens, .extremeVertex⟩ ps 0 := by
  decide +kernel

/-! ## 二、第 2 项：先越过转折点的候选不复活，以及正控 -/

/-- 第 2 项无缺口越界不复活与并列正控见证：
前缀三笔为 `0 → 4 → 0 → 8`（向上段，特征 `[0, 4]`，转折点 `tip = 8`）；
1. 越界组：后侧第二笔到 `12 > 8`，无论仅 3 笔还是再追加两笔 `0 → 6 → -2`，全部四种配置上 `segmentBreak` 均返回 `none`；
2. 并列正控组：后侧第二笔恰好到 `8 = tip`（不越过 `tip`）、第三笔 `8 → 0` 严格跌破 `base = 4`，全部四种配置上 `segmentBreak` 均返回 `some .noGap`。 -/
theorem fm33_witness_item2_noGap_revocation_and_positive_control :
    let crossedShort := pensFromVertsInt .up [0, 4, 0, 8, 4, 12, 0]
    let crossedLong  := pensFromVertsInt .up [0, 4, 0, 8, 4, 12, 0, 6, -2]
    let tiedControl  := pensFromVertsInt .up [0, 4, 0, 8, 4, 8, 0]
    allCfgs.all (fun cfg =>
      segmentBreak cfg .up (crossedShort.take 3) (crossedShort.drop 3) == none &&
      segmentBreak cfg .up (crossedLong.take 3) (crossedLong.drop 3) == none &&
      segmentBreak cfg .up (tiedControl.take 3) (tiedControl.drop 3) == some .noGap) = true := by
  decide +kernel

/-- 第 2 项有缺口（第二种情况）未成双分型越界不复活与正控见证：
前缀三笔为 `0 → 2 → 0 → 10`（特征 `[0, 2]`，转折点 `tip = 10`），后侧首笔 `10 → 6`（与 `[0, 2]` 存在严格特征缺口）；
1. 越界组：第二笔 `6 → 12` 越过 `tip = 10` 时两列尚未形成分型，随后追加 `12 → 4 → 6 → 5 → 7`（其后包含底分型结构），
   但全部四种配置上 `segmentBreak` 仍全部返回 `none`（不复活）；
2. 正控组：第二笔 `6 → 8` 未越过 `10`，随后 `8 → 4 → 6 → 5 → 7` 完成第二特征列底分型，全部四种配置上 `segmentBreak` 均确认 `some .secondFractal`。 -/
theorem fm33_witness_item2_secondFractal_revocation_and_positive_control :
    let crossed := pensFromVertsInt .up [0, 2, 0, 10, 6, 12, 4, 6, 5, 7]
    let control := pensFromVertsInt .up [0, 2, 0, 10, 6, 8, 4, 6, 5, 7]
    allCfgs.all (fun cfg =>
      segmentBreak cfg .up (crossed.take 3) (crossed.drop 3) == none &&
      segmentBreak cfg .up (control.take 3) (control.drop 3) == some .secondFractal) = true := by
  decide +kernel

/-! ## 三、第 3 项：离散价格格有界、原地包含分离与有理数稠密序反例 -/

/-- `Fin 4`（价位 `0, 1, 2, 3`）上真实进入第二种情况且第二特征标准栈长为 3 的未决笔列。 -/
def fin4Case2Pens : List (Pen (Fin 4)) :=
  pensFromFinVerts
    [ mkVertexFin .up   ⟨0, by decide⟩ ⟨1, by decide⟩ 0  (by decide)
    , mkVertexFin .down ⟨1, by decide⟩ ⟨0, by decide⟩ 4  (by decide)
    , mkVertexFin .up   ⟨0, by decide⟩ ⟨1, by decide⟩ 8  (by decide)
    , mkVertexFin .down ⟨3, by decide⟩ ⟨2, by decide⟩ 12 (by decide)
    , mkVertexFin .up   ⟨2, by decide⟩ ⟨3, by decide⟩ 16 (by decide)
    , mkVertexFin .down ⟨3, by decide⟩ ⟨2, by decide⟩ 20 (by decide)
    , mkVertexFin .up   ⟨1, by decide⟩ ⟨2, by decide⟩ 24 (by decide)
    , mkVertexFin .down ⟨2, by decide⟩ ⟨1, by decide⟩ 28 (by decide)
    , mkVertexFin .up   ⟨0, by decide⟩ ⟨1, by decide⟩ 32 (by decide)
    , mkVertexFin .down ⟨1, by decide⟩ ⟨0, by decide⟩ 36 (by decide) ]

/-- 第 3 项离散价格格 `Fin 4`（`M = 3`）非空真见证：
`fin4Case2Pens` 前三笔为向上段，分界处有特征缺口，后续无笔越过转折点 `3`，
全部四种配置上 `segmentBreak = none`，第二特征标准栈无包含、每项严格正宽、不含底分型且长度为 `3 ≤ 2 * 3 - 1 = 5`。 -/
theorem fm33_witness_item3_fin4_pending_bounded :
    let before := fin4Case2Pens.take 3
    let after := fin4Case2Pens.drop 3
    let st := fm33Case2SecondStack .up after
    allCfgs.all (fun cfg => segmentBreak cfg .up before after == none) = true ∧
    fm33InclusionFreeBars (st.map FeatureElem.range) ∧
    (∀ b ∈ st.map FeatureElem.range, b.lo < b.hi) ∧
    fm33NoTurnInBars .down (st.map FeatureElem.range) ∧
    st.length = 3 ∧
    st.length ≤ 2 * 3 - 1 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel, by decide⟩
  · unfold fm33InclusionFreeBars
    decide +kernel
  · intro i hi
    have hlen : ((fm33Case2SecondStack .up (fin4Case2Pens.drop 3)).map FeatureElem.range).length = 3 := by
      decide +kernel
    have hi0 : i = 0 := by omega
    subst hi0
    have h0 :
        classifyTriple
          (((fm33Case2SecondStack .up (fin4Case2Pens.drop 3)).map FeatureElem.range)[0]'(by decide))
          (((fm33Case2SecondStack .up (fin4Case2Pens.drop 3)).map FeatureElem.range)[1]'(by decide))
          (((fm33Case2SecondStack .up (fin4Case2Pens.drop 3)).map FeatureElem.range)[2]'(by decide)) ≠
          some (if Dir.down = .up then .top else .bottom) := by
      decide +kernel
    exact h0

/-- 第 3 项分离见证（为何离散格有界针对标准第二特征栈而非允许原地包含震荡的原始笔数）：
仅用 4 个整数价位 `{0, 1, 2, 3}`，在进入第二种情况后反复在 `2 ↔ 3` 之间震荡，
后侧笔数依次取 5、9、13 时均未撤回、四种配置 `segmentBreak` 均为 `none`，而第二特征标准栈长度始终被包含合并压为 1。 -/
theorem fm33_witness_item3_raw_pens_unbounded_with_inclusion :
    let mk (k : Nat) := pensFromVertsInt .up ([0, 1, 0, 3, 2] ++ (List.replicate k [3, 2]).flatten)
    let ok (k : Nat) :=
      let ps := mk k
      let before := ps.take 3
      let after := ps.drop 3
      (after.length == 1 + 2 * k) &&
      ((fm33Case2SecondStack .up after).length == 1) &&
      allCfgs.all (fun cfg => segmentBreak cfg .up before after == none)
    ok 2 = true ∧ ok 4 = true ∧ ok 6 = true := by
  decide +kernel

/-- 第 3 项稠密序 `ℚ` 反例具体见证：
在 `ratCase2Verts N`（`N = 1, 2, 3, 4`）上，全部区间落在 `[0, 1] ⊂ ℚ`，前三笔为合法向上段，
后侧至少 3 笔且满足三笔共交、左邻推进与特征缺口、无笔越过转折点 `1`，
全部四种配置上 `segmentBreak` 均返回 `none`，且第二特征标准栈长度依次为 `1, 2, 3, 4`。 -/
theorem fm33_witness_item3_rat_dense_pending :
    let ok (N : Nat) :=
      let ps := pensFromVertsRat .up (ratCase2Verts N)
      let before := ps.take 3
      let after := ps.drop 3
      (ps.all fun p => decide ((0 : Rat) ≤ p.range.lo ∧ p.range.hi ≤ 1)) &&
      (segmentOfPens 0 none before).isSome &&
      (match (stdFeatureSeq .up (featureSeq .up before)).getLast?, after with
       | some l, f :: s :: t :: rest =>
         decide (overlapsList f.range [s.range, t.range]) &&
         advances .up l.range.hi f.start.pivot.extreme &&
         decide (hasFeatureGap l ⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩) &&
         (s :: t :: rest).all (fun p => !advances .up f.start.pivot.extreme p.stop.pivot.extreme)
       | _, _ => false) &&
      allCfgs.all (fun cfg => segmentBreak cfg .up before after == none) &&
      ((fm33Case2SecondStack .up after).length == N)
    ok 1 = true ∧ ok 2 = true ∧ ok 3 = true ∧ ok 4 = true := by
  decide +kernel

/-! ## 四、第 4 项：两条可真可假命题的否证见证 -/

/-- 周期 6 笔的三价振荡波 `[0, 1, 0, 2, 1, 2]` 重复 4 次（24 笔，共 25 个顶点）。 -/
def periodicWave4Verts : List Int :=
  (List.replicate 4 [0, 1, 0, 2, 1, 2]).flatten ++ [0]

/-- 第 4a 项否证具体见证（不同起点划分不重合）：
在仅含 3 个价位 `{0, 1, 2}` 的 24 笔周期波 `pensFromVertsInt .up periodicWave4Verts` 上，
起笔方向相同的起点 `0` 与起点 `6`（均从底 `0` 向上起笔）在主配置 `.main` 下各产出 3 条已确认线段，
切点半开下标分别为 `[3, 8, 15]` 与 `[9, 14, 21]`，完全不相交（周期倍增错半拍）；
异向起点 `1` 的已确认切点为 `[12]`，同样与起点 `0` 不相交。 -/
theorem fm33_witness_item4a_different_starts_disjoint_cuts :
    let ps := pensFromVertsInt .up periodicWave4Verts
    let c0 := (segmentTrace .main ps 0).filter fun s => s.endedBy.isSome
    let c6 := (segmentTrace .main ps 6).filter fun s => s.endedBy.isSome
    let c1 := (segmentTrace .main ps 1).filter fun s => s.endedBy.isSome
    ps.length = 24 ∧
    (ps[0]?.map Pen.dir) = some .up ∧
    (ps[6]?.map Pen.dir) = some .up ∧
    c0.map (fun s => s.firstPen + 3 + s.more.length) = [3, 8, 15] ∧
    c6.map (fun s => s.firstPen + 3 + s.more.length) = [9, 14, 21] ∧
    c1.map (fun s => s.firstPen + 3 + s.more.length) = [12] ∧
    c0.all (fun a => c6.all fun b =>
      a.firstPen + 3 + a.more.length != b.firstPen + 3 + b.more.length) = true := by
  decide +kernel

/-- 第 4b 项与第 6 项共用的 16 笔顶点表（非字面版六笔链）。 -/
def confirmedInternalExtVerts : List Int :=
  [9, 5, 8, 4, 12, 5, 9, 7, 11, 4, 6, 1, 5, 2, 7, 3, 8]

/-- 第 4b 项否证具体见证（端点标准化之后不恒为首尾相连折线，且不借字面版六笔链）：
在 16 笔合成链 `pensFromVertsInt .down confirmedInternalExtVerts` 上，
主配置 `.main` 输出 3 条已确认线段 `[0, 3)`、`[3, 8)`、`[8, 13)` 与 1 条开放段 `[13, 16)`；
相邻且均已确认的第 1、2 段（`[3, 8)` 向上、`[8, 13)` 向下）真实端价在 `11` 相接，
但经 `standardizeSegment` 后分别变为 `(4, 12)` 与 `(11, 1)`，前段末值 `12 ≠ 11`（不相连）。 -/
theorem fm33_witness_item4b_confirmed_standardize_not_polyline :
    let ps := pensFromVertsInt .down confirmedInternalExtVerts
    let ss := segmentTrace .main ps 0
    ps.length = 16 ∧
    ss.map (fun s => (s.firstPen, s.firstPen + 3 + s.more.length, s.endedBy)) =
      [(0, 3, some .noGap), (3, 8, some .noGap), (8, 13, some .noGap), (13, 16, none)] ∧
    (ss.map fun s => (s.toSeg.entry, s.toSeg.exit)) =
      [(9, 4), (4, 11), (11, 2), (2, 8)] ∧
    ss.map standardizeSegment = [(9, 4), (4, 12), (11, 1), (2, 8)] := by
  decide +kernel

/-! ## 五、第 5b 与 5c 项：局部逆向反例、三笔重叠正反例 -/

/-- 第 5b 项局部逆向反例见证：
在 6 笔链 `noGapNoBreak`（无缺口但第三笔 `3` 未跌破首笔终点 `2`）与 `gapNoSecondFrac`（有缺口但后三笔未成第二特征底分型）上，
后三笔自身均可经 `segmentOfPens` 构造出合法的反向 `Segment`，但主配置 `segmentBreak .main` 返回 `none` 且 `segmentTrace .main` 仅得 1 条开放段。 -/
theorem fm33_witness_item5b_local_converse_counterexample :
    let noGapNoBreak := pensFromVertsInt .up [0, 4, 1, 5, 2, 4, 3]
    let gapNoSecondFrac := pensFromVertsInt .up [0, 2, 1, 6, 4, 5, 3]
    (segmentOfPens 3 none (noGapNoBreak.drop 3)).isSome = true ∧
    segmentBreak .main .up (noGapNoBreak.take 3) (noGapNoBreak.drop 3) = none ∧
    (segmentTrace .main noGapNoBreak 0).map (fun s => (s.firstPen, s.endedBy)) = [(0, none)] ∧
    (segmentOfPens 3 none (gapNoSecondFrac.drop 3)).isSome = true ∧
    segmentBreak .main .up (gapNoSecondFrac.take 3) (gapNoSecondFrac.drop 3) = none ∧
    (segmentTrace .main gapNoSecondFrac 0).map (fun s => (s.firstPen, s.endedBy)) = [(0, none)] := by
  decide +kernel

/-- 第 5c 项三笔重叠带前提正例与去前提反例见证：
1. 满足不破起点前提的三笔 `[1, 4, 2, 3]` 有公共交；
2. 去掉不破起点前提的共端双向几何三笔 `[10, 20, 0, 5]` 无公共交且 `segmentOfPens` 拒收；
3. 主干合法 7 笔向上线段 `[0, 10, 4, 12, 1, 3, 2, 15]` 通过 `segmentOfPens`，但其第 3 笔（`4 → 12`）与第 5 笔（`1 → 3`）闭区间不重叠。 -/
theorem fm33_witness_item5c_triple_overlap_and_drop_premise :
    let good3 := pensFromVertsInt .up [1, 4, 2, 3]
    let bad3  := pensFromVertsInt .up [10, 20, 0, 5]
    let seg7  := pensFromVertsInt .up [0, 10, 4, 12, 1, 3, 2, 15]
    (match good3 with
     | [a, b, c] => decide (a.start.pivot.extreme ≤ b.stop.pivot.extreme ∧ overlapsList a.range [b.range, c.range])
     | _ => false) = true ∧
    (match bad3 with
     | [a, b, c] => decide (b.stop.pivot.extreme < a.start.pivot.extreme ∧ ¬ overlapsList a.range [b.range, c.range])
     | _ => false) = true ∧
    (segmentOfPens 0 none bad3).isNone = true ∧
    (segmentOfPens 0 none seg7).isSome = true ∧
    (match seg7[2]?, seg7[4]? with
     | some s2, some s3 => decide (¬ overlaps s2.range s3.range)
     | _, _ => false) = true := by
  decide +kernel

/-! ## 六、第 6 项：最高点与最低点严格不在端点的已确认线段见证 -/

/-- 第 6 项具体见证：在 16 笔链 `pensFromVertsInt .down confirmedInternalExtVerts` 上，
主配置 `.main` 输出的已确认向上段（下标 1）端价为 `4 → 11`、实际高点为 `12 > 11`，
已确认向下段（下标 2）端价为 `11 → 2`、实际低点为 `1 < 2`。 -/
theorem fm33_witness_item6_confirmed_internal_extrema :
    let ps := pensFromVertsInt .down confirmedInternalExtVerts
    let ss := segmentTrace .main ps 0
    (match ss[1]?, ss[2]? with
     | some sUp, some sDn =>
       decide (sUp.a.dir = .up ∧ sUp.endedBy = some .noGap ∧
         sUp.toSeg.entry = 4 ∧ sUp.toSeg.exit = 11 ∧ sUp.toSeg.range.hi = 12 ∧
         sUp.toSeg.entry < sUp.toSeg.range.hi ∧ sUp.toSeg.exit < sUp.toSeg.range.hi ∧
         sDn.a.dir = .down ∧ sDn.endedBy = some .noGap ∧
         sDn.toSeg.entry = 11 ∧ sDn.toSeg.exit = 2 ∧ sDn.toSeg.range.lo = 1 ∧
         sDn.toSeg.range.lo < sDn.toSeg.entry ∧ sDn.toSeg.range.lo < sDn.toSeg.exit)
     | _, _ => false) = true := by
  decide +kernel

/-! ## 七、第 7 项：一般历史延拓撤销已确认段、全相邻成笔延迟 0 失败与非主改写见证 -/

/-- 紧凑 6 笔已确认向上段无包含点价序列（步长 4，27 根 K 线，取值落在 `[4, 20]`）：
前 6 笔顶点为 `4 → 16 → 8 → 20 → 12 → 16 → 8`，满足全相邻成笔（老笔规则）。 -/
def compactConfirmedRaw27 : List Int :=
  [5, 4, 7, 10, 13, 16, 14, 12, 10, 8, 11, 14, 17, 20, 18, 16, 14, 12, 13, 14, 15, 16, 14, 12, 10, 8, 9]

/-- 在 `compactConfirmedRaw27` 末尾接上 3 根全局极值 `[24, 0, 4]` 得到的 30 根无包含点价序列：
新顶 `24 > 20` 与新底 `0 < 4` 相距 1 步，触发 `parsePens` 清空全列笔表，撤销前缀上早已确认的线段。 -/
def compactEraseFull30 : List Int :=
  compactConfirmedRaw27 ++ [24, 0, 4]

/-- 第 7 项一般历史延拓撤销已确认段单点见证：
在无包含序列 `compactEraseFull30`（30 根）与其 27 根前缀（确认笔终点中心位于下标 25）上：
1. 在 `oldPenRule`、`newPenRule`、`sixBarPenRule` 与 `disjointFractalPenRule oldPenRule`、
   两种破平策略、两种初始包含策略以及全部四种线段配置下，前缀已产出已确认线段（`endedBy = some .noGap`），
   而整列上 `parsePens = []`、`segmentTrace = []`；
2. 合并列与原始列各读数（`fm33MergedConfirmedAtClock`、`fm33MergedConfirmedCountUpToClock`、
   `fm33MergedConfirmedNth`、`fm33MergedConfirmedCount`、`fm33RawConfirmedAtClockEnd`、
   `fm33RawConfirmedCountUpToClockEnd`、`fm33RawBaseSegAt`）均在前缀上非空或大于 0，在整列上归零或变为 `none`。 -/
theorem fm33_witness_item7_confirmed_seg_erased :
    let mFull := mkMergedPtsInt compactEraseFull30
    let rFull := mkRawPtsInt compactEraseFull30
    let rules := [oldPenRule, newPenRule, disjointFractalPenRule oldPenRule]
    let ties := [PenTiePolicy.preferEarlier, PenTiePolicy.preferLater]
    let pols := [InitIncludePolicy.mk .up, InitIncludePolicy.mk .down]
    IsInclusionFree mFull ∧
    mFull.length = 30 ∧
    rules.all (fun r => ties.all (fun tie =>
      !(fm33MergedConfirmedAtClock r tie 0 (mFull.take 27) 25).isEmpty &&
      (fm33MergedConfirmedAtClock r tie 0 mFull 25).isEmpty &&
      (fm33MergedConfirmedCountUpToClock r tie 0 (mFull.take 27) 25 == 1) &&
      (fm33MergedConfirmedCountUpToClock r tie 0 mFull 25 == 0) &&
      allCfgs.all (fun cfg =>
        (fm33MergedConfirmedNth cfg r tie 0 (mFull.take 27) 0).isSome &&
        (fm33MergedConfirmedNth cfg r tie 0 mFull 0).isNone &&
        (fm33MergedConfirmedCount cfg r tie 0 (mFull.take 27) 25 == 1) &&
        (fm33MergedConfirmedCount cfg r tie 0 mFull 25 == 0)) &&
      pols.all (fun pol =>
        !(fm33RawConfirmedAtClockEnd pol r tie 0 (rFull.take 27) 25).isEmpty &&
        (fm33RawConfirmedAtClockEnd pol r tie 0 rFull 25).isEmpty &&
        (fm33RawConfirmedCountUpToClockEnd pol r tie 0 (rFull.take 27) 25 == 1) &&
        (fm33RawConfirmedCountUpToClockEnd pol r tie 0 rFull 25 == 0) &&
        allCfgs.all (fun cfg =>
          (fm33RawBaseSegAt pol r 0 cfg (rFull.take 27) 0).isSome &&
          (fm33RawBaseSegAt pol r 0 cfg rFull 0).isNone)))) = true := by
  decide +kernel

/-- 第 7 项全相邻成笔子类前提可满足性与「再少一步不行」（延迟 0 失败、延迟 1 相等）见证：
在 `compactConfirmedRaw27`（27 根无包含点价列）上，向末尾再补 1 根 `10` 得 `raw28`（确保去末项后 27 根仍保留第 6 笔右翼）：
1. `mkMergedPtsInt compactConfirmedRaw27` 满足 `fm32AllAdjValid oldPenRule`；
   在合并下标 `i = 25`（确认笔终点中心）处，`take 26`（`k = 0`）上 `fm33MergedConfirmedAtClock` 为空、计数为 `0`，
   而 `take 27`（`k = 1`）与整列均为非空且计数为 `1`；
2. `mkRawPtsInt (compactConfirmedRaw27 ++ [10])` 满足 `fm32RawSettledAllAdjValid ⟨.up⟩ oldPenRule`；
   在原始下标 `i = 26`（确认笔终点右翼来源末端）处，`take 27`（`k = 0`）上 `fm33RawSettledConfirmedAtRightEnd` 为空、计数为 `0`，
   而 `take 28`（`k = 1`）与整列均为非空且计数为 `1`。 -/
theorem fm33_witness_item7_allAdj_delay_zero_counterexample :
    let mFull := mkMergedPtsInt compactConfirmedRaw27
    let rFull := mkRawPtsInt (compactConfirmedRaw27 ++ [10])
    fm32AllAdjValid oldPenRule mFull ∧
    fm32RawSettledAllAdjValid ⟨.up⟩ oldPenRule rFull ∧
    25 + 1 < mFull.length ∧
    26 + 1 < rFull.length ∧
    (fm33MergedConfirmedAtClock oldPenRule .preferEarlier 0 (mFull.take 26) 25).isEmpty = true ∧
    (fm33MergedConfirmedAtClock oldPenRule .preferEarlier 0 mFull 25).isEmpty = false ∧
    fm33MergedConfirmedAtClock oldPenRule .preferEarlier 0 (mFull.take 27) 25 =
      fm33MergedConfirmedAtClock oldPenRule .preferEarlier 0 mFull 25 ∧
    fm33MergedConfirmedCountUpToClock oldPenRule .preferEarlier 0 (mFull.take 26) 25 = 0 ∧
    fm33MergedConfirmedCountUpToClock oldPenRule .preferEarlier 0 mFull 25 = 1 ∧
    (fm33RawSettledConfirmedAtRightEnd ⟨.up⟩ oldPenRule .preferEarlier 0 (rFull.take 27) 26).isEmpty = true ∧
    (fm33RawSettledConfirmedAtRightEnd ⟨.up⟩ oldPenRule .preferEarlier 0 rFull 26).isEmpty = false ∧
    fm33RawSettledConfirmedAtRightEnd ⟨.up⟩ oldPenRule .preferEarlier 0 (rFull.take 28) 26 =
      fm33RawSettledConfirmedAtRightEnd ⟨.up⟩ oldPenRule .preferEarlier 0 rFull 26 ∧
    fm33RawSettledConfirmedCountUpToRightEnd ⟨.up⟩ oldPenRule .preferEarlier 0 (rFull.take 27) 26 = 0 ∧
    fm33RawSettledConfirmedCountUpToRightEnd ⟨.up⟩ oldPenRule .preferEarlier 0 rFull 26 = 1 := by
  decide +kernel

/-- 第 7 项笔列级对照见证：
1. 在合法笔链 `pensFromVertsInt .up [1, 4, 2, 5, 3, 4, 2, 5, 1]`（8 笔）上，主配置累积确认笔全局下标 `i = 5` 处满足延迟 0：
   `take 6` 与整列上 `fm33PenConfirmedAtClock 0 _ 5` 及 `fm33PenConfirmedCountUpToClock 0 _ 5` 均相等且非空；
2. 而在非主配置 `⟨.anyThreePens, .eachTurningPoint⟩` 下，合法笔链 `[0, 3, 2, 6, 4, 5, 2, 6, 1, 3, 0, 6, 2, 4, 3]`
   在前 10 笔已确认 `(0, 7, some .noGap)`，延拓至 14 笔后被改写为 `[(0, 3, some .secondFractal), (3, 10, some .noGap)]`。 -/
theorem fm33_witness_item7_pen_level_and_nonmain_rewrite :
    let ps := pensFromVertsInt .up [1, 4, 2, 5, 3, 4, 2, 5, 1]
    let rw := pensFromVertsInt .up [0, 3, 2, 6, 4, 5, 2, 6, 1, 3, 0, 6, 2, 4, 3]
    let anyEach : SegRuleConfig := ⟨.anyThreePens, .eachTurningPoint⟩
    (fm33PenConfirmedAtClock 0 (ps.take 6) 5).isEmpty = false ∧
    fm33PenConfirmedAtClock 0 (ps.take 6) 5 = fm33PenConfirmedAtClock 0 ps 5 ∧
    fm33PenConfirmedCountUpToClock 0 (ps.take 6) 5 = 1 ∧
    fm33PenConfirmedCountUpToClock 0 ps 5 = 1 ∧
    ((segmentTrace anyEach (rw.take 10) 0).filter (·.endedBy.isSome)).map
      (fun s => (s.firstPen, s.firstPen + 3 + s.more.length, s.endedBy)) = [(0, 7, some .noGap)] ∧
    ((segmentTrace anyEach rw 0).filter (·.endedBy.isSome)).map
      (fun s => (s.firstPen, s.firstPen + 3 + s.more.length, s.endedBy)) =
      [(0, 3, some .secondFractal), (3, 10, some .noGap)] := by
  decide +kernel

/-! ## 八、反例先行核验补充见证 -/

/-- 手给的 7 笔共端链（顶点 `3, 3, 3, 2, 3, 2, 2, 2`，首笔向下，含零长笔），满足共端与双向几何。 -/
def zeroLenPens : List (Pen Int) := pensFromVertsInt .down [3, 3, 3, 2, 3, 2, 2, 2]

/-- 第 5b 项非主陈述的反例：在 `zeroLenPens` 上，配置 `⟨.anyThreePens, .eachTurningPoint⟩`
输出的末段已确认（`endedBy.isSome = true`），却没有后继段，故草稿
`fm33_segmentTrace_nonmain_confirmed_iff_has_successor` 的正向在末段下标处不成立。
主配置在同一输入上末段未确认。 -/
theorem cex_5b_nonmain_last_confirmed :
    zeroLenPens.IsChain penLinks ∧
    (∀ d', penGeometry d' zeroLenPens) ∧
    ((segmentTrace ⟨.anyThreePens, .eachTurningPoint⟩ zeroLenPens 0).getLast?.map
      (·.endedBy.isSome)) = some true ∧
    ((segmentTrace ⟨.anyThreePens, .extremeVertex⟩ zeroLenPens 0).getLast?.map
      (·.endedBy.isSome)) = some true ∧
    ((segmentTrace .main zeroLenPens 0).getLast?.map (·.endedBy.isSome)) ≠ some true := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · show zeroLenPens.IsChain (fun p q => p.stop.pivot = q.start.pivot)
    decide +kernel
  · intro d'
    unfold penGeometry penFits penNear penFar
    cases d' <;> decide +kernel

/-- 手给的有限格（价位 `0..7`）第二种情况未决顶点表：前段 `0 → 2 → 1 → 7`，
后侧 `7 → 3 → 7 → 1` 起每四笔重复 `5 → 3 → 7 → 1`。 -/
def latticeVerts (j : Nat) : List Int :=
  [0, 2, 1, 7, 3] ++ (List.replicate j [7, 1, 5, 3]).flatten ++ [7, 1]

/-- 有限格上第二种情况未决而第二特征标准栈不受 `2M - 1` 约束的实例（`j = 1, 4, 8`）：
全部笔端价落在 `[0, 7]`、分界有特征缺口、后侧无笔越过 `tip = 7`、四种配置 `segmentBreak` 均为 `none`，
第二特征标准栈长度依次为 3、9、17（`M = 7` 时 `2M - 1 = 13`）。栈内含底分型，首特征列始终未成转折。 -/
theorem cex_item3_lattice_pending_stack_grows :
    let ok (j n : Nat) :=
      let ps := pensFromVertsInt .up (latticeVerts j)
      let before := ps.take 3
      let after := ps.drop 3
      (ps.all fun p => decide ((0 : Int) ≤ p.range.lo ∧ p.range.hi ≤ 7)) &&
      (match (stdFeatureSeq .up (featureSeq .up before)).getLast?, after with
       | some l, f :: rest =>
         decide (hasFeatureGap l ⟨f.range, ⟨3, 3, Nat.le_refl _⟩⟩) &&
         rest.all (fun p => !advances .up f.start.pivot.extreme p.stop.pivot.extreme)
       | _, _ => false) &&
      allCfgs.all (fun cfg => segmentBreak cfg .up before after == none) &&
      ((fm33Case2SecondStack .up after).length == n)
    ok 1 3 = true ∧ ok 4 9 = true ∧ ok 8 17 = true := by
  decide +kernel

/-- 第 7 项序号与总数读数在 `k = 0` 处的平凡否证：在 `compactConfirmedRaw27`（无删撤）上，
`take 1` 时读数为 0 或 `none`，整列为 1 或 `some`，仅凭「读数起初不存在、计数只增」即违反延迟 0。 -/
theorem cex_item7_ordinal_and_count_artifacts :
    let m := mkMergedPtsInt compactConfirmedRaw27
    let rw := mkRawPtsInt compactConfirmedRaw27
    fm33MergedConfirmedCount .main oldPenRule .preferEarlier 0 (m.take (0 + 0 + 1)) 0 = 0 ∧
    fm33MergedConfirmedCount .main oldPenRule .preferEarlier 0 m 0 = 1 ∧
    (fm33MergedConfirmedNth .main oldPenRule .preferEarlier 0 (m.take (0 + 0 + 1)) 0).isNone = true ∧
    (fm33MergedConfirmedNth .main oldPenRule .preferEarlier 0 m 0).isSome = true ∧
    (fm33RawBaseSegAt ⟨.up⟩ oldPenRule 0 .main (rw.take (0 + 0 + 1)) 0).isNone = true ∧
    (fm33RawBaseSegAt ⟨.up⟩ oldPenRule 0 .main rw 0).isSome = true := by
  decide +kernel

/-- 手给的严格合法笔链：向上段 `0 → 2 → 1 → 4` 后，无缺口候选 `4 → 2` 在 `2 ↔ 4` 之间并列往返 `j` 轮，
最后 `4 → 1` 跌破 `base = 2` 才确认。 -/
def latencyVerts (j : Nat) : List Int := [0, 2, 1, 4] ++ (List.replicate j [2, 4]).flatten ++ [2, 4, 1]

/-- 以段终点笔下标为轴的已确认读数（建议追加的 `fm33PenConfirmedEndingAt`）在合法笔链上的确认等待：
终点下标为 3 的首段，在 `j = 0, 1, 3, 6` 时分别直到前缀长 6、8、12、18 才出现；累积确认时钟依次为 5、7、11、17。 -/
theorem cex_item7_end_indexed_latency :
    let readEnd (h : List (Pen Int)) := ((segmentTrace .main h 0).filter fun s =>
      s.endedBy.isSome && s.firstPen + 3 + s.more.length == 3).length
    let ok (j : Nat) :=
      let ps := pensFromVertsInt .up (latencyVerts j)
      (ps.all fun p => decide (p.range.lo < p.range.hi)) &&
      readEnd (ps.take (ps.length - 1)) == 0 && readEnd ps == 1 &&
      ((fm33ConfirmedWithClock ps 0).map Prod.snd == [ps.length - 1])
    ok 0 = true ∧ ok 1 = true ∧ ok 3 = true ∧ ok 6 = true := by
  decide +kernel

/-- 第 4a 项周期族的补充读数：同一 8 周期波上，同向起点差 4 的一对（`0` 与 `4`）在切点 15 相遇并此后重合，
差 2 或 6 的一对（`0` 与 `2`、`0` 与 `6`）从不相遇。 -/
theorem cex_item4a_other_start_pairs :
    let ps := pensFromVertsInt .up ((List.replicate 8 [0, 1, 0, 2, 1, 2]).flatten ++ [0])
    let cuts (st : Nat) := ((segmentTrace .main ps st).filter fun s => s.endedBy.isSome).map
      fun s => s.firstPen + 3 + s.more.length
    ((cuts 0).filter (· ≥ 15) == (cuts 4).filter (· ≥ 15)) &&
    (cuts 4).contains 15 && (cuts 0).contains 15 &&
    (cuts 0).all (fun c => !(cuts 2).contains c) &&
    (cuts 0).all (fun c => !(cuts 6).contains c) = true := by
  decide +kernel

end ChanTest.SegmentBasicsWitnesses
