module

public import Chan.Proofs.SegmentBasics

/-! # 线段基础性质的见证与反例

本文件收录 `Chan.Proofs.SegmentBasics` 各主题在具体输入上的见证与反例，输入多为手给。 -/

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

/-- 由起始方向与整数顶点表经 `connectPivots` 构造共端交替笔列；顶点数不足 2 时返回空表。 -/
def pensFromVertsInt (d : Dir) (xs : List Int) : List (Pen Int) :=
  match mkVerticesInt d 0 xs with
  | [] => []
  | a :: as => connectPivots ⟨a, none, by simp⟩ as

/-- 以步数 `steps` 对两整数顶点按缩放倍率 `steps` 做等距插值，生成单点原始 K 线列（不含右端，`steps = 0` 时返回空表）。 -/
def interpLegInt (steps : Nat) (a b : Int) : List (Bar Int) :=
  (List.range steps).map fun k => mkPtInt (a * (steps : Int) + (b - a) * (k : Int))

/-- 将整数顶点折线按缩放倍率 `steps` 展开为等距插值单点原始 K 线列；空表返回空表。 -/
def polyBarsInt (steps : Nat) : List Int → List (Bar Int)
  | [] => []
  | [v] => [mkPtInt (v * (steps : Int))]
  | a :: b :: rest => interpLegInt steps a b ++ polyBarsInt steps (b :: rest)

/-- 为至少含两个顶点的整数折线附加首尾单点翼并经 `polyBarsInt steps` 展开；顶点数不足 2 时返回空表。 -/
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

/-- 由起始方向与有理数顶点表经 `connectPivots` 构造共端交替笔列；顶点数不足 2 时返回空表。 -/
def pensFromVertsRat (d : Dir) (xs : List Rat) : List (Pen Rat) :=
  match mkVerticesRat d 0 xs with
  | [] => []
  | a :: as => connectPivots ⟨a, none, by simp⟩ as

/-- 计算 `2^(-n)` 的有理数值。 -/
def pow2InvRat : Nat → Rat
  | 0 => 1
  | n + 1 => pow2InvRat n / 2

/-- 手给的 `ℚ` 上顶点表（取值落于 `[0, 1]`）：前缀 `[0, 1 / 4, 0, 1, 3 / 4]` 后接 `N` 组 `[1 / 2 + pow2InvRat (k + 1), 1 / 2 + pow2InvRat (k + 3)]`（`N = 0` 时仅返回前缀）。 -/
def ratCase2Verts (N : Nat) : List Rat :=
  let tail := (List.range N).flatMap fun k =>
    [1 / 2 + pow2InvRat (k + 1), 1 / 2 + pow2InvRat (k + 3)]
  [0, 1 / 4, 0, 1, 3 / 4] ++ tail

/-- 构造 `Fin (M + 1)` 上单点合并 K 线。 -/
def mkMergedPtFin {M : Nat} (x : Fin (M + 1)) (n : Nat) : MergedBar (Fin (M + 1)) :=
  MergedBar.singleton ⟨x, x, le_rfl⟩ n

/-- 在 `Fin (M + 1)` 上由调用方给定极值 `x`、翼点 `wing` 与偏序见证 `hw`（`.up` 时 `x < wing` 构造底分型，
`.down` 时 `wing < x` 构造顶分型）生成局部分型。 -/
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

/-- 经 `connectPivots` 将 `Fin (M + 1)` 局部分型列连接为笔列；分型数不足 2 或首对不满足成笔异性与间距条件时返回空表。 -/
def pensFromFinVerts {M : Nat} (fs : List (LocalFractal (Fin (M + 1)))) : List (Pen (Fin (M + 1))) :=
  match fs with
  | [] => []
  | a :: as => connectPivots ⟨a, none, by simp⟩ as

/-! ## 一、价格序前提可满足性与奇数笔计数、非主配置燃料一致见证 -/

/-- 自然数与整数价格类型均满足 `fm33HasThreeOrdered` 与 `fm33HasInfiniteAsc`。 -/
theorem fm33_witness_order_premises :
    fm33HasThreeOrdered Nat ∧ fm33HasInfiniteAsc Nat ∧
    fm33HasThreeOrdered Int ∧ fm33HasInfiniteAsc Int :=
  ⟨⟨0, 1, 2, by decide, by decide⟩,
   ⟨fun n => n, fun _ _ h => h⟩,
   ⟨0, 1, 2, by decide, by decide⟩,
   ⟨fun n => (n : Int), fun _ _ h => by exact Int.ofNat_lt.mpr h⟩⟩

/-- 在手给整数顶点表 `[1, 4, 2, 5, 3, 4, 2]`（向上起笔）生成的笔列 `ps` 上，
起点 `0` 处全部四种配置 `allCfgs` 的 `segmentTrace` 均产出 `2` 段，且每段笔数均为至少 `3` 的奇数；
三种非主配置在燃料 `10` 下的 `segmentTrace.walk` 与 `segmentTrace` 相等。 -/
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

/-! ## 二、先越过转折点的候选不复活与正控见证 -/

/-- 无缺口越界不复活与并列正控见证：在三组手给整数顶点表（均向上起笔、按前 `3` 笔与余列切分）上，
全部四种配置 `allCfgs` 的 `segmentBreak cfg .up` 在 `[0, 4, 0, 8, 4, 12, 0]` 与 `[0, 4, 0, 8, 4, 12, 0, 6, -2]` 上均返回 `none`，
在 `[0, 4, 0, 8, 4, 8, 0]` 上返回 `some .noGap`。 -/
theorem fm33_witness_item2_noGap_revocation_and_positive_control :
    let crossedShort := pensFromVertsInt .up [0, 4, 0, 8, 4, 12, 0]
    let crossedLong  := pensFromVertsInt .up [0, 4, 0, 8, 4, 12, 0, 6, -2]
    let tiedControl  := pensFromVertsInt .up [0, 4, 0, 8, 4, 8, 0]
    allCfgs.all (fun cfg =>
      segmentBreak cfg .up (crossedShort.take 3) (crossedShort.drop 3) == none &&
      segmentBreak cfg .up (crossedLong.take 3) (crossedLong.drop 3) == none &&
      segmentBreak cfg .up (tiedControl.take 3) (tiedControl.drop 3) == some .noGap) = true := by
  decide +kernel

/-- 有缺口越界不复活与第二种情况正控见证：在两组手给整数顶点表（均向上起笔、按前 `3` 笔与余列切分）上，
全部四种配置 `allCfgs` 的 `segmentBreak cfg .up` 在 `[0, 2, 0, 10, 6, 12, 4, 6, 5, 7]` 上返回 `none`，
在 `[0, 2, 0, 10, 6, 8, 4, 6, 5, 7]` 上返回 `some .secondFractal`。 -/
theorem fm33_witness_item2_secondFractal_revocation_and_positive_control :
    let crossed := pensFromVertsInt .up [0, 2, 0, 10, 6, 12, 4, 6, 5, 7]
    let control := pensFromVertsInt .up [0, 2, 0, 10, 6, 8, 4, 6, 5, 7]
    allCfgs.all (fun cfg =>
      segmentBreak cfg .up (crossed.take 3) (crossed.drop 3) == none &&
      segmentBreak cfg .up (control.take 3) (control.drop 3) == some .secondFractal) = true := by
  decide +kernel

/-! ## 三、离散价格格无反分型特征栈有界、包含合并分离与有理数稠密序未决见证 -/

/-- 手给的 `Fin 4` 笔列定义，由 10 个交替分型顶点 `[0, 1, 0, 3, 2, 3, 1, 2, 0, 1]` 经 `pensFromFinVerts` 构造（共 9 笔）。 -/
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

/-- 离散价格格 `Fin 4`（`M = 3`）无反分型第二特征标准栈有界实例：在手给笔列 `fin4Case2Pens` 按前 `3` 笔与余列切分后，
全部四种配置 `allCfgs` 的 `segmentBreak cfg .up` 均返回 `none`，
且 `st := fm33Case2SecondStack .up after` 的区间列满足无相邻包含、每项严格正宽、不含 `.down` 方向分型（底分型），
其长度满足 `st.length = 3` 与 `st.length ≤ 2 * 3 - 1`。 -/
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

/-- 包含合并分离的有限点实例（本见证名含 `unbounded`，
实际仅在 `k = 2, 4, 6` 三个具体值上核验）：在手给整数顶点表 `[0, 1, 0, 3, 2] ++ (List.replicate k [3, 2]).flatten`（向上起笔、
仅用价位 `{0, 1, 2, 3}`）按前 `3` 笔与余列切分后，`k = 2, 4, 6` 时均满足 `after.length = 1 + 2 * k`、
`(fm33Case2SecondStack .up after).length = 1`，
且全部四种配置 `allCfgs` 上 `segmentBreak cfg .up before after = none`。 -/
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

/-- 稠密序 `ℚ` 上第二种情况未决的具体见证：在手给顶点表 `ratCase2Verts N`（向上起笔、`N = 1, 2, 3, 4`）生成的笔列按前 `3` 笔与余列切分后，
全部笔区间落在闭区间 `[0, 1] ⊂ ℚ`，`segmentOfPens 0 none before` 为 `some`，
后侧形如 `f :: s :: t :: rest` 且前三笔区间共交、`advances .up l.range.hi f.start.pivot.extreme`、
`l` 与 `f` 有特征缺口、`s :: t :: rest` 中无笔沿 `.up` 越过 `f.start.pivot.extreme`，
全部四种配置 `allCfgs` 上 `segmentBreak cfg .up before after = none`，
且 `(fm33Case2SecondStack .up after).length = N`。 -/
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

/-! ## 四、不同起点切点分离与端点标准化不相连见证 -/

/-- 手给的三价周期顶点表：将 `[0, 1, 0, 2, 1, 2]` 重复 4 次并末尾补 `0`（共 25 个顶点）。 -/
def periodicWave4Verts : List Int :=
  (List.replicate 4 [0, 1, 0, 2, 1, 2]).flatten ++ [0]

/-- 主配置下不同起点切点分离的具体见证：在手给周期顶点表 `periodicWave4Verts`（向上起笔）生成的 `24` 笔链 `ps` 上，
起点 `0` 与起点 `6` 对应笔方向均为 `.up`，
主配置 `segmentTrace .main` 过滤出的已确认段半开右端笔下标（`firstPen + 3 + more.length`）在起点 `0` 为 `[3, 8, 15]`、
起点 `6` 为 `[9, 14, 21]`、起点 `1` 为 `[12]`，且起点 `0` 与起点 `6` 的已确认段半开右端笔下标两两不相等。 -/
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

/-- 手给的 17 项整数顶点表（对应 16 笔），供端点标准化不相连与段内严格极值见证使用。 -/
def confirmedInternalExtVerts : List Int :=
  [9, 5, 8, 4, 12, 5, 9, 7, 11, 4, 6, 1, 5, 2, 7, 3, 8]

/-- 主配置下端点标准化不相连的具体见证：在手给顶点表 `confirmedInternalExtVerts`（向下起笔）生成的 `16` 笔链 `ps` 上，
主配置 `segmentTrace .main ps 0` 输出四段，
其 `(firstPen, firstPen + 3 + more.length, endedBy)` 依次为 `[(0, 3, some .noGap), (3, 8, some .noGap), (8, 13, some .noGap), (13, 16, none)]`，
真实端价 `(entry, exit)` 依次为 `[(9, 4), (4, 11), (11, 2), (2, 8)]`，
而 `standardizeSegment` 依次为 `[(9, 4), (4, 12), (11, 1), (2, 8)]`（零基第 `1`、
第 `2` 两段已确认段真实端价在 `11` 相接，标准化后前段末值 `12` 不等于后段初值 `11`）。 -/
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

/-! ## 五、局部逆向反例与笔层三笔重叠正反例见证 -/

/-- 主配置下「后三笔可单独成段不足以触发前段破坏」的反例见证：在两组手给整数顶点表 `[0, 4, 1, 5, 2, 4, 3]` 与 `[0, 2, 1, 6, 4, 5, 3]`（均向上起笔）生成的笔列上，
后三笔 `drop 3` 均满足 `(segmentOfPens 3 none _).isSome = true`，
但主配置 `segmentBreak .main .up (take 3) (drop 3) = none`，
且 `segmentTrace .main _ 0` 映射 `(firstPen, endedBy)` 均为 `[(0, none)]`。 -/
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

/-- 笔层三笔重叠正反例见证（均由手给整数顶点表向上起笔构造）：`[1, 4, 2, 3]` 生成的三笔满足 `a.start.pivot.extreme ≤ b.stop.pivot.extreme` 且 `overlapsList a.range [b.range, c.range]`；
`[10, 20, 0, 5]` 生成的三笔满足 `b.stop.pivot.extreme < a.start.pivot.extreme`、
`¬ overlapsList a.range [b.range, c.range]` 且 `(segmentOfPens 0 none bad3).isNone = true`；
`[0, 10, 4, 12, 1, 3, 2, 15]` 生成的笔列满足 `(segmentOfPens 0 none seg7).isSome = true`，
且零基下标 `2` 与 `4` 的两笔区间不重叠（`¬ overlaps`）。 -/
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

/-! ## 六、最高点与最低点严格不在端点的已确认线段见证 -/

/-- 极值严格不在端点的已确认线段具体见证：在手给顶点表 `confirmedInternalExtVerts`（向下起笔）生成的笔列 `ps` 上，
主配置 `segmentTrace .main ps 0` 的零基下标 `1` 为已确认向上段（`endedBy = some .noGap`，端价 `4` 到 `11`，
`range.hi = 12`，严格大于两端价），零基下标 `2` 为已确认向下段（`endedBy = some .noGap`，端价 `11` 到 `2`，`range.lo = 1`，
严格小于两端价）。 -/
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

/-! ## 七、一般历史延拓撤销已确认段、全相邻成笔延迟 0 失败与非主改写见证 -/

/-- 手给的 27 项整数点价序列（取值落在 `[4, 20]`，局部极值依次为 `4, 16, 8, 20, 12, 16, 8`），供延迟撤销与全相邻成笔延迟对照见证使用。 -/
def compactConfirmedRaw27 : List Int :=
  [5, 4, 7, 10, 13, 16, 14, 12, 10, 8, 11, 14, 17, 20, 18, 16, 14, 12, 13, 14, 15, 16, 14, 12, 10, 8, 9]

/-- 在手给序列 `compactConfirmedRaw27` 末尾追加 `[24, 0, 4]` 得到的 30 项整数点价序列。 -/
def compactEraseFull30 : List Int :=
  compactConfirmedRaw27 ++ [24, 0, 4]

/-- 一般历史延拓撤销已确认段的单点见证：在手给序列 `compactEraseFull30` 构造的 `mFull`（满足 `IsInclusionFree` 且长 `30`）与 `rFull` 上，
对手给笔规则表 `[oldPenRule, newPenRule, disjointFractalPenRule oldPenRule]` 与两种破平策略（起点 `0`）：合并列主配置读数 `fm33MergedConfirmedAtClock` 与 `fm33MergedConfirmedCountUpToClock` 在 `mFull.take 27`（下标 `25`）上分别非空与等于 `1`、
在整列 `mFull` 上分别为空与等于 `0`；
合并列通用配置读数 `fm33MergedConfirmedNth`（序号 `0`）与 `fm33MergedConfirmedCount`（下标 `25`）在全部四种配置 `allCfgs` 下前缀分别为 `some` 与 `1`、
整列分别为 `none` 与 `0`；在两种初始包含策略下，
原始列主配置读数 `fm33RawConfirmedAtClockEnd` 与 `fm33RawConfirmedCountUpToClockEnd` 在 `rFull.take 27`（下标 `25`）上分别非空与等于 `1`、
在整列 `rFull` 上分别为空与等于 `0`，`fm33RawBaseSegAt`（序号 `0`）在全部四种配置 `allCfgs` 下前缀为 `some`、整列为 `none`。 -/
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

/-- 全相邻成笔子类前提可满足性与延迟 0 失败、延迟 1 相等的单点见证（主配置、`oldPenRule`、`.preferEarlier`、
起点 `0`）：手给序列 `compactConfirmedRaw27` 构造的 `mFull` 满足 `fm32AllAdjValid oldPenRule mFull` 且 `25 + 1 < mFull.length`，
在合并下标 `25` 处，`mFull.take 26` 上 `fm33MergedConfirmedAtClock` 为空、
`fm33MergedConfirmedCountUpToClock` 为 `0`，`mFull` 上非空且计数为 `1`，
且 `mFull.take 27` 与 `mFull` 的 `fm33MergedConfirmedAtClock` 相等；
手给序列 `compactConfirmedRaw27 ++ [10]` 构造的 `rFull` 满足 `fm32RawSettledAllAdjValid ⟨.up⟩ oldPenRule rFull` 且 `26 + 1 < rFull.length`，
在原始下标 `26` 处，`rFull.take 27` 上 `fm33RawSettledConfirmedAtRightEnd` 为空、
`fm33RawSettledConfirmedCountUpToRightEnd` 为 `0`，`rFull` 上非空且计数为 `1`，
且 `rFull.take 28` 与 `rFull` 的 `fm33RawSettledConfirmedAtRightEnd` 相等。 -/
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

/-- 笔列级主配置延迟 0 与非主配置改写对照见证（起点 `0`）：在手给整数顶点表 `[1, 4, 2, 5, 3, 4, 2, 5, 1]`（向上起笔）生成的笔列 `ps` 上，
主配置读数 `fm33PenConfirmedAtClock 0 _ 5` 在 `ps.take 6` 与 `ps` 上相等且非空，
`fm33PenConfirmedCountUpToClock 0 _ 5` 在两者上均等于 `1`；
在手给整数顶点表 `[0, 3, 2, 6, 4, 5, 2, 6, 1, 3, 0, 6, 2, 4, 3]`（向上起笔）生成的笔列 `rw` 上，
非主配置 `⟨.anyThreePens, .eachTurningPoint⟩` 的已确认段 `(firstPen, firstPen + 3 + more.length, endedBy)` 在 `rw.take 10` 上为 `[(0, 7, some .noGap)]`，
在整列 `rw` 上变为 `[(0, 3, some .secondFractal), (3, 10, some .noGap)]`。 -/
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

/-! ## 八、补充反例与对照见证 -/

/-- 手给的 7 笔共端链（顶点 `3, 3, 3, 2, 3, 2, 2, 2`，首笔向下，含零长笔），满足共端与双向几何。 -/
def zeroLenPens : List (Pen Int) := pensFromVertsInt .down [3, 3, 3, 2, 3, 2, 2, 2]

/-- 去严格正宽前提时的非主配置反例：手给含零长笔的笔列 `zeroLenPens` 满足共端链与双向几何，在起点 `0` 处，
`⟨.anyThreePens, .eachTurningPoint⟩` 与 `⟨.anyThreePens, .extremeVertex⟩` 两种非主配置输出的末段均满足 `endedBy.isSome = true`（末段无后继段），
说明 `fm33_segmentTrace_nonmain_confirmed_iff_has_successor` 的严格正宽前提不可省去；
主配置 `.main` 在同一输入上的 `getLast?.map (·.endedBy.isSome)` 不等于 `some true`。 -/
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

/-- 手给的有限格（价位 `0..7`）整数顶点表：`[0, 2, 1, 7, 3]` 后接 `j` 次 `[7, 1, 5, 3]` 再接末尾 `[7, 1]`。 -/
def latticeVerts (j : Nat) : List Int :=
  [0, 2, 1, 7, 3] ++ (List.replicate j [7, 1, 5, 3]).flatten ++ [7, 1]

/-- 有限格价位 `[0, 7]` 上第二种情况未决而第二特征标准栈增长的实例（`j = 1, 4, 8`）：在手给顶点表 `latticeVerts j`（向上起笔）生成的笔列按前 `3` 笔与余列切分后，
全部笔区间满足 `0 ≤ p.range.lo ∧ p.range.hi ≤ 7`，`before` 的 `.up` 方向标准特征末项 `l` 与后侧首笔 `f` 有特征缺口，
`rest` 中无笔沿 `.up` 越过 `f.start.pivot.extreme`，
全部四种配置 `allCfgs` 上 `segmentBreak cfg .up before after = none`，
且 `(fm33Case2SecondStack .up after).length` 依次等于 `3`、`9`、`17`。 -/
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

/-- 序号与总数读数在 `i = 0`、`k = 0` 处前缀与整列不等的单点实例（主配置 `.main`、`oldPenRule`、`.preferEarlier`、
起点 `0`）：在手给序列 `compactConfirmedRaw27` 构造的合并列 `m` 与原始列 `rw` 上，
`fm33MergedConfirmedCount` 在 `m.take (0 + 0 + 1)` 上为 `0`、整列为 `1`，
`fm33MergedConfirmedNth` 在 `m.take (0 + 0 + 1)` 上为 `none`、整列为 `some`，
`fm33RawBaseSegAt`（初始包含策略 `⟨.up⟩`）在 `rw.take (0 + 0 + 1)` 上为 `none`、整列为 `some`。 -/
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

/-- 手给的整数顶点表：`[0, 2, 1, 4]` 后接 `j` 次 `[2, 4]` 再接 `[2, 4, 1]`。 -/
def latencyVerts (j : Nat) : List Int := [0, 2, 1, 4] ++ (List.replicate j [2, 4]).flatten ++ [2, 4, 1]

/-- 主配置（起点 `0`）下按已确认段半开右端笔下标（`firstPen + 3 + more.length = 3`）计数读数在手给顶点表 `latencyVerts j`（向上起笔、
`j = 0, 1, 3, 6`）上的确认等待实例：每笔均严格正宽（`p.range.lo < p.range.hi`），
内联过滤计数 `readEnd` 在 `ps.take (ps.length - 1)` 上为 `0`、在整列 `ps` 上为 `1`，
且 `(fm33ConfirmedWithClock ps 0).map Prod.snd = [ps.length - 1]`。 -/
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

/-- 主配置 `.main` 下手给 `8` 周期顶点表 `(List.replicate 8 [0, 1, 0, 2, 1, 2]).flatten ++ [0]`（向上起笔）的起点切点对照实例：记 `cuts st` 为起点 `st` 已确认段的半开右端笔下标列表，
则 `cuts 0` 与 `cuts 4` 均含 `15` 且过滤 `· ≥ 15` 后相等，而 `cuts 0` 中的每一项均不在 `cuts 2` 与 `cuts 6` 中。 -/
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
