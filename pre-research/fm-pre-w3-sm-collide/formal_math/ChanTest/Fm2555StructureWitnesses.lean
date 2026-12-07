module

public import Chan.Defs.Level.SameLevel
public import Chan.Defs.Level.CarryNine
public import Chan.Defs.Level.NoCap
public import Chan.Defs.Level.Canonical
public import Chan.Defs.Alt.Zigzag
public import Chan.Proofs.CanonicalTowerBase
public import Chan.Proofs.DirectionReadersStructure

/-!
# 方向读取见证侧候选简写、镜像反例与最短块见证（#2555，Refs #2570）

本模块收纳票 #2555 仅由见证使用的未落地候选读法与简写（均不进 `Chan/Defs/`），
测试夹具构造函数，以及研究稿 `Structure.lean` 与独审补证 `More.lean` 中的七条具体见证：

1. 见证侧候选定义与简写：
   - 对照读法 `ChanTest.Fm2555StructureWitnesses.readPriceBiasUp`（平端一律判向上，仅作破坏镜像等变的反例）；
   - 连接段简写 `firstPointConn`、`firstPoint_open` 至 `firstPoint_allThree`（对应主干 `Chan.Defs.Signal.firstPoint`，
     在 `(readClose, readOpen)` 下相等见 `Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq`）；
   - 触边段简写 `oscillationPoint_price` 至 `oscillationPoint_allThree`（对应主干 `Chan.Defs.Signal.oscillationPoint`，
     在 `readOpen` 下相等见 `Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq`）；
   - 活性假设简写 `LivenessHyp_open` 至 `LivenessHyp_allThree`（对应主干 `Chan.Hypotheses.LivenessHyp`，
     在 `(readOpen, true)` 下等价见 `Chan.Proofs.DirectionReadersDefs.livenessHypWith_main_iff`）。
2. 镜像反例：
   - `ChanTest.Fm2555StructureWitnesses.readPriceBiasUp_not_mirror`：在平端段 `entry = exit = 10` 上，
     原序与对偶序的平端偏多分支均返回 `.up`；
   - `ChanTest.Fm2555StructureWitnesses.readPriceBiasUp_not_mirrorEquiv`：在成对合法分解上否证
     `Chan.Proofs.DirectionReadersStructure.ReaderMirrorEquiv`
     （被排除的是不随镜像翻转的平端固定偏置，不是 C1 至 C9）。
3. 深度 0 平端反例：`ChanTest.Fm2555StructureWitnesses.depth0_flat_price_ne_open`
   在具体的深度 0 分解 `d0FlatDecomp` 上，买侧切点 3 以起笔或收笔判断为真，以净价判断为假。
4. 奇数块净价反例（订正「奇数块三者必一致」的说法）：
   - `ChanTest.Fm2555StructureWitnesses.odd3_zigzag_flat_price_ne_open`：`sameLevelRule 0 noCapRule`
     规范塔上端价 `10, 20, 5, 10` 的 3 段块，起笔向上、收笔向上、净价无方向（`none`），配对 3 段下界
     `Chan.Proofs.DirectionReadersStructure.min_base_len_block_three`；
   - `ChanTest.Fm2555StructureWitnesses.odd5_zigzag_lead_price_opp_open`：默认 `carryNineRule`
     规范塔上端价 `20, 25, 10, 14, 11, 18, 16` 的头 5 段块，起笔向上、收笔向上、净价向下。
5. 最短 4 段块见证（配对 4 段下界 `Chan.Proofs.DirectionReadersStructure.min_base_len_open_ne_close_block`）：
   - `ChanTest.Fm2555StructureWitnesses.shortest4_all_three_distinct`：4 段规范塔上起笔向上、收笔向下、净价无方向；
   - `ChanTest.Fm2555StructureWitnesses.shortest4_open_eq_price_ne_close`：4 段规范塔上起笔与净价向上、收笔向下。
-/

@[expose] public section

namespace ChanTest.Fm2555StructureWitnesses

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal Chan.Proofs.CanonicalTower
open Chan.Proofs.DirectionReadersDefs Chan.Proofs.DirectionReadersStructure

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

universe u

section WitnessOnlyCandidates

variable {P : Type u} [LinearOrder P]

/-- #2555 见证侧对照候选（平端偏多净价方向，未落地）：将 `entry ≤ exit` 统一判为 `.up`、
`exit < entry` 判为 `.down`，仅用于演示固定偏置不满足镜像等变（见
`ChanTest.Fm2555StructureWitnesses.readPriceBiasUp_not_mirror` 与
`ChanTest.Fm2555StructureWitnesses.readPriceBiasUp_not_mirrorEquiv`）。 -/
def readPriceBiasUp : DirReader P :=
  fun d i =>
    d.steps[i]?.map fun s => if s.exit < s.entry then .down else .up

/-- #2555 见证侧未落地简写：离开段固定沿用主干收笔 `readClose`、仅参数化连接段方向的一类买卖点。
主干现行声明为 `Chan.Defs.Signal.firstPoint`，在 `readOpen` 处相等见
`Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq`。 -/
abbrev firstPointConn (readConn : DirReader P) := firstPointWith readClose readConn

/-- #2555 见证侧未落地简写（连接段读 C1 起笔，等价于主干 `Chan.Defs.Signal.firstPoint`）。 -/
abbrev firstPoint_open (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat) :=
  firstPointConn readOpen d j s c

/-- #2555 见证侧未落地简写（连接段读 C2 收笔；主干为 `Chan.Defs.Signal.firstPoint`，原文未定，并列登记）。 -/
abbrev firstPoint_close (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat) :=
  firstPointConn readClose d j s c

/-- #2555 见证侧未落地简写（连接段读 C3 净价；主干为 `Chan.Defs.Signal.firstPoint`，原文未定，并列登记）。 -/
abbrev firstPoint_price (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat) :=
  firstPointConn readPrice d j s c

/-- #2555 见证侧未落地简写（连接段读 C4 起收一致；主干为 `Chan.Defs.Signal.firstPoint`，原文未定，并列登记）。 -/
abbrev firstPoint_openClose (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat) :=
  firstPointConn readOpenClose d j s c

/-- #2555 见证侧未落地简写（连接段读 C5 起价一致；主干为 `Chan.Defs.Signal.firstPoint`，原文未定，并列登记）。 -/
abbrev firstPoint_openPrice (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat) :=
  firstPointConn readOpenPrice d j s c

/-- #2555 见证侧未落地简写（连接段读 C6 收价一致；主干为 `Chan.Defs.Signal.firstPoint`，原文未定，并列登记）。 -/
abbrev firstPoint_closePrice (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat) :=
  firstPointConn readClosePrice d j s c

/-- #2555 见证侧未落地简写（连接段读 C7 三者全一致；主干为 `Chan.Defs.Signal.firstPoint`，原文未定，并列登记）。 -/
abbrev firstPoint_allThree (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat) :=
  firstPointConn readAllThree d j s c

/-- #2555 见证侧未落地简写（触边段读 C3 净价；主干为 `Chan.Defs.Signal.oscillationPoint`，原文未定，并列登记）。 -/
abbrev oscillationPoint_price (d : Decomposition P) (s : Dir) (c : Nat) :=
  oscillationPointWith readPrice d s c

/-- #2555 见证侧未落地简写（触边段读 C4 起收一致；主干为 `Chan.Defs.Signal.oscillationPoint`，原文未定，并列登记）。 -/
abbrev oscillationPoint_openClose (d : Decomposition P) (s : Dir) (c : Nat) :=
  oscillationPointWith readOpenClose d s c

/-- #2555 见证侧未落地简写（触边段读 C5 起价一致；主干为 `Chan.Defs.Signal.oscillationPoint`，原文未定，并列登记）。 -/
abbrev oscillationPoint_openPrice (d : Decomposition P) (s : Dir) (c : Nat) :=
  oscillationPointWith readOpenPrice d s c

/-- #2555 见证侧未落地简写（触边段读 C6 收价一致；主干为 `Chan.Defs.Signal.oscillationPoint`，原文未定，并列登记）。 -/
abbrev oscillationPoint_closePrice (d : Decomposition P) (s : Dir) (c : Nat) :=
  oscillationPointWith readClosePrice d s c

/-- #2555 见证侧未落地简写（触边段读 C7 三者全一致；主干为 `Chan.Defs.Signal.oscillationPoint`，原文未定，并列登记）。 -/
abbrev oscillationPoint_allThree (d : Decomposition P) (s : Dir) (c : Nat) :=
  oscillationPointWith readAllThree d s c

/-- #2555 见证侧未落地简写（活性假设起笔加路径严不等，等价于主干 `Chan.Hypotheses.LivenessHyp`，
见 `Chan.Proofs.DirectionReadersDefs.livenessHypWith_main_iff`）。 -/
abbrev LivenessHyp_open := LivenessHypWith readOpen true

/-- #2555 见证侧未落地简写（活性假设收笔加路径严不等；主干 `Chan.Hypotheses.LivenessHyp` 不改）。 -/
abbrev LivenessHyp_close := LivenessHypWith readClose true

/-- #2555 见证侧未落地简写（活性假设仅净价；主干 `Chan.Hypotheses.LivenessHyp` 不改）。 -/
abbrev LivenessHyp_price := LivenessHypWith readPrice false

/-- #2555 见证侧未落地简写（活性假设三者全一致加路径严不等；主干 `Chan.Hypotheses.LivenessHyp` 不改）。 -/
abbrev LivenessHyp_allThree := LivenessHypWith readAllThree true

end WitnessOnlyCandidates

section SharedFixtures

/-- 测试夹具：由单步下标与起止整数价构造 `Seg Int`，`source` 为单点 `[i, i]`。 -/
def mkSegInt (i : Nat) (a b : Int) : Seg Int :=
  ⟨if a < b then .up else .down,
   ⟨min a b, max a b, le_trans (min_le_left ..) (le_max_left ..)⟩,
   ⟨i, i, le_rfl⟩, a, b,
   ⟨min_le_left .., le_max_left ..⟩,
   ⟨min_le_right .., le_max_right ..⟩⟩

/-- 测试夹具：将整数折线端价序列转为相邻段列表。 -/
def segsOfPathInt (path : List Int) : List (Seg Int) :=
  (path.zip path.tail).zipIdx.map fun ((a, b), i) => mkSegInt i a b

/-- 测试夹具：由单步下标与起止有理价构造 `Seg ℚ`，`source` 为单点 `[i, i]`。 -/
def mkSegRat (i : Nat) (a b : ℚ) : Seg ℚ :=
  ⟨if a < b then .up else .down,
   ⟨min a b, max a b, le_trans (min_le_left ..) (le_max_left ..)⟩,
   ⟨i, i, le_rfl⟩, a, b,
   ⟨min_le_left .., le_max_left ..⟩,
   ⟨min_le_right .., le_max_right ..⟩⟩

/-- 测试夹具：将有理数折线端价序列转为相邻段列表。 -/
def segsOfPathRat (path : List ℚ) : List (Seg ℚ) :=
  (path.zip path.tail).zipIdx.map fun ((a, b), i) => mkSegRat i a b

/-- 测试夹具：恒真力度判定（多态，对应独审 `Audit2555.tj`）。 -/
def trueJudge {P : Type} [LinearOrder P] : StrengthJudge P := fun _ _ _ _ => true

/-- 测试夹具：由单层塔（深度 1 为顶层，含前 3 粗段构成的中枢 `[0, 3)`）经 `ofTowerStage?` 构造无完成块震荡分解；
仅构造分解，本身不保证 `ValidDecomp` 或 `IsCanonical`（具体输入在对应见证定理中另行核验）。 -/
def mkOscDecomp (r : BlockRule.{0}) (base : AltSeq Int)
    (t : LevelTower r .firstSegment base)
    (hs : t.stages?.isSome = true)
    (hz : (Center.window? ((t.stages?).get hs).2.items 0 3).isSome = true) :
    Option (Decomposition Int) :=
  let xs := ((t.stages?).get hs).2.items
  let z := (Center.window? xs 0 3).get hz
  have hw : z.start = 0 ∧ z.stop = 3 ∧ xs.extract 0 3 = z.cover ∧ 3 ≤ xs.length := by
    have h : Center.window? xs 0 3 = some z := Option.get_mem hz
    have hwf := win_fields h
    have hstart : z.start = 0 := by
      unfold Center.window? at h
      split at h
      · contradiction
      · cases hex : xs.extract 0 3 with
        | nil => simp [hex] at h
        | cons a l1 =>
          cases l1 with
          | nil => simp [hex] at h
          | cons b l2 =>
            cases l2 with
            | nil => simp [hex] at h
            | cons c tail =>
              simp only [hex] at h
              split at h
              · split at h
                · simp only [Option.some.injEq] at h; rw [← h]
                · contradiction
              · contradiction
    have hstop : z.stop = 3 := by
      have hlen := congrArg List.length hwf.1
      simp only [List.extract, List.length_take, List.length_drop, Center.stop, hstart] at hlen ⊢
      omega
    exact ⟨hstart, hstop, hwf.1, hwf.2.2⟩
  let led : StageLedger r 1 xs [0] := {
    validMarks := by simp
    price := fun i => DirectedEndpoints.fromSeg xs[i.val]
    legal := by simp
    completed := []
    aligned := by simp
    centers := [z]
    chronological := by simp
    actual := by
      intro c hc
      simp only [List.mem_singleton] at hc; subst hc
      exact ⟨hw.2.1.symm ▸ hw.2.2.2, hw.1.symm ▸ hw.2.1.symm ▸ hw.2.2.1⟩
    respectsCuts := by
      intro c hc j hj
      simp only [List.mem_singleton] at hc hj; subst hc; subst hj
      exact Or.inl (Nat.zero_le _)
    accounts := by simp
    origin := 0
    originBounded := Nat.zero_le _
  }
  Decomposition.ofTowerStage? t 1 fun ys ms =>
    if h1 : ys = xs then if h2 : ms = [0] then some (h1 ▸ h2 ▸ led) else none else none

/-- 测试夹具：由双层塔（深度 1 含 1 个 3 段完成块 `[0, 3)` 且 `origin = 0`）经 `ofTowerStage?` 构造震荡分解；
仅构造分解，本身不保证 `ValidDecomp` 或 `IsCanonical`（具体输入在对应见证定理中另行核验）。 -/
def mkOscDecompCompleted (r : BlockRule.{0}) (base : AltSeq Int)
    (t : LevelTower r .firstSegment base)
    (hs : t.stages?.isSome = true)
    (hl : 1 < ((t.stages?).get hs).1.length)
    (hleg : (r.rank 1 (((t.stages?).get hs).1[1]'hl).1.items [] 0 3).isSome = true)
    (hz : (Center.window? (((t.stages?).get hs).1[1]'hl).1.items 0 3).isSome = true) :
    Option (Decomposition Int) :=
  let xs := (((t.stages?).get hs).1[1]'hl).1.items
  let z := (Center.window? xs 0 3).get hz
  have hw : z.start = 0 ∧ z.stop = 3 ∧ xs.extract 0 3 = z.cover ∧ 3 ≤ xs.length := by
    have h : Center.window? xs 0 3 = some z := Option.get_mem hz
    have hwf := win_fields h
    have hstart : z.start = 0 := by
      unfold Center.window? at h
      split at h
      · contradiction
      · cases hex : xs.extract 0 3 with
        | nil => simp [hex] at h
        | cons a l1 =>
          cases l1 with
          | nil => simp [hex] at h
          | cons b l2 =>
            cases l2 with
            | nil => simp [hex] at h
            | cons c tail =>
              simp only [hex] at h
              split at h
              · split at h
                · simp only [Option.some.injEq] at h; rw [← h]
                · contradiction
              · contradiction
    have hstop : z.stop = 3 := by
      have hlen := congrArg List.length hwf.1
      simp only [List.extract, List.length_take, List.length_drop, Center.stop, hstart] at hlen ⊢
      omega
    exact ⟨hstart, hstop, hwf.1, hwf.2.2⟩
  have hzs : z.start = 0 := hw.1
  have hzst : z.stop = 3 := hw.2.1
  have hxs3 : 3 ≤ xs.length := hw.2.2.2
  let f : Finished xs := {
    first := 0
    stop := 3
    bounded := ⟨by omega, hxs3⟩
    centers := [z]
    inside := by
      intro c hc; simp at hc; subst hc
      exact ⟨by omega, by omega, hzs.symm ▸ hzst.symm ▸ hw.2.2.1⟩
    ordered := by simp
    accounted := by
      intro i _ _ hi3 _
      simp only [List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq]
      omega
  }
  let led : StageLedger r 1 xs [0, 3] := {
    validMarks := ⟨by simp, by decide, by intro j hj; simp at hj; rcases hj with rfl | rfl <;> omega⟩
    price := fun i => DirectedEndpoints.fromSeg xs[i.val]
    legal := by
      intro p hp
      have heq : p = ((0, 3), 0) := by simpa using hp
      subst heq; simpa using hleg
    completed := [f]
    aligned := by simp [f]
    centers := [z]
    chronological := by simp
    actual := by
      intro c hc; simp at hc; subst hc
      exact ⟨hzst.symm ▸ hxs3, hzs.symm ▸ hzst.symm ▸ hw.2.2.1⟩
    respectsCuts := by
      intro c hc j hj; simp at hc hj; subst hc
      rcases hj with rfl | rfl
      · exact Or.inl (Nat.zero_le _)
      · exact Or.inr (by omega)
    accounts := by
      intro b hb; simp at hb; subst hb
      simp [f, hzst]
    origin := 0
    originBounded := Nat.zero_le _
  }
  Decomposition.ofTowerStage? t 1 fun ys ms =>
    if h1 : ys = xs then if h2 : ms = [0, 3] then some (h1 ▸ h2 ▸ led) else none else none

end SharedFixtures

section MirrorCounterexamples

/-- 测试夹具：平端段（`range = [5, 15]`、`entry = exit = 10`）。 -/
def flatSeg : Seg Int :=
  ⟨.up, ⟨5, 15, by decide⟩, ⟨0, 0, le_rfl⟩, 10, 10, by decide, by decide⟩

/-- 来源研究稿 `Research2555/Structure.lean`（`readPriceBiasUp_not_mirror`）。
在平端段 `flatSeg`（`entry = exit = 10`）及其对偶段 `dualSeg flatSeg` 上，
平端一律判向上的比较式两端均取 `.up`，与 `.up.flip` 不等。 -/
theorem readPriceBiasUp_not_mirror :
    (if flatSeg.exit < flatSeg.entry then Dir.down else Dir.up) = .up ∧
    (if (dualSeg flatSeg).exit < (dualSeg flatSeg).entry then Dir.down else Dir.up) = .up ∧
    Dir.up ≠ Dir.up.flip := by decide

/-- 测试夹具（来源独审 `More.lean` 的 `small`）：将单段 `s` 包装为深度 0 合法分解，供镜像反例使用。 -/
def smallDecomp (P : Type) [LinearOrder P] (s : Seg P) : Decomposition P :=
  let xs := [s]
  let l : StageLedger noCapRule 0 xs [0] := {
    validMarks := by simp
    price := fun i => DirectedEndpoints.fromSeg xs[i.val]
    legal := by simp
    completed := []
    aligned := by simp
    centers := []
    chronological := by simp
    actual := by simp
    respectsCuts := by simp
    accounts := by simp
    origin := 0
    originBounded := Nat.zero_le _
  }
  ⟨0, noCapRule, xs, [0], l, fun i => xs[i]?.map Seg.dir, by simp⟩

/-- 来源独审补证 `More.lean`（`Audit2555.More.biasNotMirror`）。
在成对合法镜像分解 `smallDecomp Int flatSeg` 与 `smallDecomp (OrderDual Int) (dualSeg flatSeg)` 上，
直接否证 `Chan.Proofs.DirectionReadersStructure.ReaderMirrorEquiv` 对 `readPriceBiasUp` 成立。
被排除的是不随镜像翻转的平端固定偏置，不是 C1 至 C9。 -/
theorem readPriceBiasUp_not_mirrorEquiv :
    ¬ ReaderMirrorEquiv (readPriceBiasUp (P := Int)) (readPriceBiasUp (P := OrderDual Int)) := by
  let a := smallDecomp Int flatSeg
  let b := smallDecomp (OrderDual Int) (dualSeg flatSeg)
  have h : IsDualDecomp a b := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro i; cases i <;> rfl
  intro he
  have hh := he a b h 0
  exact (by decide : readPriceBiasUp b 0 ≠ (readPriceBiasUp a 0).map Dir.flip) hh

end MirrorCounterexamples

section DepthZeroFlatCounterexample

def d0FlatSteps : List (Seg Int) :=
  [ ⟨.up, ⟨0, 10, by decide⟩, ⟨0, 0, le_rfl⟩, 0, 10, by decide, by decide⟩,
    ⟨.down, ⟨0, 10, by decide⟩, ⟨1, 1, le_rfl⟩, 10, 0, by decide, by decide⟩,
    ⟨.down, ⟨0, 10, by decide⟩, ⟨2, 2, le_rfl⟩, 0, 0, by decide, by decide⟩ ]

def d0FlatZ : Center Int := (Center.window? d0FlatSteps 0 3).get (by decide)

def d0FlatLed : StageLedger (sameLevelRule 0 noCapRule) 0 d0FlatSteps [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg d0FlatSteps[i.val]
  legal := by decide
  completed := []
  aligned := by decide
  centers := [d0FlatZ]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 0
  originBounded := by decide

def d0FlatDecomp : Decomposition Int :=
  ⟨0, sameLevelRule 0 noCapRule, d0FlatSteps, [0], d0FlatLed,
    fun i => d0FlatSteps[i]?.map Seg.dir, by intro _ _; rfl⟩

/-- 来源研究稿 `Research2555/Structure.lean`（`depth0_flat_price_ne_open`）。
在具体的深度 0 分解 `d0FlatDecomp`（其第 2 段构造为平端 `entry = exit = 0`）上，本定理核验 `depth = 0`、
第 2 段起笔与收笔为 `some .down`、净价为 `none`，且买侧切点 3 以起笔或收笔判断为真，以净价判断为假。 -/
theorem depth0_flat_price_ne_open :
    d0FlatDecomp.depth = 0 ∧
    readOpen d0FlatDecomp 2 = some .down ∧
    readClose d0FlatDecomp 2 = some .down ∧
    readPrice d0FlatDecomp 2 = none ∧
    oscillationPoint_open d0FlatDecomp .up 3 = true ∧
    oscillationPoint_close d0FlatDecomp .up 3 = true ∧
    oscillationPoint_price d0FlatDecomp .up 3 = false := by decide

end DepthZeroFlatCounterexample

section OddAndShortestBlockWitnesses

def odd3FlatBase : AltSeq Int := ⟨segsOfPathInt [10, 20, 5, 10], by decide⟩
def odd3FlatZig : Zigzag Int := ⟨odd3FlatBase, by decide⟩
def odd3FlatRow : CutChain odd3FlatBase.items.length := ⟨[0, 3], by decide, by decide, by decide⟩
def odd3FlatTower : LevelTower (sameLevelRule 0 noCapRule) .firstSegment odd3FlatBase :=
  ⟨⟨[odd3FlatRow], by decide⟩, by decide, by decide⟩

/-- 来源研究稿 `Research2555/Structure.lean`（`odd3_zigzag_flat_price_ne_open`）。
在 `sameLevelRule 0 noCapRule` 的规范塔上，3 段折线 `10, 20, 5, 10` 的奇数块起笔与收笔均为 `.up`，
净价方向为 `none`；表明奇数块仅保证起收相同，不保证净价同向，并与 3 段下界
`Chan.Proofs.DirectionReadersStructure.min_base_len_block_three` 配对。 -/
theorem odd3_zigzag_flat_price_ne_open :
    odd3FlatBase.items.length = 3 ∧
    ValidDecomp odd3FlatTower = true ∧ IsCanonical odd3FlatTower = true ∧
    (((odd3FlatTower.stages?).get (by decide)).2.items[0]?.map Seg.dir) = some .up ∧
    odd3FlatTower.closingDir? 1 0 = some .up ∧
    (((odd3FlatTower.stages?).get (by decide)).2.items[0]?.bind Seg.priceDir?) = none := by decide

def odd5OppBase : AltSeq Int := ⟨segsOfPathInt [20, 25, 10, 14, 11, 18, 16], by decide⟩
def odd5OppZig : Zigzag Int := ⟨odd5OppBase, by decide⟩
def odd5OppRow : CutChain odd5OppBase.items.length := ⟨[0, 5], by decide, by decide, by decide⟩
def ruleCNDef0 : BlockRule.{0} := carryNineRule CarryNineParams.default
def odd5OppTower : LevelTower ruleCNDef0 .firstSegment odd5OppBase :=
  ⟨⟨[odd5OppRow], by decide⟩, by decide, by decide⟩
def odd5OppStage := (odd5OppTower.stages?).get (by decide)

/-- 来源研究稿 `Research2555/Structure.lean`（`odd5_zigzag_lead_price_opp_open`）。
在默认 `carryNineRule` 与构造输入（端价 `20, 25, 10, 14, 11, 18, 16`、切点行 `[0, 5]`）构成的塔上，
本定理核验合法与规范性，以及第 0 粗段起笔与收笔为 `some .up`、净价方向为 `some .down`（与起收笔相反）。 -/
theorem odd5_zigzag_lead_price_opp_open :
    ValidDecomp odd5OppTower = true ∧ IsCanonical odd5OppTower = true ∧
    (odd5OppStage.2.items[0]?.map Seg.dir) = some .up ∧
    odd5OppTower.closingDir? 1 0 = some .up ∧
    (odd5OppStage.2.items[0]?.bind Seg.priceDir?) = some .down := by decide

def ruleSeedReq : BlockRule.{0} :=
  carryNineRule { CarryNineParams.default with timing := .seeded, entry := .requireEntry }

def even4All3Base : AltSeq Int := ⟨segsOfPathInt [5, 20, 12, 18, 5], by decide⟩
def even4All3Zig : Zigzag Int := ⟨even4All3Base, by decide⟩
def even4All3Row : CutChain even4All3Base.items.length := ⟨[0, 4], by decide, by decide, by decide⟩
def even4All3Tower : LevelTower ruleSeedReq .firstSegment even4All3Base :=
  ⟨⟨[even4All3Row], by decide⟩, by decide, by decide⟩

/-- 来源研究稿 `Research2555/Structure.lean`（`shortest4_all_three_distinct`）。
4 段规范塔（`[5, 20, 12, 18, 5]`）上起笔 `.up`、收笔 `.down`、净价 `none` 三者两两不同，
与 4 段下界 `Chan.Proofs.DirectionReadersStructure.min_base_len_open_ne_close_block` 配对。 -/
theorem shortest4_all_three_distinct :
    even4All3Base.items.length = 4 ∧
    ValidDecomp even4All3Tower = true ∧ IsCanonical even4All3Tower = true ∧
    (((even4All3Tower.stages?).get (by decide)).2.items[0]?.map Seg.dir) = some .up ∧
    even4All3Tower.closingDir? 1 0 = some .down ∧
    (((even4All3Tower.stages?).get (by decide)).2.items[0]?.bind Seg.priceDir?) = none := by decide

def even4OpenPriceBase : AltSeq Int := ⟨segsOfPathInt [4, 20, 12, 18, 5], by decide⟩
def even4OpenPriceZig : Zigzag Int := ⟨even4OpenPriceBase, by decide⟩
def even4OpenPriceRow : CutChain even4OpenPriceBase.items.length := ⟨[0, 4], by decide, by decide, by decide⟩
def even4OpenPriceTower : LevelTower ruleSeedReq .firstSegment even4OpenPriceBase :=
  ⟨⟨[even4OpenPriceRow], by decide⟩, by decide, by decide⟩

/-- 来源研究稿 `Research2555/Structure.lean`（`shortest4_open_eq_price_ne_close`）。
4 段规范塔（`[4, 20, 12, 18, 5]`）上起笔与净价同为 `.up`、收笔为 `.down`，
与 4 段下界 `Chan.Proofs.DirectionReadersStructure.min_base_len_open_ne_close_block` 配对。 -/
theorem shortest4_open_eq_price_ne_close :
    even4OpenPriceBase.items.length = 4 ∧
    ValidDecomp even4OpenPriceTower = true ∧ IsCanonical even4OpenPriceTower = true ∧
    (((even4OpenPriceTower.stages?).get (by decide)).2.items[0]?.map Seg.dir) = some .up ∧
    even4OpenPriceTower.closingDir? 1 0 = some .down ∧
    (((even4OpenPriceTower.stages?).get (by decide)).2.items[0]?.bind Seg.priceDir?) = some .up := by decide

end OddAndShortestBlockWitnesses

end ChanTest.Fm2555StructureWitnesses
