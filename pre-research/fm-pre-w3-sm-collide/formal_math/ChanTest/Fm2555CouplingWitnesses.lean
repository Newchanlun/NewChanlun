module

public import Chan.Defs.Level.CarryNine
public import Chan.Defs.Level.Canonical
public import Chan.Defs.Dynamics.Divergence
public import ChanTest.Fm2555OscReachabilityWitnesses

/-!
# 塔接缝耦合、连接段反向分歧与离开段极性错配见证（#2555，Refs #2570）

本模块收纳票 #2555 研究稿 `Consistency.lean` 与独审补证 `Next.lean` 中的四条具体见证：

1. `ChanTest.Fm2555CouplingWitnesses.osc_open_blocks_confirmed_witness`：
   两座 18 段规范塔（`tOscBlock` 与 `tOscConfirm`）。前者上主干在线震荡买为真、后继段存在，
   而主干确认版因后继段起笔方向为 `.down` 为假；后者上主干起笔在线为假、收笔在线为真，
   且触边取收笔或净价配后继起笔的确认买均为真。
2. `ChanTest.Fm2555CouplingWitnesses.osc_next_restore_23segs`（来源独审 `Next.lean`）：
   23 段共端折线规范塔（构造切点行 `[0, 3, 6, 14, 22]`，切点 `cut = 3`），保持在线起笔震荡买为真不动，
   主干确认版（后继读起笔）为假，仅将确认版后继读法改为收笔或净价即变为真（且双净价也为真），
   证明偶数触边块上在线真而确认假的矛盾也可从后继读法一头消除。
3. `ChanTest.Fm2555CouplingWitnesses.conn_open_price_vs_close_witness`：
   49 段规范塔（两枢下标区间 `[(0, 4), (6, 9)]` 另由 `ChanTest.Fm2555MatrixAndExtraWitnesses.probe_conn_twoWindows` 核验），
   在该见证的买侧切点 10，恒真力度下，以起笔、净价、起价一致或 C8 判定的一买为真，以收笔、C4、C6、C7 判定的一买为假
   （同一历史绑定 `DivFrame` 接主干真实 `divJudge` 的核验见
   `ChanTest.Fm2555BridgeFramesWitnesses.P49.verified_t`）。
4. `ChanTest.Fm2555CouplingWitnesses.leave_open_vs_divJudge_polarity_witness`：
   56 段有理价规范塔与独立价表 `hPol`。**口径限定**：本见证中传入 `divJudge` 的价格表 `hPol`
   与粗段分解 `dLeavePolQ` 的端价**不是同一历史**（`ChanTest.Fm2555MatrixAndExtraWitnesses.extra_independentHistory`
   已核验 `dLeavePolQ.steps[0]` 起点端价为 500 而 `hPol[0] = 100`），因此本见证只说明
   离开段改读起笔时与主干 `divJudge`（按收笔取极性）在**函数输入上的极性错配**，
   不是同一历史绑定 `DivFrame` 上的行情反例。
-/

@[expose] public section

namespace ChanTest.Fm2555CouplingWitnesses

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Dynamics
open Chan.Proofs.DirectionReadersDefs ChanTest.Fm2555StructureWitnesses
open ChanTest.Fm2555OscReachabilityWitnesses

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-! ### 1. 18 段规范塔：在线震荡买与确认版震荡买对照 -/

def pathOscBlock : List Int :=
  [ 40, 28, 36, 22,
    25, 20, 38,
    26, 34, 28, 32, 18, 24, 16, 21,
    19, 24, 16,
    17 ]

def baseOscBlock : AltSeq Int := ⟨segsOfPathInt pathOscBlock, by decide⟩
def zigOscBlock : Zigzag Int := ⟨baseOscBlock, by decide⟩
def rowOscBlock : CutChain baseOscBlock.items.length := ⟨[0, 3, 6, 14, 17], by decide, by decide, by decide⟩
def tOscBlock : LevelTower rCN_cb_may_t .firstSegment baseOscBlock :=
  ⟨⟨[rowOscBlock], by decide⟩, by decide, by decide⟩
def dOscBlock : Decomposition Int :=
  (mkOscDecomp rCN_cb_may_t baseOscBlock tOscBlock (by decide) (by decide)).get (by decide)

def pathOscConfirm : List Int :=
  [ 10, 18, 14, 22,
    20, 21, 10,
    18, 12, 16, 13, 20, 17, 21, 6,
    10, 8, 12,
    11 ]

def baseOscConfirm : AltSeq Int := ⟨segsOfPathInt pathOscConfirm, by decide⟩
def zigOscConfirm : Zigzag Int := ⟨baseOscConfirm, by decide⟩
def rowOscConfirm : CutChain baseOscConfirm.items.length := ⟨[0, 3, 6, 14, 17], by decide, by decide, by decide⟩
def tOscConfirm : LevelTower rCN_cb_may_t .firstSegment baseOscConfirm :=
  ⟨⟨[rowOscConfirm], by decide⟩, by decide, by decide⟩
def dOscConfirm : Decomposition Int :=
  (mkOscDecomp rCN_cb_may_t baseOscConfirm tOscConfirm (by decide) (by decide)).get (by decide)

/-- 来源研究稿 `Research2555/Consistency.lean`（`osc_open_blocks_confirmed_witness`）。
18 段规范塔 `tOscBlock` 上主干在线震荡买为真、后继段存在而主干确认版为假；
对照 18 段规范塔 `tOscConfirm` 上主干起笔在线为假、收笔在线为真，且触边取收笔或净价配后继起笔的确认买均为真。 -/
theorem osc_open_blocks_confirmed_witness :
    (baseOscBlock.items.length = 18 ∧
      ValidDecomp tOscBlock = true ∧ IsCanonical tOscBlock = true ∧
      readOpen dOscBlock 2 = some .down ∧ readClose dOscBlock 2 = some .up ∧
      readPrice dOscBlock 2 = some .down ∧ readOpen dOscBlock 3 = some .down ∧
      isOscillationBuy dOscBlock 3 = true ∧
      (dOscBlock.steps[3]?).isSome = true ∧
      isConfirmedOscillationBuy dOscBlock 3 = false ∧
      oscillationPoint_close dOscBlock .up 3 = false) ∧
    (baseOscConfirm.items.length = 18 ∧
      ValidDecomp tOscConfirm = true ∧ IsCanonical tOscConfirm = true ∧
      readOpen dOscConfirm 2 = some .up ∧ readClose dOscConfirm 2 = some .down ∧
      readPrice dOscConfirm 2 = some .down ∧ readOpen dOscConfirm 3 = some .up ∧
      isOscillationBuy dOscConfirm 3 = false ∧
      oscillationPoint_close dOscConfirm .up 3 = true ∧
      confirmedOscBuyWith readClose readOpen dOscConfirm 3 = true ∧
      confirmedOscBuyWith readPrice readOpen dOscConfirm 3 = true) := by decide

/-! ### 2. 23 段规范塔：保持在线起笔不动、仅改确认后继读法恢复确认（来源独审 `Next.lean`） -/

def pathOscNext23 : List Int :=
  [40, 28, 36, 22, 25, 20, 38, 26, 34, 28, 32, 18, 24, 16, 21, 13, 19, 15, 18, 11, 14, 10, 22, 0]
def baseOscNext23 : AltSeq Int := ⟨segsOfPathInt pathOscNext23, by decide⟩
def zigOscNext23 : Zigzag Int := ⟨baseOscNext23, by decide⟩
def rowOscNext23 : CutChain baseOscNext23.items.length := ⟨[0, 3, 6, 14, 22], by decide, by decide, by decide⟩
def tOscNext23 : LevelTower rCN_cb_may_t .firstSegment baseOscNext23 :=
  ⟨⟨[rowOscNext23], by decide⟩, by decide, by decide⟩
def dOscNext23 : Decomposition Int :=
  (mkOscDecomp rCN_cb_may_t baseOscNext23 tOscNext23 (by decide) (by decide)).get (by decide)

/-- 来源独审补证 `Next.lean`（`Audit2555.Next.restore`）。
23 段共端折线规范塔上，`cut = 3` 处在线起笔震荡买为真、主干确认版（后继起笔）为假，
而保持在线读法不动、仅将后继读法改为收笔或净价即可使确认买变为真（双净价亦为真）。 -/
theorem osc_next_restore_23segs :
    baseOscNext23.items.length = 23 ∧ ValidDecomp tOscNext23 = true ∧ IsCanonical tOscNext23 = true ∧
    readOpen dOscNext23 2 = some .down ∧ readClose dOscNext23 2 = some .up ∧ readPrice dOscNext23 2 = some .down ∧
    readOpen dOscNext23 3 = some .down ∧ readClose dOscNext23 3 = some .up ∧ readPrice dOscNext23 3 = some .up ∧
    oscillationPoint_open dOscNext23 .up 3 = true ∧ isConfirmedOscillationBuy dOscNext23 3 = false ∧
    confirmedOscBuyWith readOpen readClose dOscNext23 3 = true ∧
    confirmedOscBuyWith readOpen readPrice dOscNext23 3 = true ∧
    confirmedOscBuyWith readPrice readPrice dOscNext23 3 = true := by decide +kernel

/-! ### 3. 49 段规范塔：连接段读起笔与净价为真而读收笔为假 -/

def pathConnOpenOnly : List Int :=
  [ 500, 560, 510, 550, 448,
    480, 456, 490,
    484, 488, 448,
    460, 450, 456, 440,
    445, 350, 442, 355, 441, 358, 440, 360, 441,
    340, 420, 360, 400, 200, 280, 180, 210,
    208, 209, 140,
    152, 144, 150, 146, 162, 154, 164, 142,
    148, 143, 176,
    160, 445, 80,
    100 ]

def baseConnOpenOnly : AltSeq Int := ⟨segsOfPathInt pathConnOpenOnly, by decide⟩
def zigConnOpenOnly : Zigzag Int := ⟨baseConnOpenOnly, by decide⟩
def rowConnOpenOnly_0 : CutChain baseConnOpenOnly.items.length :=
  ⟨[0, 4, 7, 10, 14, 23, 31, 34, 42, 45, 48], by decide, by decide, by decide⟩
def rowConnOpenOnly_1 : CutChain baseConnOpenOnly.items.length :=
  ⟨[0, 48], by decide, by decide, by decide⟩
def tConnOpenOnly : LevelTower rCN_cb_may_t .firstSegment baseConnOpenOnly :=
  ⟨⟨[rowConnOpenOnly_0, rowConnOpenOnly_1], by decide⟩, by decide, by decide⟩

/-- 测试夹具：由输入 49 段塔构造深度 1 完成块 `[0, 10)` 与两枢 `[0, 4)`、`[6, 9)` 的分解；
仅构造分解，本身不保证 `ValidDecomp` 或 `IsCanonical`（具体输入在对应见证定理中另行核验）。 -/
def mkFP10Int (t : LevelTower rCN_cb_may_t .firstSegment baseConnOpenOnly)
    (hs : t.stages?.isSome = true)
    (hl : 1 < ((t.stages?).get hs).1.length)
    (hleg : (rCN_cb_may_t.rank 1 (((t.stages?).get hs).1[1]'hl).1.items [] 0 10).isSome = true) :
    Option (Decomposition Int) :=
  let xs := (((t.stages?).get hs).1[1]'hl).1.items
  if ha : (Center.window? xs 0 4).isSome ∧ (Center.window? xs 6 9).isSome then
    let cA := (Center.window? xs 0 4).get ha.1
    let cB := (Center.window? xs 6 9).get ha.2
    if hfin : (0 < 10 ∧ 10 ≤ xs.length) ∧
        (∀ z ∈ [cA, cB], 0 ≤ z.start ∧ z.stop ≤ 10 ∧ xs.extract z.start z.stop = z.cover) ∧
        ([cA, cB] : List (Center Int)).Pairwise (fun a b => a.stop ≤ b.start) ∧
        (∀ i ∈ List.range 10, 0 ≤ i → i + 3 ≤ 10 → CanSeedCenter xs i = true →
          ([cA, cB] : List (Center Int)).any (fun z => decide (i < z.stop ∧ z.start < i + 3)) = true) then
      let f : Finished xs := ⟨0, 10, hfin.1, [cA, cB], hfin.2.1, hfin.2.2.1, hfin.2.2.2⟩
      let led : StageLedger rCN_cb_may_t 1 xs [0, 10] := {
        validMarks := ⟨by simp, by decide, by intro j hj; simp at hj; rcases hj with rfl | rfl <;> omega⟩
        price := fun i => DirectedEndpoints.fromSeg xs[i.val]
        legal := by
          intro p hp
          have heq : p = ((0, 10), 0) := by simpa using hp
          subst heq; simpa using hleg
        completed := [f]
        aligned := by simp [f]
        centers := [cA, cB]
        chronological := hfin.2.2.1
        actual := by
          intro z hz
          have h := hfin.2.1 z hz
          exact ⟨le_trans h.2.1 hfin.1.2, h.2.2⟩
        respectsCuts := by
          intro z hz j hj
          have h := hfin.2.1 z hz
          simp at hj
          rcases hj with rfl | rfl
          · exact Or.inl h.1
          · exact Or.inr h.2.1
        accounts := by
          intro b hb
          simp at hb; subst hb
          have h1 := hfin.2.1 cA (by simp)
          have h2 := hfin.2.1 cB (by simp)
          simp [f, h1.2.1, h2.2.1]
        origin := 10
        originBounded := hfin.1.2
      }
      Decomposition.ofTowerStage? t 1 fun ys ms =>
        if h1 : ys = xs then if h2 : ms = [0, 10] then some (h1 ▸ h2 ▸ led) else none else none
    else none
  else none

def dConnOpenOnly := (mkFP10Int tConnOpenOnly (by decide) (by decide) (by decide)).get (by decide)

/-- 来源研究稿 `Research2555/Consistency.lean`（`conn_open_price_vs_close_witness`）。
在该 49 段见证的买侧切点 10，恒真力度下，以起笔、净价、起价一致或 C8 判定的一买为真，
以收笔、C4、C6、C7 判定的一买为假（同时核验长度 49、合法与规范性，以及段 4 与段 5 的起收净读数）。 -/
theorem conn_open_price_vs_close_witness :
    baseConnOpenOnly.items.length = 49 ∧
    ValidDecomp tConnOpenOnly = true ∧ IsCanonical tConnOpenOnly = true ∧
    readOpen dConnOpenOnly 4 = some .up ∧ readClose dConnOpenOnly 4 = some .up ∧ readPrice dConnOpenOnly 4 = some .up ∧
    readOpen dConnOpenOnly 5 = some .down ∧ readClose dConnOpenOnly 5 = some .up ∧ readPrice dConnOpenOnly 5 = some .down ∧
    firstPoint_open dConnOpenOnly trueJudge .up 10 = true ∧
    firstPoint_close dConnOpenOnly trueJudge .up 10 = false ∧
    firstPoint_price dConnOpenOnly trueJudge .up 10 = true ∧
    firstPoint_openClose dConnOpenOnly trueJudge .up 10 = false ∧
    firstPoint_openPrice dConnOpenOnly trueJudge .up 10 = true ∧
    firstPoint_closePrice dConnOpenOnly trueJudge .up 10 = false ∧
    firstPoint_allThree dConnOpenOnly trueJudge .up 10 = false ∧
    firstPoint_noConnDir dConnOpenOnly trueJudge .up 10 = true := by decide +kernel

/-! ### 4. 56 段规范塔与独立价表：函数输入上的离开段与 `divJudge` 极性错配 -/

/-- 测试夹具：恒等价格势（供 56 段极性错配见证的 `divJudge` 使用）。 -/
def pricePot : CausalPotential := ⟨fun _ x => x⟩
/-- 测试夹具：端点差力度配方（供 56 段极性错配见证的 `divJudge` 使用）。 -/
def dispRecipe : ForceRecipe := ⟨pricePot, .endpointDiff, .interiorOnly⟩

def pathLeavePolQ : List ℚ :=
  [ 500, 560, 510, 550, 448,
    480, 456, 490,
    484, 488, 448,
    460, 450, 456, 440,
    445, 350, 442, 355, 441, 358, 440, 360, 441,
    340, 420, 360, 400, 200, 280, 180, 210,
    208, 209, 165,
    171, 166, 170, 167, 177, 172, 179, 142,
    170, 144, 168, 145, 166, 146, 164, 147, 158,
    154, 445, 80, 160,
    159 ]

def baseLeavePolQ : AltSeq ℚ := ⟨segsOfPathRat pathLeavePolQ, by decide⟩
def rowLeavePol_0 : CutChain baseLeavePolQ.items.length :=
  ⟨[0, 4, 7, 10, 14, 23, 31, 34, 42, 51, 55], by decide, by decide, by decide⟩
def rowLeavePol_1 : CutChain baseLeavePolQ.items.length :=
  ⟨[0, 55], by decide, by decide, by decide⟩
def rCN_Q : BlockRule.{0} := carryNineRule CarryNineParams.default
def tLeavePolQ : LevelTower rCN_Q .firstSegment baseLeavePolQ :=
  ⟨⟨[rowLeavePol_0, rowLeavePol_1], by decide⟩, by decide, by decide⟩

/-- 测试夹具：由输入 56 段有理价塔构造深度 1 完成块 `[0, 10)` 与两枢 `[0, 4)`、`[6, 9)` 的分解；
仅构造分解，本身不保证 `ValidDecomp` 或 `IsCanonical`（具体输入在对应见证定理中另行核验）。 -/
def mkFP10Q (t : LevelTower rCN_Q .firstSegment baseLeavePolQ)
    (hs : t.stages?.isSome = true)
    (hl : 1 < ((t.stages?).get hs).1.length)
    (hleg : (rCN_Q.rank 1 (((t.stages?).get hs).1[1]'hl).1.items [] 0 10).isSome = true) :
    Option (Decomposition ℚ) :=
  let xs := (((t.stages?).get hs).1[1]'hl).1.items
  if ha : (Center.window? xs 0 4).isSome ∧ (Center.window? xs 6 9).isSome then
    let cA := (Center.window? xs 0 4).get ha.1
    let cB := (Center.window? xs 6 9).get ha.2
    if hfin : (0 < 10 ∧ 10 ≤ xs.length) ∧
        (∀ z ∈ [cA, cB], 0 ≤ z.start ∧ z.stop ≤ 10 ∧ xs.extract z.start z.stop = z.cover) ∧
        ([cA, cB] : List (Center ℚ)).Pairwise (fun a b => a.stop ≤ b.start) ∧
        (∀ i ∈ List.range 10, 0 ≤ i → i + 3 ≤ 10 → CanSeedCenter xs i = true →
          ([cA, cB] : List (Center ℚ)).any (fun z => decide (i < z.stop ∧ z.start < i + 3)) = true) then
      let f : Finished xs := ⟨0, 10, hfin.1, [cA, cB], hfin.2.1, hfin.2.2.1, hfin.2.2.2⟩
      let led : StageLedger rCN_Q 1 xs [0, 10] := {
        validMarks := ⟨by simp, by decide, by intro j hj; simp at hj; rcases hj with rfl | rfl <;> omega⟩
        price := fun i => DirectedEndpoints.fromSeg xs[i.val]
        legal := by
          intro p hp
          have heq : p = ((0, 10), 0) := by simpa using hp
          subst heq; simpa using hleg
        completed := [f]
        aligned := by simp [f]
        centers := [cA, cB]
        chronological := hfin.2.2.1
        actual := by
          intro z hz
          have h := hfin.2.1 z hz
          exact ⟨le_trans h.2.1 hfin.1.2, h.2.2⟩
        respectsCuts := by
          intro z hz j hj
          have h := hfin.2.1 z hz
          simp at hj
          rcases hj with rfl | rfl
          · exact Or.inl h.1
          · exact Or.inr h.2.1
        accounts := by
          intro b hb
          simp at hb; subst hb
          have h1 := hfin.2.1 cA (by simp)
          have h2 := hfin.2.1 cB (by simp)
          simp [f, h1.2.1, h2.2.1]
        origin := 10
        originBounded := hfin.1.2
      }
      Decomposition.ofTowerStage? t 1 fun ys ms =>
        if h1 : ys = xs then if h2 : ms = [0, 10] then some (h1 ▸ h2 ▸ led) else none else none
    else none
  else none

def dLeavePolQ := (mkFP10Q tLeavePolQ (by decide) (by decide) (by decide)).get (by decide)

/-- 独立构造的价格表（长度 56），与 `dLeavePolQ` 的粗段端价不是同一历史。 -/
def hPol : List ℚ :=
  List.replicate 14 100 ++
  [100] ++ List.replicate 15 150 ++ [300] ++
  List.replicate 20 200 ++
  [300, 350, 320, 330, 330]

/-- 来源研究稿 `Research2555/Consistency.lean`（`leave_open_vs_divJudge_polarity_witness`）。
56 段有理价规范塔 `tLeavePolQ` 上离开段 9 起笔 `.down`、收笔 `.up`。
注意：`hPol` 与 `dLeavePolQ` 的粗段端价不是同一历史（见
`ChanTest.Fm2555MatrixAndExtraWitnesses.extra_independentHistory`）；
本定理仅展示函数输入上的极性错配：当 `firstPointWith` 离开段改读 `readOpen` 而 `divJudge` 按主干读
`closingDir?` 时，买侧在 `hPol` 上求值为 `true`，而离开段读收笔的 `firstPoint_open` 为 `false`。 -/
theorem leave_open_vs_divJudge_polarity_witness :
    baseLeavePolQ.items.length = 56 ∧
    ValidDecomp tLeavePolQ = true ∧ IsCanonical tLeavePolQ = true ∧
    readOpen dLeavePolQ 9 = some .down ∧
    dLeavePolQ.closingDir? 9 = some .up ∧
    firstPointWith readOpen readOpen dLeavePolQ (divJudge dispRecipe .strict hPol) .up 10 = true ∧
    firstPoint_open dLeavePolQ (divJudge dispRecipe .strict hPol) .up 10 = false := by decide +kernel

end ChanTest.Fm2555CouplingWitnesses
