module

public import ChanTest.Fm2555CasesWitnesses
public import ChanTest.Fm2555TrendReachabilityWitnesses
public import ChanTest.Fm2555CouplingWitnesses

/-!
# 独审矩阵核对、反侧全假、F2 第二层反例与独立历史检查（#2555，Refs #2570）

本模块收纳票 #2555 独审补证 `Probe.lean` 与 `Extra.lean` 中的七条回归与核对定理：

1. `ChanTest.Fm2555MatrixAndExtraWitnesses.probe_osc_grids`（来源 `Probe.lean` 的 `grids`）：
   在 10 段、11 段与两座 18 段规范塔上给出触边段与确认后继段（起、收、净）的 `3 × 3` 布尔矩阵。
2. `ChanTest.Fm2555MatrixAndExtraWitnesses.probe_conn_twoWindows`（来源 `Probe.lean` 的 `twoWindows`）：
   在 33 段与 49 段规范塔上给出 C1 至 C9 九项真值向量以及两座塔的实际中枢下标区间
   `[(0, 3), (5, 8)]` 与 `[(0, 4), (6, 9)]`。
3. `ChanTest.Fm2555MatrixAndExtraWitnesses.extra_negativeCases`（来源 `Extra.lean` 的 `negativeCases`）：
   三组价格、侧别与切点是构造选择，不是原文实例的复算，仅作回归。
   反侧分别有 7、7、8 项全假；033 的塔（`ChanTest.Fm2555CasesWitnesses.tower033_cn`）合法但非规范（`IsCanonical = false`）。
4. `ChanTest.Fm2555MatrixAndExtraWitnesses.extra_sellAbsent`（来源 `Extra.lean` 的 `sellAbsent`）：
   核验 10 段与 11 段三粗段账本卖侧七项全假、粗段数为 3，并核验两座 18 段塔第 3 粗段的起收净方向。
5. `ChanTest.Fm2555MatrixAndExtraWitnesses.extra_combinationTable`（来源 `Extra.lean` 的 `table`）：
   固定后继起笔、离开收笔时，六组连接段与触边段读法组合在五座账本上的可重复布尔表
   （不同账本上的读数不拼成同一切点的并发信号）。
6. `ChanTest.Fm2555MatrixAndExtraWitnesses.extra_f2Deep`（来源 `Extra.lean` 的 `f2Deep`）：
   `F2` 第二层反例。在规范塔 `ChanTest.Fm2555OscReachabilityWitnesses.tCN_sd_may_t` 第二层，
   底层真实收笔 `closingDir? 2 0` 为 `some .down`，而第 1 层末子段 2 起笔为 `some .up`、收笔为 `some .down`
   （说明若将收笔下沉为段字段，粗化必须递归传递末子段的收笔，而非末子段的起笔）；
   另确认偶数块 `dOscBlock` 段 2 上 C5（`readOpenPrice`）有值 `some .down`（非在一切偶数块上恒返回 `none`）。
7. `ChanTest.Fm2555MatrixAndExtraWitnesses.extra_independentHistory`（来源 `Extra.lean` 的 `independentHistory`）：
   核验 56 段极性见证中 `dLeavePolQ.steps[0]` 的 `(source.first, entry)` 为 `(0, 500)` 而 `hPol[0]` 为 `100`
   （两者非同一历史），且 `hPol.take 55` 上窗口 `[14, 30]` 与 `[51, 54]` 满足顶侧新高、不满足底侧新低。
-/

@[expose] public section

namespace ChanTest.Fm2555MatrixAndExtraWitnesses

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.DirectionReadersDefs
open ChanTest.Fm2555StructureWitnesses ChanTest.Fm2555OscReachabilityWitnesses
open ChanTest.Fm2555TrendReachabilityWitnesses ChanTest.Fm2555CasesWitnesses
open ChanTest.Fm2555CouplingWitnesses

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def acell (d : Decomposition Int) (r s : DirReader Int) : Bool × Bool :=
  (oscillationPointWith r d .up 3, confirmedOscBuyWith r s d 3)

def agrid (d : Decomposition Int) :=
  ([readOpen, readClose, readPrice] : List (DirReader Int)).map fun r =>
    ([readOpen, readClose, readPrice] : List (DirReader Int)).map fun s => acell d r s

def connNine (d : Decomposition Int) (cut : Nat) :=
  ([readOpen, readClose, readPrice, readOpenClose, readOpenPrice, readClosePrice, readAllThree] :
      List (DirReader Int)).map (fun r => firstPointConn r d trueJudge .up cut) ++
    [firstPoint_noConnDir d trueJudge .up cut, c9 d trueJudge .up cut]

/-- 来源独审补证 `Probe.lean`（`Audit2555.grids`）。
四座规范塔上触边段与确认后继段（起、收、净）的 `3 × 3` 在线与确认买矩阵。 -/
theorem probe_osc_grids :
    agrid dSLSearch0 =
      [[(false, false), (false, false), (false, false)],
       [(true, false), (true, false), (true, false)],
       [(true, false), (true, false), (true, false)]] ∧
    agrid dCN_cb_may_t = agrid dSLSearch0 ∧
    agrid dOscBlock =
      [[(true, false), (true, false), (true, false)],
       [(false, false), (false, false), (false, false)],
       [(true, false), (true, false), (true, false)]] ∧
    agrid dOscConfirm =
      [[(false, false), (false, false), (false, false)],
       [(true, true), (true, true), (true, true)],
       [(true, true), (true, true), (true, true)]] := by decide +kernel

/-- 来源独审补证 `Probe.lean`（`Audit2555.twoWindows`）。
33 段与 49 段规范塔在恒真力度判定下的 C1 至 C9 九项真值向量及两枢区间核对。 -/
theorem probe_conn_twoWindows :
    connNine dFP33_def 9 = [false, true, true, false, false, true, false, true, true] ∧
    connNine dConnOpenOnly 10 = [true, false, true, false, true, false, false, true, true] ∧
    dFP33_def.ledger.centers.map (fun z => (z.start, z.stop)) = [(0, 3), (5, 8)] ∧
    dConnOpenOnly.ledger.centers.map (fun z => (z.start, z.stop)) = [(0, 4), (6, 9)] := by decide +kernel

def sevenReaders : List (DirReader Int) :=
  [readOpen, readClose, readPrice, readOpenClose, readOpenPrice, readClosePrice, readAllThree]

def rOsc (d : Decomposition Int) (side : Dir) (cut : Nat) :=
  sevenReaders.map fun r => oscillationPointWith r d side cut

def rConn (d : Decomposition Int) (side : Dir) (cut : Nat) :=
  (sevenReaders.map fun r => firstPointConn r d trueJudge side cut) ++
    [firstPoint_noConnDir d trueJudge side cut]

/-- 来源独审补证 `Extra.lean`（`Audit2555.Extra.negativeCases`）。
三组价格、侧别与切点是构造选择，不是原文实例的复算，仅作回归。
反侧分别有 7、7、8 项全假；033 的塔（`tower033_cn`）合法但非规范（`IsCanonical = false`）。 -/
theorem extra_negativeCases :
    rOsc decomp054_d0 .up 4 = List.replicate 7 false ∧
    rOsc decomp054_d1 .down 4 = List.replicate 7 false ∧
    rConn decomp033_cn .down 9 = List.replicate 8 false ∧
    IsCanonical tower033_cn = false := by decide +kernel

/-- 来源独审补证 `Extra.lean`（`Audit2555.Extra.sellAbsent`）。
核验 10 段与 11 段三粗段账本卖侧七项全假，以及两座 18 段规范塔后继段 3 的起收净方向。 -/
theorem extra_sellAbsent :
    rOsc dSLSearch0 .down 3 = List.replicate 7 false ∧
    rOsc dCN_cb_may_t .down 3 = List.replicate 7 false ∧
    dSLSearch0.steps.length = 3 ∧ dCN_cb_may_t.steps.length = 3 ∧
    readOpen dOscBlock 3 = some .down ∧ readClose dOscBlock 3 = some .down ∧ readPrice dOscBlock 3 = some .down ∧
    readOpen dOscConfirm 3 = some .up ∧ readClose dOscConfirm 3 = some .up ∧ readPrice dOscConfirm 3 = some .up := by
  decide +kernel

/-- 六行组合对照表构造器：固定后继起笔、离开收笔，分别在五座独立账本上求值。 -/
def comboLine (a : DirReader Int) (b : DirReader Int) (noGate := false) : List Bool :=
  let fp := fun d c => if noGate then firstPoint_noConnDir d trueJudge .up c else firstPointConn a d trueJudge .up c
  [fp dFP33_def 9, fp dConnOpenOnly 10, oscillationPointWith b dOscBlock .up 3,
   confirmedOscBuyWith b readOpen dOscBlock 3, oscillationPointWith b dOscConfirm .up 3,
   confirmedOscBuyWith b readOpen dOscConfirm 3, oscillationPointWith b decompSL0Flat .up 3,
   oscillationPointWith b decompSL0Flat .down 3]

def comboSix :=
  [comboLine readOpen readOpen, comboLine readClose readClose, comboLine readPrice readPrice,
   comboLine readClose readClose true, comboLine readClose readPrice true,
   comboLine readClosePrice readClosePrice]

/-- 来源独审补证 `Extra.lean`（`Audit2555.Extra.table`）。
六组连接段与触边段读法在五座独立账本上的布尔对照表。 -/
theorem extra_combinationTable :
    comboSix =
      [[false, true, true, false, false, false, true, false],
       [true, false, false, false, true, true, true, false],
       [true, true, true, false, true, true, false, false],
       [true, true, false, false, true, true, true, false],
       [true, true, true, false, true, true, false, false],
       [true, false, false, false, true, true, false, false]] := by decide +kernel

/-- 来源独审补证 `Extra.lean`（`Audit2555.Extra.f2Deep`）。
`F2` 第二层反例（规范塔第二层真收为 `.down` 而末子段起笔为 `.up`），并确认偶数块上 `readOpenPrice` 可返回有值。 -/
theorem extra_f2Deep :
    tCN_sd_may_t.closingDir? 2 0 = some .down ∧
    readOpen dCN_sd_may_t 2 = some .up ∧ readClose dCN_sd_may_t 2 = some .down ∧
    readOpenPrice dOscBlock 2 = some .down := by decide +kernel

/-- 来源独审补证 `Extra.lean`（`Audit2555.Extra.independentHistory`）。
核验 56 段极性见证中 `dLeavePolQ` 首段端价（500）与 `hPol[0]`（100）不属于同一历史，
以及 `hPol.take 55` 上窗口 `[14, 30]` 与 `[51, 54]` 创新高而不创新低。 -/
theorem extra_independentHistory :
    dLeavePolQ.steps[0]?.map (fun s => (s.source.first, s.entry)) = some (0, 500) ∧
    hPol[0]? = some 100 ∧
    Chan.Defs.Dynamics.MakesNewExtreme (hPol.take 55) .up ⟨14, 30, by decide⟩ ⟨51, 54, by decide⟩ = true ∧
    Chan.Defs.Dynamics.MakesNewExtreme (hPol.take 55) .down ⟨14, 30, by decide⟩ ⟨51, 54, by decide⟩ = false := by
  decide +kernel

end ChanTest.Fm2555MatrixAndExtraWitnesses
