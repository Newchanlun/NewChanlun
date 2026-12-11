module

public import ChanLab.Proved.Signal.NT17Reversal.Signals

/-! # 同级下跌直接接上涨，共同端点却没有三类信号（#2763 NT-17）
`reversalCounterexample J` 同时给出反转、71 的无信号和两侧正控。价格取自合成逐笔带；
塔固定默认九段规则、首段方向粗化及最大延伸中枢认证。用 `positiveControl` 区分正式三卖
（深度 1 的 6 ↦ 52）、三买（14 ↦ 123）和底层类三。 -/

@[expose] public section

namespace ChanLab.Signal.NT17Reversal

open Chan.Defs Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal
open ChanLab.Tower ChanLab.Signal
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 4096

open Chan.Defs.Center Chan.Defs.Order Chan.Defs.Dynamics

/-- 深度 1、认证起点 0 的同一本账。 -/
def depthOne := (stageBook? 1 0).get (by decide +kernel)

def downBlock := depthOne.ledger.completed[0]'(by decide +kernel)
def upBlock := depthOne.ledger.completed[1]'(by decide +kernel)
def centerData (z : Center ℚ) :=
  (z.start,z.stop,z.core.lo,z.core.hi,z.zZone.hull.lo,z.zZone.hull.hi)

/-- 认证返回 depthOne。两个相邻完成块共享底层 71，均已确认；右界是 141。 -/
theorem adjacent : decomposition? 1 0 = some depthOne ∧
    depthOne.ledger.completed = [downBlock,upBlock] ∧
    (downBlock.first,downBlock.stop,upBlock.first,upBlock.stop) = (0,8,8,16) ∧
    (classifyTrend downBlock,classifyTrend upBlock) = (some .downtrend,some .uptrend) ∧
    downBlock.centers.map centerData = [(0,4,28,38,26,40),(4,8,6,10,5,10)] ∧
    upBlock.centers.map centerData = [(8,12,4,14,2,16),(12,16,32,36,32,37)] ∧
    depthOne.marks = [0,8,16] ∧ confirmedRow rule 1 depthOne.steps = [8,16] ∧
    rule.confirmed 1 depthOne.steps [] 0 8 = true ∧ rule.confirmed 1 depthOne.steps [0] 8 16 = true ∧
    depthOne.closingDir? 7 = some .down ∧ depthOne.steps[8]?.map (·.dir) = some .up ∧
    rawCut? 1 downBlock.stop = some 71 ∧ rawCut? 1 upBlock.first = some 71 ∧ rawCut? 1 upBlock.stop = some 141 := by
  constructor
  · have actual : canonicalTower? rule coarseDir base = some tower := canonical_tower.1
    have readBook : decomposition? 1 0 = stageBook? 1 0 := by simp [decompAtDepth?,actual]
    exact readBook.trans (Option.some_get _).symm
  · decide +kernel

def spanRead (s : Seg ℚ) : Nat × Nat × ℚ × ℚ × ℚ × ℚ :=
  (s.source.first,s.source.last,s.entry,s.exit,s.range.lo,s.range.hi)

theorem priceRead :
    (stageBook? 2 0).map (fun d => d.steps.map spanRead) =
      some [(0,71,40,2,2,40),(71,141,2,31,2,38)] ∧
    (∀ s ∈ depthOne.steps, DivGeometry.bounds? history s.source = some (s.range.lo,s.range.hi) ∧
      history[s.source.first]? = some s.entry ∧ history[s.source.last]? = some s.exit) := by
  decide +kernel

/-- p 是底摆界。两个同层相邻完成块在此衔接，前为下跌，后为上涨，两块尾均已确认。 -/
def ConfirmedDownUpAt (p : Nat) : Prop :=
  ∃ (m o : Nat) (d : Decomposition ℚ), decomposition? m o = some d ∧
    ∃ q ∈ d.ledger.completed.zip d.ledger.completed.tail,
      classifyTrend q.1 = some .downtrend ∧ classifyTrend q.2 = some .uptrend ∧
      q.1.stop = q.2.first ∧
      q.1.stop ∈ confirmedRow rule m d.steps ∧ q.2.stop ∈ confirmedRow rule m d.steps ∧
      rawCut? m q.1.stop = some p ∧ rawCut? m q.2.first = some p ∧
      ∃ e, rawCut? m q.2.stop = some e ∧ 0 < p ∧ p < e

/-- 深度 1 的 52 为正式三卖，123 为正式三买；深度 0 的两处仅是类三。 -/
theorem positiveControl :
    thirdPoint depthOne .down 6 = true ∧ isThirdSell depthOne 6 = true ∧ rawCut? 1 6 = some 52 ∧
    thirdPoint depthOne .up 14 = true ∧ isThirdBuy depthOne 14 = true ∧ rawCut? 1 14 = some 123 ∧
    (stageBook? 0 0).map (fun d => (isPseudoThirdSell d 32,isPseudoThirdBuy d 103)) = some (true,true) ∧
    (stageBook? 2 0).isSome = true := by decide +kernel

/-- 71 是已确认的跌转涨；同一力度下，52、123 能读到信号，71 的三个入口均未命中。 -/
theorem reversalCounterexample (J : StrengthJudge ℚ) :
    ConfirmedDownUpAt 71 ∧ ¬ SignalAt J 71 ∧ SignalAt J 52 ∧ SignalAt J 123 := by
  have realTurn : ConfirmedDownUpAt 71 := by
    refine ⟨1,0,depthOne,adjacent.1, (downBlock,upBlock),?_,?_⟩
    · rw [adjacent.2.1]; simp
    · refine ⟨?_,?_,?_,?_,?_,?_,?_,141,?_,by decide,by decide⟩ <;> decide +kernel
  refine ⟨realTurn, ?_, ?_, ?_⟩
  · rintro ⟨m,o,k,d,s,hd,hk,hs⟩
    obtain ⟨h₁,h₂,h₃⟩ := noSignal J s hd hk
    simp [h₁,h₂,h₃] at hs
  · exact ⟨1,0,6,depthOne,.down,adjacent.1,positiveControl.2.2.1,Or.inr (Or.inr positiveControl.1)⟩
  · exact ⟨1,0,14,depthOne,.up,adjacent.1,positiveControl.2.2.2.2.2.1,Or.inr (Or.inr positiveControl.2.2.2.1)⟩

/-- p 与调用方给定的 endRaw 均按底摆界编号。成功认证的有向趋势块可以取任一端。 -/
def TrendEndpointsCovered (J : StrengthJudge ℚ) (endRaw : Nat) : Prop :=
  ∀ (m o : Nat) (d : Decomposition ℚ), decomposition? m o = some d →
    ∀ c ∈ d.ledger.completed, (classifyTrend c = some .uptrend ∨ classifyTrend c = some .downtrend) →
    ∀ p, (rawCut? m c.first = some p ∨ rawCut? m c.stop = some p) →
      p ≠ 0 → p < endRaw → SignalAt J p

end ChanLab.Signal.NT17Reversal
