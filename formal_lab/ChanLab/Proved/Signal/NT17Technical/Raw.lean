module

public import ChanLab.Proved.Signal.NT17Technical.Tape
import ChanLab.Proved.Signal.NT17Technical.Proof.Edges
import ChanLab.Proved.Signal.NT17Technical.Proof.Trace
import Chan.Proofs.PenInvariantsUniqueness
import Chan.Proofs.KlineBasics
import Chan.Proofs.AltBasics

/-! # 从原 K 的正式包含、旧笔和主特征序列恢复整个技术段底座 -/
namespace ChanLab.Signal.NT17Technical
open Chan.Defs Chan.Defs.Base Chan.Defs.Alt
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 4096

private def connect : List (LocalFractal ℚ) → List (Pen ℚ)
  | [] => []
  | a :: xs => connectPivots ⟨a,none,by simp⟩ xs

private def project (t : List (Segment ℚ)) : List (Seg ℚ) :=
  let items := match t.map Segment.toSeg with
    | [] => []
    | s :: ss => (parseSegments.go s.dir (s :: ss)).1.items
  items.take (t.takeWhile (·.endedBy.isSome)).length

/-- 终止前缀逐字段等于证书。另保留完整 trace 的终止原因和开放尾的笔窗、原 K 窗。 -/
public theorem parseReadout :
    closed quotes = base ∧
    ((norm quotes).length, (scanLocalFractals (norm quotes)).length, (pens quotes).length) = (1709,427,426) ∧
    (trace quotes).map (·.endedBy) = List.replicate 141 (some .noGap) ++ [none] ∧
    (trace quotes).getLast?.map (fun s =>
      (s.penSpan.first,s.penSpan.last,s.toSeg.source.first,s.toSeg.source.last,
        s.toSeg.dir,s.toSeg.entry,s.toSeg.exit)) = some (423,425,1696,1708,.up,31,32) := by
  have normEq : norm quotes = Proof.bars := by decide +kernel
  have scanEq : scanLocalFractals Proof.bars = Proof.fs := by decide +kernel
  have free : IsInclusionFree Proof.bars := by
    rw [← normEq]
    exact Chan.Proofs.KlineBasics.klineNormalize_inclusionFree _ _
  have chain : (scanLocalFractals Proof.bars).IsChain (ValidPenPair oldPenRule Proof.bars) := by
    rw [scanEq]; exact Proof.fullChain
  have pivots : penPivots oldPenRule Proof.bars .preferEarlier = Proof.fs :=
    ((Chan.Proofs.PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule
      oldPenRule Proof.bars free chain).2.2.2 .preferEarlier).trans scanEq
  have parseConnect (bs : List (MergedBar ℚ)) :
      parsePens oldPenRule bs = connect (penPivots oldPenRule bs .preferEarlier) := by
    unfold parsePens
    cases penPivots oldPenRule bs .preferEarlier <;> rfl
  have connected : connect Proof.fs = Proof.ps0 := by decide +kernel
  have pensEq : pens quotes = Proof.ps0 :=
    (congrArg (fun bs => parsePens oldPenRule bs) normEq).trans
      ((parseConnect _).trans ((congrArg connect pivots).trans connected))
  have traceEq : trace quotes = Proof.gs0 :=
    (congrArg (fun ps => segmentTrace .main ps 0) pensEq).trans Proof.fullTrace
  refine ⟨?_, ?_, ?_, ?_⟩
  · have output (q : List ℚ) : (closed q).items = project (trace q) := by
      change ((parseSegments .main (pens q) 0).items.take _) = project (segmentTrace .main (pens q) 0)
      unfold parseSegments project
      cases (segmentTrace .main (pens q) 0).map Segment.toSeg <;> rfl
    have cert : project Proof.gs0 = base.items := by decide +kernel
    exact Chan.Proofs.AltBasics.altSeq_ext ((output quotes).trans ((congrArg project traceEq).trans cert))
  · rw [normEq, scanEq, pensEq]; decide +kernel
  · rw [traceEq]; decide +kernel
  · rw [traceEq]; decide +kernel

/-- 只由冻结原 K 解析，调用方无须提交底座相等的假设。 -/
public theorem rawToCert : closed quotes = base := parseReadout.1
open NT17Reversal (history)

/-- 不插值，直接把旧报价当点 K，只有一条开放段。 -/
public theorem original143 :
    history.length = 143 ∧ (norm history).length = 143 ∧
    (scanLocalFractals (norm history)).length = 141 ∧ (pens history).length = 11 ∧
    ((trace history).map fun s => (s.toSeg.source.first,s.toSeg.source.last,s.endedBy.isSome,
      s.toSeg.entry,s.toSeg.exit)) = [(1,138,false,26,35)] ∧ (closed history).items = [] := by decide +kernel

/-- 正价带的唯一最低点在原 K 第 856 拍。 -/
public theorem rawLow :
    quotes.length = 1710 ∧ quotes.all (0 < ·) = true ∧
    (quotes.zipIdx.filter (fun (v,_) => v ≤ 2)) = [(2,856)] ∧
    quotes.extract 855 858 = [131/64,2,175/32] := by decide +kernel
end ChanLab.Signal.NT17Technical
