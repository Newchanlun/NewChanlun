module

public import ChanLab.Proved.Base.SegmentCertificate
public import ChanLab.Proved.Signal.OrderInvariance
import all ChanLab.Proved.Base.OrderInvariance

/-! 已验价档的读出：方向、原拍跨度、笔界、终止方式及全窗／去尾实选枢。分支不属于这个签名。 -/

@[expose] public section

namespace ChanLab.Base.SegmentCut
open Chan.Defs Chan.Defs.Base Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center
open ChanLab.Base ChanLab.Base.QueryCertificate ChanLab.Base.SegmentCertificate ChanLab.Signal Chan.Proofs.InterfaceLaws
variable {P Q I : Type} [LinearOrder P] [LinearOrder Q]

structure SegId where
  dir : Dir
  source : Span
  deriving DecidableEq
structure TraceRow where
  segment : SegId
  firstPen : Nat
  lastPen : Nat
  endedBy : Option SegTermKind
  deriving DecidableEq
structure CenterId where
  start : Nat
  stop : Nat
  cover : List SegId
  zSegs : List SegId
  deriving DecidableEq
/-- 无价格签名：技术段终止状态及两个窗口的真实选枢身份。 -/
structure Signature where
  trace : List TraceRow
  full : List CenterId
  ended : List CenterId
  deriving DecidableEq

def segId (s : Seg P) : SegId := ⟨s.dir,s.source⟩
def traceRow (s : Segment P) : TraceRow := ⟨segId s.toSeg,s.firstPen,s.penSpan.last,s.endedBy⟩
def centerId (z : Center P) : CenterId := ⟨z.start,z.stop,z.cover.map segId,z.zSegs.map segId⟩
def selectRows (ss : List (Seg P)) (hi : Nat) : List CenterId :=
  (greedyCenters .maxExt ss 0 hi).map centerId

def signature (cfg : SegRuleConfig) (start : Nat) (ps : List (Pen P)) : Signature :=
  let tr := segmentTrace cfg ps start
  let ss := (parseSegments cfg ps start).items
  ⟨tr.map traceRow, selectRows ss ss.length,
    selectRows ss (((tr.map (·.endedBy.isSome)).takeWhile id).length)⟩

theorem center_id_map (e : OrderEmb P Q) (z : Center P) :
    centerId (centerMapEmb e z) = centerId z := by
  simp only [centerId,centerMapEmb_start,centerMapEmb_stop,centerMapEmb_cover,zSegs_mapEmb,List.map_map]
  rfl

theorem select_map (e : OrderEmb P Q) (ss : List (Seg P)) (hi : Nat) :
    selectRows (ss.map (Seg.mapEmb e)) hi = selectRows ss hi := by
  simp only [selectRows,greedyCenters_mapEmb,List.map_map]
  have hc : centerId ∘ centerMapEmb e = centerId := funext (center_id_map e)
  rw [hc]
theorem trace_row_map (e : OrderEmb P Q) (s : Segment P) : traceRow (mapSegment e s) = traceRow s := by
  unfold traceRow
  rw [mapSegment_toSeg]; simp [segId,Seg.mapEmb,Segment.penSpan,mapSegment]

theorem signature_map (e : OrderEmb P Q) (cfg : SegRuleConfig) (start : Nat) (ps : List (Pen P)) :
    signature cfg start (ps.map (mapPen e)) = signature cfg start ps := by
  have h : traceRow ∘ mapSegment e = traceRow := funext (trace_row_map e)
  simp only [signature,segmentTrace_mapEmb,parseSegments_mapEmb,AltSeq.mapEmb,List.length_map,
    List.map_map,h,select_map]
  rfl

/-- 从既有有限价档的成功验票直接读出原生两窗签名。 -/
theorem rankedSignature (p : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (xs : List (Bar P)) (pen : Receipt xs.length) (z : RankTicket (Fin xs.length))
    {f : OrderEmb (Fin z.reps.length) P} (ok : rankEmbedding? p r xs pen z = some f)
    (cfg : SegRuleConfig) (start : Nat) :
    signature cfg start (parsePens r (klineNormalize p xs) tie) =
      signature cfg start (assemble z.model) := by
  rw [rankEmbedding_sound p r tie xs pen z ok, signature_map]

def modelSig (cfg : SegRuleConfig) (start : Nat) (z : RankTicket I) :=
  signature cfg start (assemble z.model)

end ChanLab.Base.SegmentCut
