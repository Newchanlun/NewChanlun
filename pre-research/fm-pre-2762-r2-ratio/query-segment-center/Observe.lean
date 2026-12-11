import Rank
import ChanLab.Proved.Fin.Xidx.TwoCenters

namespace QSC
open Chan.Defs Chan.Defs.Base Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center
open ChanLab.Base ChanLab.Signal Chan.Proofs.InterfaceLaws QCert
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
structure Seen where
  rows : List CenterId
  branch : Option RelPos
  deriving DecidableEq
structure Signature where
  trace : List TraceRow
  full : Seen
  ended : Seen
  deriving DecidableEq

def segId (s : Seg P) : SegId := ⟨s.dir,s.source⟩
def traceRow (s : Segment P) : TraceRow := ⟨segId s.toSeg,s.firstPen,s.penSpan.last,s.endedBy⟩
def centerId (z : Center P) : CenterId := ⟨z.start,z.stop,z.cover.map segId,z.zSegs.map segId⟩
def selectRows (ss : List (Seg P)) (hi : Nat) : Seen :=
  let cs := greedyCenters .maxExt ss 0 hi
  ⟨cs.map centerId,match cs with | [a,b] => some (relPos a.zZone b.zZone) | _ => none⟩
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
  generalize greedyCenters .maxExt ss 0 hi = cs
  rcases cs with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩ <;> simp [relPos_mapEmb]

theorem trace_row_map (e : OrderEmb P Q) (s : Segment P) : traceRow (mapSegment e s) = traceRow s := by
  unfold traceRow
  rw [mapSegment_toSeg]; simp [segId,Seg.mapEmb,Segment.penSpan,mapSegment]

theorem signature_map (e : OrderEmb P Q) (cfg : SegRuleConfig) (start : Nat) (ps : List (Pen P)) :
    signature cfg start (ps.map (mapPen e)) = signature cfg start ps := by
  have h : traceRow ∘ mapSegment e = traceRow := funext (trace_row_map e)
  simp only [signature,segmentTrace_mapEmb,parseSegments_mapEmb,AltSeq.mapEmb,List.length_map,
    List.map_map,h,select_map]
  rfl

/-- 任意核准的一张票给出全窗、去开放尾两套真实读数；只需对有限秩模型跑后段。 -/
theorem ticket_sound [DecidableEq I] (t : I → Bar P) (p : InitIncludePolicy) (r : PenRule)
    (tie : PenTiePolicy) (js : List I) (log : Prog.Log (Query I)) (z : Ticket I)
    (cfg : SegRuleConfig) (start : Nat) (ok : validate t p r js log z = true) :
    signature cfg start (parsePens r (klineNormalize p (js.map t)) tie) =
      signature cfg start (assemble z.model) := by
  obtain ⟨e,he⟩ := validate_sound t p r tie js log z ok
  rw [he,signature_map]

def ModelSig (cfg : SegRuleConfig) (start : Nat) (z : Ticket I) :=
  signature cfg start (assemble z.model)

/-- 先在模型上核准共同读数，再在观察带上择一验票。两个市场可以命中不同模型。 -/
def familyCheck [DecidableEq I] (t : I → Bar P) (p : InitIncludePolicy) (r : PenRule)
    (js : List I) (log : Prog.Log (Query I)) (cfg : SegRuleConfig) (start : Nat)
    (models : List (Ticket I)) (want : Signature) : Bool :=
  models.all (fun z => decide (ModelSig cfg start z = want)) &&
  models.any (fun z => validate t p r js log z)

theorem family_sound [DecidableEq I] (t : I → Bar P) (p : InitIncludePolicy) (r : PenRule)
    (tie : PenTiePolicy) (js : List I) (log : Prog.Log (Query I)) (cfg : SegRuleConfig)
    (start : Nat) (models : List (Ticket I)) (want : Signature)
    (h : familyCheck t p r js log cfg start models want = true) :
    signature cfg start (parsePens r (klineNormalize p (js.map t)) tie) = want := by
  obtain ⟨ha,he⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨z,hz,hv⟩ := List.any_eq_true.mp he
  exact (ticket_sound t p r tie js log z cfg start hv).trans
    (of_decide_eq_true (List.all_eq_true.mp ha z hz))

theorem select_branch (ss : List (Seg ℚ)) (hi : Nat) :
    (selectRows ss hi).branch = ChanLab.Fin.Xidx.branch ss hi := by
  unfold selectRows ChanLab.Fin.Xidx.branch
  generalize greedyCenters .maxExt ss 0 hi = cs
  rcases cs with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩ <;> rfl

theorem native_branch (xs : List ℚ) :
    (signature .main 0 (ChanLab.Fin.Xidx.pens xs)).full.branch = ChanLab.Fin.Xidx.fullBranch xs := select_branch _ _

theorem native_ended_branch (xs : List ℚ) :
    (signature .main 0 (ChanLab.Fin.Xidx.pens xs)).ended.branch =
      ChanLab.Fin.Xidx.branch (ChanLab.Fin.Xidx.parse xs) (ChanLab.Fin.Xidx.stop xs .ended) := select_branch _ _
end QSC
