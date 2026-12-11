module

public import ChanLab.Proved.Base.QueryCertificate

/-! 技术段的两种验票器共用原笔入口。报价槽同时指定高低侧和窗内原拍。 -/

@[expose] public section

namespace ChanLab.Base.SegmentCertificate
open Chan.Defs.Order Chan.Defs.Base ChanLab.Base.QueryCertificate

abbrev Slot (I : Type) := Side × I
def slotPrice {I P : Type} [LinearOrder P] (t : I → Bar P) (s : Slot I) := price t s.1 s.2

/-- 同一张笔票：只有完整候选链获收才把源键交给下游。 -/
def penKeys? {P : Type} [LinearOrder P] (p : InitIncludePolicy) (r : PenRule)
    (xs : List (Bar P)) (ticket : Receipt xs.length) :=
  (Prog.verify (oracle xs.get) (readyQ p r (List.finRange xs.length)) ticket).join

theorem penKeys_fit {P : Type} [LinearOrder P] (p : InitIncludePolicy) (r : PenRule)
    (tie : PenTiePolicy) (xs : List (Bar P)) {ticket ks} (h : penKeys? p r xs ticket = some ks) :
    List.Forall₂ (FitsPivot xs.get) ks (penPivots r (klineNormalize p xs) tie) ∧
      (penPivots r (klineNormalize p xs) tie).IsChain (ValidPenPair r (klineNormalize p xs)) := by
  have hv : Prog.verify (oracle xs.get) (readyQ p r (List.finRange xs.length)) ticket =
      some (some ks) := by
    unfold penKeys? at h
    cases v : Prog.verify (oracle xs.get) (readyQ p r (List.finRange xs.length)) ticket with
    | none => simp [v] at h
    | some os => simpa [v] using congrArg some h
  simpa only [List.map_get_finRange] using
    ready_correct xs.get p r tie _ ((Prog.verify_iff _ _ _ _).mp hv).2.symm

end ChanLab.Base.SegmentCertificate
