import Windows

namespace QCert
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {I P T : Type} [LinearOrder P] [LinearOrder T]

def issueFractals (p : InitIncludePolicy) (xs : List (Bar P)) : Receipt xs.length :=
  Prog.record (oracle xs.get) (pivotsQ p (List.finRange xs.length))

def consumeFractals (p : InitIncludePolicy) (xs : List (Bar P)) (log : Receipt xs.length) :
    Option (List (LocalFractal P)) := do
  let ps ← Prog.verify (oracle xs.get) (pivotsQ p (List.finRange xs.length)) log
  ps.mapM (restorePivot xs.get)

theorem consumeFractals_exact (p : InitIncludePolicy) (xs : List (Bar P)) (log : Receipt xs.length) :
    consumeFractals p xs log = some (scanLocalFractals (klineNormalize p xs)) ↔
      log = issueFractals p xs := by
  let prog := pivotsQ p (List.finRange xs.length)
  have h := pivots_correct xs.get p (List.finRange xs.length)
  rw [List.map_get_finRange] at h
  change (Prog.verify (oracle xs.get) prog log >>= List.mapM (restorePivot xs.get)) = _ ↔ _
  constructor
  · intro ok
    cases he : Prog.verify (oracle xs.get) prog log with
    | none => rw [he] at ok; contradiction
    | some ps => exact ((Prog.verify_iff _ _ _ _).mp he).1
  · rintro rfl
    have e : Prog.verify (oracle xs.get) prog (issueFractals p xs) = some (Prog.run (oracle xs.get) prog) :=
      (Prog.verify_iff _ _ _ _).mpr ⟨rfl,rfl⟩
    rw [e]
    exact restore_list_correct h

def pivotRow (a : Pivot I) := (a.kind,a.first,a.left.span.join a.right.span,tipAt a)
def fractalRow (a : LocalFractal P) := (a.kind,a.first,a.source,a.extremeAt)

theorem pivot_rows {t : I → Bar P} {ks fs} (h : List.Forall₂ (FitsPivot t) ks fs) :
    ks.map pivotRow = fs.map fractalRow := by
  induction h with
  | nil => rfl
  | cons hf _ ih =>
    simp only [List.map_cons,ih,pivotRow,fractalRow,LocalFractal.source,hf.kind,hf.first,
      hf.left.span,hf.right.span,tip_correct hf]

/-- 这条跨带结论对所有有限输入均可出票，无“相邻全成笔”条件。 -/
theorem transfer_fractals [DecidableEq I] (t : I → Bar P) (u : I → Bar T)
    (p : InitIncludePolicy) (js : List I)
    (hg : Prog.holds (oracle u) (Prog.record (oracle t) (pivotsQ p js)) = true) :
    (scanLocalFractals (klineNormalize p (js.map t))).map fractalRow =
      (scanLocalFractals (klineNormalize p (js.map u))).map fractalRow := by
  have eqv := congrArg (List.map pivotRow) (Prog.transfer _ _ _ hg)
  exact (pivot_rows (pivots_correct t p js)).symm.trans (eqv.trans (pivot_rows (pivots_correct u p js)))

end QCert

namespace QCert
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {I P T : Type} [LinearOrder P] [LinearOrder T]

def normRow (b : MergedBar P) := (b.source,b.lowAt,b.highAt)
private def keyRow (k : Key I) := (k.span,k.lowAt,k.highAt)
private theorem norm_rows {t : I → Bar P} {ks bs} (h : List.Forall₂ (Fits t) ks bs) :
    ks.map keyRow = bs.map normRow := by
  induction h with
  | nil => rfl
  | cons hf _ ih => simp only [List.map_cons,keyRow,normRow,hf.span,hf.lowAt,hf.highAt,ih]

theorem transfer_normalize [DecidableEq I] (t : I → Bar P) (u : I → Bar T)
    (p : InitIncludePolicy) (js : List I)
    (hg : Prog.holds (oracle u) (Prog.record (oracle t) (normQ p js)) = true) :
    (klineNormalize p (js.map t)).map normRow = (klineNormalize p (js.map u)).map normRow := by
  have eqv := congrArg (List.map keyRow) (Prog.transfer _ _ _ hg)
  exact (norm_rows (normalize_correct t p js)).symm.trans (eqv.trans (norm_rows (normalize_correct u p js)))
end QCert
