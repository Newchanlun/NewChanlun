import Edit
namespace QSC
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order QCert
variable {I P : Type} [LinearOrder P]

def linkRef (l : Link I) : PRef I := ⟨fromPivot l.start,fromPivot l.stop⟩
theorem ref_fits {t : I → Bar P} {ls ps} (h : List.Forall₂ (FitsLink t) ls ps) :
    List.Forall₂ (PFits t) (ls.map linkRef) ps := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons ⟨endFits h.1,endFits h.2⟩ ih

def refRow (k : PRef I) : Dir × Nat × Nat :=
  (if k.start.kind = .bottom then .up else .down,
    min k.start.atRaw k.stop.atRaw,max k.start.atRaw k.stop.atRaw)
def actualRow (p : Pen P) := (p.dir,p.source.first,p.source.last)
theorem ref_rows {t : I → Bar P} {ks ps} (h : List.Forall₂ (PFits t) ks ps) :
    ks.map refRow = ps.map actualRow := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons,ih,refRow,actualRow,Pen.dir,Pen.source,
      h.1.kind,h.1.atRaw,h.2.atRaw]

private theorem ftake {A B : Type} {R : A → B → Prop} (n : Nat) {xs ys} (h : List.Forall₂ R xs ys) :
    List.Forall₂ R (xs.take n) (ys.take n) := by
  induction n generalizing xs ys with
  | zero => exact .nil
  | succ _ ih => cases h with | nil => exact .nil | cons hh ht => exact .cons hh (ih ht)
private theorem fdrop {A B : Type} {R : A → B → Prop} (n : Nat) {xs ys} (h : List.Forall₂ R xs ys) :
    List.Forall₂ R (xs.drop n) (ys.drop n) := by
  induction n generalizing xs ys with
  | zero => exact h
  | succ _ ih => cases h with | nil => exact .nil | cons _ ht => exact ih ht

def sliceRefs (ks : List (Pivot I)) (off len : Nat) := (((links ks).map linkRef).drop off).take len
def editTicket [DecidableEq I] (t : I → Bar P) (p : InitIncludePolicy) (r : PenRule)
    (js : List I) (old : Prog.Log (Query I)) (off len j : Nat) (l : Prog.Log (BoundQ I)) := do
  let some ks ← Prog.verify (oracle t) (readyQ p r js) old | none
  let (rs,n) ← Prog.verify (leOracle t) (editQ j (sliceRefs ks off len)) l
  return (rs.map refRow,n)

theorem editTicket_sound [DecidableEq I] (t : I → Bar P) (p : InitIncludePolicy) (r : PenRule)
    (tie : PenTiePolicy) (js : List I) (old : Prog.Log (Query I)) (off len j : Nat)
    (l : Prog.Log (BoundQ I)) {out} (ok : editTicket t p r js old off len j l = some out) :
    let pens := parsePens r (klineNormalize p (js.map t)) tie
    let (ps,n) := editConfirmOnce j ((pens.drop off).take len)
    (ps.map actualRow,n) = out := by
  unfold editTicket at ok
  obtain ⟨o,h₁,h₂⟩ := Option.bind_eq_some_iff.mp ok
  cases o with
  | none => contradiction
  | some ks =>
    obtain ⟨⟨rs,n⟩,hl,e⟩ := Option.bind_eq_some_iff.mp h₂
    have hr := ((Prog.verify_iff _ _ _ _).mp h₁).2.symm
    have hf := pen_correct t p r tie js (ls := links ks) (by simp [penQ,Prog.run_bind,hr,Prog.run_pure])
    have hc := edit_correct t j (ftake len (fdrop off (ref_fits hf)))
    have hreal := ((Prog.verify_iff _ _ _ _).mp hl).2
    change (rs,n) = Prog.run (leOracle t) (editQ j (sliceRefs ks off len)) at hreal
    change _ = some out at e
    obtain rfl := Option.some.inj e
    unfold sliceRefs at hreal
    rw [← hreal] at hc
    cases ee : editConfirmOnce j (((parsePens r (klineNormalize p (js.map t)) tie).drop off).take len) with
    | mk ps m =>
      simp only [ee] at hc ⊢
      exact Prod.ext (ref_rows hc.2).symm hc.1.symm
end QSC
