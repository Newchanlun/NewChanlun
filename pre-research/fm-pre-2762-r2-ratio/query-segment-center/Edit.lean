import Rank

namespace QSC
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order QCert
variable {I P : Type} [LinearOrder P]

/-- 源键指向的是笔起止极值，不是假定始终有效的首尾价格方向。 -/
structure EndRef (I : Type) where
  slot : Slot I
  first : Nat
  atRaw : Nat
  kind : FractalKind
  deriving DecidableEq
structure PRef (I : Type) where
  start : EndRef I
  stop : EndRef I
  deriving DecidableEq

def fromPivot (k : Pivot I) : EndRef I :=
  ⟨match k.kind with | .top => (.hi,k.middle.hi) | .bottom => (.lo,k.middle.lo), k.first,tipAt k,k.kind⟩

structure EFits (t : I → Bar P) (e : EndRef I) (f : LocalFractal P) : Prop where
  v : val t e.slot = f.extreme
  first : e.first = f.first
  kind : e.kind = f.kind
  atRaw : e.atRaw = f.extremeAt

def PFits (t : I → Bar P) (k : PRef I) (p : Pen P) :=
  EFits t k.start p.start.pivot ∧ EFits t k.stop p.stop.pivot

theorem endFits {t : I → Bar P} {k f} (h : FitsPivot t k f) : EFits t (fromPivot k) f := by
  refine ⟨?_,h.first,h.kind,tip_correct h⟩
  cases hh : k.kind <;> simp [fromPivot,hh,LocalFractal.extreme,← h.kind, val, price,h.middle.hi,h.middle.lo]

abbrev BoundQ (I : Type) := Slot I × Slot I
def leOracle (t : I → Bar P) (q : BoundQ I) : Bool := decide (val t q.1 ≤ val t q.2)

def orderEnds (k : PRef I) : Prog (BoundQ I) (Slot I × Slot I) := do
  if ← Prog.read (k.start.slot,k.stop.slot)
    then pure (k.start.slot,k.stop.slot) else pure (k.stop.slot,k.start.slot)

def containsPen (a b : PRef I) : Prog (BoundQ I) Bool := do
  let x ← orderEnds a
  let y ← orderEnds b
  if ← Prog.read (x.1,y.1) then Prog.read (y.2,x.2) else pure false

set_option linter.unusedSimpArgs false in
theorem ordered_correct {t : I → Bar P} {k p} (h : PFits t k p) :
    let x := Prog.run (leOracle t) (orderEnds k)
    val t x.1 = p.range.lo ∧ val t x.2 = p.range.hi := by
  simp only [orderEnds,Prog.run_bind,Prog.run_read,run_ite,Prog.run_pure,leOracle,
    decide_eq_true_eq,h.1.v,h.2.v,Pen.range]
  split <;> simp_all [h.1.v,h.2.v,min_eq_right,min_eq_left,max_eq_right,max_eq_left,le_of_lt]

theorem contains_pen_correct {t : I → Bar P} {a b p q} (ha : PFits t a p) (hb : PFits t b q) :
    Prog.run (leOracle t) (containsPen a b) = true ↔ p.range.contains q.range := by
  have h1 := ordered_correct ha
  have h2 := ordered_correct hb
  simp only [containsPen,Prog.run_bind,Prog.run_read,run_ite,Prog.run_pure,leOracle,
    decide_eq_true_eq,h1.1,h1.2,h2.1,h2.2,Bar.contains]
  split <;> simp_all

/-- 与 editConfirmOnce 相同的游标，只在抵达 j 且够三笔时计一次闭包含并入。 -/
def editQ : Nat → List (PRef I) → Prog (BoundQ I) (List (PRef I) × Nat)
  | _, [] => pure ([],0)
  | 0, a::m::b::rest => do
    if ← containsPen a b then
      if a.start.kind ≠ b.stop.kind ∧ a.start.first + 3 ≤ b.stop.first
        then pure (⟨a.start,b.stop⟩ :: rest,2) else pure (a::m::b::rest,0)
    else pure (a::m::b::rest,0)
  | 0, as => pure (as,0)
  | j+1, a::as => do
    let (rs,h) ← editQ j as
    pure (a::rs,h)

theorem edit_correct (t : I → Bar P) (j : Nat) {ks : List (PRef I)} {ps : List (Pen P)}
    (h : List.Forall₂ (PFits t) ks ps) :
    let (ks',n) := Prog.run (leOracle t) (editQ j ks)
    let (ps',m) := editConfirmOnce j ps
    n = m ∧ List.Forall₂ (PFits t) ks' ps' := by
  induction j generalizing ks ps with
  | zero =>
    match ks, ps, h with
    | [], [], .nil => exact ⟨rfl,.nil⟩
    | [_], [_], .cons a .nil => exact ⟨rfl,.cons a .nil⟩
    | [_,_], [_,_], .cons a (.cons b .nil) => exact ⟨rfl,.cons a (.cons b .nil)⟩
    | a::k::b::rest, x::y::z::rs,.cons ha (.cons hk (.cons hb hr)) =>
      simp only [editQ,Prog.run_bind,run_ite,Prog.run_pure,editConfirmOnce,splicePen?,
        contains_pen_correct ha hb,ha.1.kind,hb.2.kind,ha.1.first,hb.2.first]
      by_cases hc : x.range.contains z.range
      · rw [ite_eq_left hc, ite_eq_left hc]
        by_cases hg : x.start.pivot.kind ≠ z.stop.pivot.kind ∧ x.start.pivot.first + 3 ≤ z.stop.pivot.first
        · rw [ite_eq_left hg,dite_eq_left hg]
          exact ⟨rfl,.cons ⟨ha.1,hb.2⟩ hr⟩
        · rw [ite_eq_right hg,dite_eq_right hg]
          exact ⟨rfl,.cons ha (.cons hk (.cons hb hr))⟩
      · rw [ite_eq_right hc,ite_eq_right hc]; exact ⟨rfl,.cons ha (.cons hk (.cons hb hr))⟩
  | succ j ih =>
    cases h with
    | nil => exact ⟨rfl,.nil⟩
    | cons hh ht =>
      obtain ⟨eq,hr⟩ := ih ht
      simp only [editQ,Prog.run_bind,Prog.run_pure,editConfirmOnce]
      exact ⟨eq,.cons hh hr⟩

end QSC
