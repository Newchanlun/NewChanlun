import Normalize

namespace QCert
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {I P : Type} [LinearOrder P]

def upQ (a b : Key I) : C I Bool := do
  if ← cmp .lo .lt a.lo b.lo then cmp .hi .lt a.hi b.hi else pure false

theorem up_correct {t : I → Bar P} {a b : Key I} {x y : MergedBar P}
    (ha : Fits t a x) (hb : Fits t b y) :
    Prog.run (oracle t) (upQ a b) = decide (x.range.strictUp y.range) := by
  simp [upQ,cmp,oracle,price,ha.lo,hb.lo,Bar.strictUp]
  split <;> simp_all [oracle,price,ha.hi,hb.hi]

def classifyQ (a b c : Key I) : C I (Option TripleKind) := do
  if ← upQ a b then
    if ← upQ b c then pure (some .rising) else
    if ← upQ c b then pure (some .top) else pure none
  else if ← upQ b a then
    if ← upQ c b then pure (some .falling) else
    if ← upQ b c then pure (some .bottom) else pure none
  else pure none

theorem run_ite {Q A : Type} (o : Q → Bool) (c : Prop) [Decidable c] (x y : Prog Q A) :
    Prog.run o (if c then x else y) = (if c then Prog.run o x else Prog.run o y) := by
  split <;> rfl

theorem classify_correct {t : I → Bar P} {a b c : Key I} {x y z : MergedBar P}
    (ha : Fits t a x) (hb : Fits t b y) (hc : Fits t c z) :
    Prog.run (oracle t) (classifyQ a b c) = classifyTriple x.range y.range z.range := by
  simp only [classifyQ, classifyTriple, Prog.run_bind, run_ite, Prog.run_pure, up_correct ha hb,
    up_correct hb ha, up_correct hb hc, up_correct hc hb, decide_eq_true_eq, Bar.strictDown]

/-- 下游需要的真实三根合并根：不只导出极点标签。 -/
structure Pivot (I : Type) where
  first : Nat
  left : Key I
  middle : Key I
  right : Key I
  kind : FractalKind
  deriving DecidableEq

def scanQ (i : Nat) : List (Key I) → C I (List (Pivot I))
  | a::b::c::rest => do
    let k ← classifyQ a b c
    let tail ← scanQ (i+1) (b::c::rest)
    pure (match k with
      | some .top => ⟨i,a,b,c,.top⟩ :: tail
      | some .bottom => ⟨i,a,b,c,.bottom⟩ :: tail
      | _ => tail)
  | _ => pure []

structure FitsPivot (t : I → Bar P) (a : Pivot I) (f : LocalFractal P) : Prop where
  first : a.first = f.first
  left : Fits t a.left f.left
  middle : Fits t a.middle f.middle
  right : Fits t a.right f.right
  kind : a.kind = f.kind

theorem scan_correct (t : I → Bar P) (i : Nat) (ks : List (Key I)) (bs : List (MergedBar P))
    (h : List.Forall₂ (Fits t) ks bs) :
    List.Forall₂ (FitsPivot t) (Prog.run (oracle t) (scanQ i ks)) (scanFractalsFrom i bs) := by
  match ks,bs,h with
  | [],[],.nil | [_],[_],.cons _ .nil | [_,_],[_,_],.cons _ (.cons _ .nil) => exact .nil
  | a::b::c::ks,x::y::z::bs,.cons ha (.cons hb (.cons hc hs)) =>
    have ih := scan_correct t (i+1) (b::c::ks) (y::z::bs) (.cons hb (.cons hc hs))
    simp only [scanQ,Prog.run_bind,Prog.run_pure,classify_correct ha hb hc,scanFractalsFrom]
    split <;> split
    all_goals first | exact .cons ⟨rfl,ha,hb,hc,rfl⟩ ih | exact ih | simp_all
termination_by ks.length

def pivotsQ (p : InitIncludePolicy) (js : List I) : C I (List (Pivot I)) :=
  normQ p js >>= scanQ 0

theorem pivots_correct (t : I → Bar P) (p : InitIncludePolicy) (js : List I) :
    List.Forall₂ (FitsPivot t) (Prog.run (oracle t) (pivotsQ p js))
      (scanLocalFractals (klineNormalize p (js.map t))) := by
  simp only [pivotsQ,Prog.run_bind]
  exact scan_correct _ _ _ _ (normalize_correct t p js)

end QCert
