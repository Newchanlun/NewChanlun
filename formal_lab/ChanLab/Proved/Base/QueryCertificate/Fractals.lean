module

public import ChanLab.Proved.Base.QueryCertificate.Normalize

/-! 由三根合并 K 线认证局部分型，恢复目标价域的三根窗及极值拍。 -/

@[expose] public section

namespace ChanLab.Base.QueryCertificate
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

def restorePivot (t : I → Bar P) (p : Pivot I) : Option (LocalFractal P) := do
  let a ← restoreBar t p.left
  let b ← restoreBar t p.middle
  let c ← restoreBar t p.right
  if h : classifyTriple a.range b.range c.range = some (match p.kind with
      | .top => .top | .bottom => .bottom) then
    return ⟨p.first,a,b,c,p.kind,h⟩
  else none

theorem restore_list_correct {t : I → Bar P} {ps fs} (hp : List.Forall₂ (FitsPivot t) ps fs) :
    ps.mapM (restorePivot t) = some fs := by
  have restore_pivot_correct {t : I → Bar P} {p f} (h : FitsPivot t p f) :
      restorePivot t p = some f := by
    simp only [restorePivot,restore_bar_correct h.left,restore_bar_correct h.middle,
      restore_bar_correct h.right,Option.bind_eq_bind,Option.bind_some,h.kind,h.first]
    split
    · rfl
    · exact absurd f.shape (by assumption)
  induction hp with
  | nil => rfl
  | cons h _ ih => simp [List.mapM_cons,restore_pivot_correct h,ih]

def issueFractals (p : InitIncludePolicy) (xs : List (Bar P)) : Receipt xs.length :=
  Prog.record (oracle xs.get) (pivotsQ p (List.finRange xs.length))

def consumeFractals (p : InitIncludePolicy) (xs : List (Bar P)) (log : Receipt xs.length) :
    Option (List (LocalFractal P)) := do
  let ps ← Prog.verify (oracle xs.get) (pivotsQ p (List.finRange xs.length)) log
  ps.mapM (restorePivot xs.get)

theorem consumeFractals_iff (p : InitIncludePolicy) (xs : List (Bar P))
    (log : Receipt xs.length) (fs : List (LocalFractal P)) :
    consumeFractals p xs log = some fs ↔ log = issueFractals p xs ∧
      fs = scanLocalFractals (klineNormalize p xs) := by
  let prog := pivotsQ p (List.finRange xs.length)
  have fit := pivots_correct xs.get p (List.finRange xs.length)
  rw [List.map_get_finRange] at fit
  change (Prog.verify (oracle xs.get) prog log >>= _) = _ ↔ _
  constructor
  · intro ok
    obtain ⟨ks,hv,hr⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨hl,rfl⟩ := (Prog.verify_iff _ _ _ _).mp hv
    exact ⟨hl,Option.some.inj (hr.symm.trans (restore_list_correct fit))⟩
  · rintro ⟨rfl,rfl⟩
    rw [(Prog.verify_iff (oracle xs.get) prog (issueFractals p xs) (Prog.run (oracle xs.get) prog)).mpr ⟨rfl,rfl⟩]
    exact restore_list_correct fit

variable {T : Type} [LinearOrder T]
def tipAt (a : Pivot I) := match a.kind with
  | .top => a.middle.highAt | .bottom => a.middle.lowAt

theorem tip_correct {t : I → Bar P} {a : Pivot I} {x : LocalFractal P} (h : FitsPivot t a x) :
    tipAt a = x.extremeAt := by
  simp only [tipAt,LocalFractal.extremeAt,h.kind]
  cases x.kind <;> first | exact h.middle.highAt | exact h.middle.lowAt

def pivotRow (a : Pivot I) := (a.kind,a.first,a.left.span.join a.right.span,tipAt a)
def fractalRow (a : LocalFractal P) := (a.kind,a.first,a.source,a.extremeAt)

/-- 这条跨带结论对所有有限输入均可出票，无“相邻全成笔”条件。 -/
theorem transfer_fractals [DecidableEq I] (t : I → Bar P) (u : I → Bar T)
    (p : InitIncludePolicy) (js : List I)
    (hg : Prog.holds (oracle u) (Prog.record (oracle t) (pivotsQ p js)) = true) :
    (scanLocalFractals (klineNormalize p (js.map t))).map fractalRow =
      (scanLocalFractals (klineNormalize p (js.map u))).map fractalRow := by
  have pivot_rows {Q : Type} [LinearOrder Q] {t : I → Bar Q} {ks fs} (h : List.Forall₂ (FitsPivot t) ks fs) :
      ks.map pivotRow = fs.map fractalRow := by
    induction h with
    | nil => rfl
    | cons hf _ ih =>
      simp only [List.map_cons,ih,pivotRow,fractalRow,LocalFractal.source,hf.kind,hf.first,
        hf.left.span,hf.right.span,tip_correct hf]
  have eqv := congrArg (List.map pivotRow) (Prog.transfer _ _ _ hg)
  exact (pivot_rows (pivots_correct t p js)).symm.trans (eqv.trans (pivot_rows (pivots_correct u p js)))

end ChanLab.Base.QueryCertificate
