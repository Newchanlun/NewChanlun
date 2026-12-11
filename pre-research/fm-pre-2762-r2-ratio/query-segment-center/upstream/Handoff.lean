import PenCertificate
import Chan.Defs.Base.Instance

/-! 从不可信回执恢复目标带自己的原生笔表，直接供技术段消费。 -/
namespace QCert

private theorem some_bind {A B : Type} (x : A) (f : A → Option B) : (some x >>= f) = f x := rfl

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {I P : Type} [LinearOrder P]

def restoreBar (t : I → Bar P) (k : Key I) : Option (MergedBar P) :=
  if h : (t k.lo).lo ≤ (t k.hi).hi then
    some ⟨⟨(t k.lo).lo,(t k.hi).hi,h⟩,k.span,k.lowAt,k.highAt⟩ else none

theorem restore_bar_correct {t : I → Bar P} {k b} (h : Fits t k b) :
    restoreBar t k = some b := by
  have hg : (t k.lo).lo ≤ (t k.hi).hi := h.lo ▸ h.hi ▸ b.range.ordered
  unfold restoreBar
  rw [dite_eq_left hg]
  cases b with | mk range span lowAt highAt =>
    cases range
    simp only [Option.some.injEq,MergedBar.mk.injEq,Bar.mk.injEq]
    exact ⟨⟨h.lo,h.hi⟩,h.span,h.lowAt,h.highAt⟩

def restorePivot (t : I → Bar P) (p : Pivot I) : Option (LocalFractal P) := do
  let a ← restoreBar t p.left
  let b ← restoreBar t p.middle
  let c ← restoreBar t p.right
  if h : classifyTriple a.range b.range c.range = some (match p.kind with
      | .top => .top | .bottom => .bottom) then
    return ⟨p.first,a,b,c,p.kind,h⟩
  else none

theorem restore_pivot_correct {t : I → Bar P} {p f} (h : FitsPivot t p f) :
    restorePivot t p = some f := by
  simp only [restorePivot,restore_bar_correct h.left,restore_bar_correct h.middle,
    restore_bar_correct h.right,some_bind,h.kind,h.first]
  split
  · rfl
  · exact absurd f.shape (by assumption)

theorem restore_list_correct {t : I → Bar P} {ps fs} (hp : List.Forall₂ (FitsPivot t) ps fs) :
    ps.mapM (restorePivot t) = some fs := by
  induction hp with
  | nil => rfl
  | cons h _ ih => simp [List.mapM_cons,restore_pivot_correct h,ih]

def verifiedPens [DecidableEq I] (t : I → Bar P) (p : InitIncludePolicy) (r : PenRule)
    (js : List I) (log : Prog.Log (Query I)) : Option (List (Pen P)) := do
  let some ps ← Prog.verify (oracle t) (readyQ p r js) log | none
  let fs ← ps.mapM (restorePivot t)
  return assemble fs

theorem verifiedPens_exact [DecidableEq I] (t : I → Bar P) (p : InitIncludePolicy) (r : PenRule)
    (tie : PenTiePolicy) (js : List I) (log : Prog.Log (Query I)) {ps}
    (ok : Prog.verify (oracle t) (readyQ p r js) log = some (some ps)) :
    verifiedPens t p r js log = some (parsePens r (klineNormalize p (js.map t)) tie) := by
  have h := (ready_correct t p r tie js ((Prog.verify_iff _ _ _ _).1 ok).2.symm).1
  simp only [verifiedPens, ok, some_bind,restore_list_correct h]
  rfl

/-- 目标带的技术段直接使用已恢复的 Pen；不给跨带段不变性加一个伪结论。 -/
theorem feed_native_segments [DecidableEq I] (t : I → Bar P) (p : InitIncludePolicy) (r : PenRule)
    (js : List I) (log : Prog.Log (Query I)) {ps} (cfg : SegRuleConfig) (start : Nat)
    (ok : Prog.verify (oracle t) (readyQ p r js) log = some (some ps)) :
    (verifiedPens t p r js log).map (fun pens => parseSegments cfg pens start) =
      some (((segmentBase p r start cfg).build (js.map t)).seq) := by
  rw [verifiedPens_exact t p r .preferEarlier js log ok]; rfl

end QCert
