import Descent
import Book

namespace SectorTree.Native
open QSC QSC.Markets QCert Chan.Defs.Base Chan.Defs.Order ChanLab.Fin.Xidx
abbrev Plan := (ks : List (Pivot Tick)) × CutPlan project ks .main 0 wanted other (89 : Tick) 81
def spec (c : Plan) : PassSpec Tick where
  init := QCert.Cases.pol
  rule := oldPenRule
  tie := .preferEarlier
  times := times
  log := logA
  keys := c.1
  cfg := .main
  start := 0
  lo := wanted
  hi := other
  x := 89
  y := 81
  cert := c.2

/-- Only the public executable certificate is tested on leaves. -/
def signed (v : Quotes) : Prop := (select v).isSome = true
theorem signedIff (c : Plan) (hc : boundary? = some c) (v : Quotes) :
    signed v ↔ (spec c).Accept v := by
  simp only [signed,select,hc,selectCut]
  change (if (spec c).Accept v then some _ else none).isSome = true ↔ _
  by_cases h : (spec c).Accept v <;> simp [h]

abbrev View := List BookId × List BookId × Option RelPos × Option RelPos
def actual (v : Quotes) : View :=
  let xs := times.map v
  ((book (parse xs) (stop xs .full)).map fromRow,(book (parse xs) (stop xs .ended)).map fromRow,
    fullBranch xs,branch (parse xs) (stop xs .ended))
def view (s : Signature) : View := (s.full.rows.map fromId,s.ended.rows.map fromId,s.full.branch,s.ended.branch)

theorem readout (c : Plan) (hc : boundary? = some c) {v : Quotes} (h : (spec c).Accept v) :
    actual v = view ((spec c).native v) := by
  have hs : select v = some ((spec c).pick v) := by
    simp only [select,hc,selectCut]
    change (if (spec c).Accept v then some _ else none) = _
    rw [ite_eq_left h]
    simp only [PassSpec.pick,PassSpec.delta,sub_nonneg,spec]
  obtain ⟨a,b,d,e⟩ := Markets.xidx_out hs
  rw [(spec c).authentic h]
  exact Prod.ext a (Prod.ext b (Prod.ext d e))

variable {N : Type} (v : N → Quotes)
private theorem allRead (c : Plan) (hc : boundary? = some c) (t : Tree N)
    (h : t.All (fun a => (spec c).Accept (v a))) :
    t.EveryNode (fun u => actual (u.quote v) = view ((spec c).native (u.quote v))) := by
  have r := readout c hc (Tree.lifted _ _ t h)
  cases t with
  | leaf => exact r
  | node w hw kids => exact ⟨r,fun i => allRead c hc (kids i) (h i)⟩

/-- 111-tick public consumer. Inputs: *only* named leaves pass the same signed
    certificate. Conclusions: actual Xidx full and ended selected books and branches
    match at every point on one chain, including its stock. -/
theorem xidxRoute (t : Tree N) (hl : t.All (fun a => signed (v a))) :
    ∃ name, t.Route (fun u => actual (u.quote v) = actual (t.quote v)) name := by
  cases hc : boundary? with
  | none =>
    obtain ⟨a,ha⟩ := t.oneLeaf hl
    simp [signed,select,hc] at ha
  | some c =>
    have ha := t.allMap (fun a => (signedIff c hc (v a)).mp) hl
    obtain ⟨a,path⟩ := Tree.nativePath (spec c) v t ha
    have root := readout c hc (Tree.lifted _ _ t ha)
    suffices ∀ (u : Tree N), u.All (fun a => (spec c).Accept (v a)) →
        u.EveryNode (fun b => (spec c).native (b.quote v) = (spec c).native (t.quote v) →
          actual (b.quote v) = actual (t.quote v)) by
      exact ⟨a, t.routeMap (this t ha) path⟩
    intro u
    induction u with
    | leaf b =>
      intro h e
      exact (readout c hc h).trans ((congrArg view e).trans root.symm)
    | node w hw kids ih =>
      intro h
      exact ⟨fun e => (readout c hc (Tree.lifted _ _ (.node w hw kids) h)).trans
        ((congrArg view e).trans root.symm),fun i => ih i (h i)⟩
end SectorTree.Native
