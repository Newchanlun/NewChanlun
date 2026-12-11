import Stream
import Chan.Proofs.CenterBasics
namespace AfterBreak
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Level ChanLab.Tower Chan.Proofs.CenterBasics
variable {P : Type} [LinearOrder P]

/-- 上脱核保留旧 GG，下脱核保留旧 DD。 -/
inductive Edge (P : Type) where | upper (gg : P) | lower (dd : P)
def Edge.touch (f : Edge P) (newZone : CoreHull P) : Bool :=
  match f with | .upper gg => decide (newZone.hull.lo ≤ gg) | .lower dd => decide (dd ≤ newZone.hull.hi)

def edgeOf (z : Center P) (gap : Seg P) : Edge P :=
  if z.leavesUp gap then .upper z.zZone.hull.hi else .lower z.zZone.hull.lo

theorem edge_exact (zz : Zigzag P) {i s b n m : Nat} {z nxt : Center P} {v : Seg P}
    (h : Broken zz.toAltSeq.items i s b z) (hv : zz.toAltSeq.items[b]? = some v)
    (nf : firstSeedFrom zz.toAltSeq.items b = some n) (nw : Center.window? zz.toAltSeq.items n m = some nxt) :
    (edgeOf z v).touch nxt.zZone = true ↔
      relPos z.zZone nxt.zZone = .expansionUp ∨ relPos z.zZone nxt.zZone = .expansionDown := by
  obtain ⟨v',hv',ng⟩ := h.gap
  rw [hv] at hv'; cases hv'
  have zin := zZone_hull_contains_core z
  have nin := zZone_hull_contains_core nxt
  by_cases up : z.leavesUp v
  · have core := (zigzag_next_seed_after_leavesUp zz h.win hv up nf nw).1
    have notDown : ¬ gapDown z.zZone.hull nxt.zZone.hull :=
      not_lt_of_ge ((zin.1.trans z.core.ordered).trans
        (core.le.trans (nxt.core.ordered.trans nin.2)))
    by_cases yes : nxt.zZone.hull.lo ≤ z.zZone.hull.hi
    · have notUp : ¬ gapUp z.zZone.hull nxt.zZone.hull := not_lt_of_ge yes
      simp [edgeOf,up,Edge.touch,yes,relPos,notUp,notDown,zZone_core,core]
    · have sep : gapUp z.zZone.hull nxt.zZone.hull := lt_of_not_ge yes
      simp [edgeOf,up,Edge.touch,yes,relPos,sep]
  · have down : z.leavesDown v := ((not_extendsWith_iff_leaves z v).mp ng).resolve_left up
    have core := (zigzag_next_seed_after_leavesDown zz h.win hv down nf nw).1
    have notUp : ¬ gapUp z.zZone.hull nxt.zZone.hull :=
      not_lt_of_ge ((nin.1.trans nxt.core.ordered).trans
        (core.le.trans (z.core.ordered.trans zin.2)))
    have notUpCore : ¬ gapUp z.core nxt.core :=
      not_lt_of_ge (nxt.core.ordered.trans (core.le.trans z.core.ordered))
    by_cases yes : z.zZone.hull.lo ≤ nxt.zZone.hull.hi
    · have notDown : ¬ gapDown z.zZone.hull nxt.zZone.hull := not_lt_of_ge yes
      simp [edgeOf,up,Edge.touch,yes,relPos,notUp,notDown,zZone_core,notUpCore,core]
    · have sep : gapDown z.zZone.hull nxt.zZone.hull := lt_of_not_ge yes
      simp [edgeOf,up,Edge.touch,yes,relPos,notUp,sep]
/-- 实际开口：临界价和方向之外不接收旧核、旧外缘或旧前缀。state 是从 i 逐片维护到 b 之前的预算。 -/
def startEdge (i b : Nat) (longEnough : Bool) (f : Edge P) (state : Budget.State P) : Cursor P :=
  ⟨i,b,longEnough,f.touch,state,[]⟩

private def setEdge (st : Cursor P) (f : Edge P) : Cursor P := {st with testZone := f.touch}
private theorem edge_probe (zz : Zigzag P) (pre post : List (Seg P))
    (hp : (pre++post) <+: zz.toAltSeq.items) {i s : Nat} {z : Center P} {v : Seg P}
    (h : Broken zz.toAltSeq.items i s pre.length z) (hv : zz.toAltSeq.items[pre.length]? = some v)
    (len : Bool) (state : Budget.State P) :
    probeWith len (edgeOf z v).touch state post = probe len z.zZone state post := by
  unfold probe probeWith
  cases hf : firstSeedFrom post 0 with
  | none => simp
  | some n =>
    simp only [Option.any_some]
    cases hw : Center.window? post n post.length with
    | none => simp
    | some next =>
      simp only [Option.any_some]
      have hf' : firstSeedFrom (pre++post) pre.length = some (pre.length+n) := by rw [seed_shift,hf]; rfl
      have hw' : Center.window? (pre++post) (pre.length+n) (pre.length+post.length) =
          some (bump pre.length next) := by rw [win_shift,hw]; rfl
      have nw := (Chan.Proofs.InterfaceLaws.window?_prefix hp (by simp : pre.length+post.length ≤ (pre++post).length)).trans hw'
      have eq := edge_exact zz h hv (Chan.Proofs.InterfaceLaws.firstSeedFrom_prefix hp hf') nw
      have beq : (edgeOf z v).touch next.zZone = expands z.zZone next.zZone := by
        apply Bool.eq_iff_iff.mpr
        exact eq.trans (expands_true _ _).symm
      rw [beq]

private theorem edge_run (zz : Zigzag P) (pre post more : List (Seg P))
    (hx : zz.toAltSeq.items = pre++post++more) {i s : Nat} {z : Center P} {v : Seg P}
    (h : Broken zz.toAltSeq.items i s pre.length z) (hv : zz.toAltSeq.items[pre.length]? = some v) :
    firstCut (setEdge (checkpoint pre post i s z.zZone) (edgeOf z v)) more =
    firstCut (checkpoint pre post i s z.zZone) more := by
  induction more generalizing post with
  | nil => rfl
  | cons x xs ih =>
    let next := post++[x]
    let st := checkpoint pre next i s z.zZone
    let edge := edgeOf z v
    have hx' : zz.toAltSeq.items = (pre++next)++xs := by simp [hx,next,List.append_assoc]
    have he := edge_probe zz pre next (hx' ▸ List.prefix_append _ _) h hv st.longEnough st.bank
    have upd : advance (setEdge (checkpoint pre post i s z.zZone) edge) x = setEdge st edge := by
      change setEdge (advance (checkpoint pre post i s z.zZone) x) edge = _
      rw [advance_checkpoint]
    simp only [firstCut,accept]
    rw [upd,advance_checkpoint]
    change (match reply (setEdge st edge) with | .wait t => firstCut t xs | .never => none | .publish a j => some (a,j)) =
      (match reply st with | .wait t => firstCut t xs | .never => none | .publish a j => some (a,j))
    unfold reply
    change probeWith st.longEnough edge.touch st.bank st.post = probeWith st.longEnough st.testZone st.bank st.post at he
    simp only [setEdge,he]
    let ok := probeWith st.longEnough st.testZone st.bank st.post
    let dead := !st.longEnough || st.bank.isNone || decide (10 ≤ st.post.length)
    let out (x : Reply P) := match x with
      | .wait t => firstCut t xs | .never => none | .publish a j => some (a,j)
    let published := Reply.publish (P := P) st.i (st.b+st.post.length)
    change out (if ok then published else if dead then .never else .wait (setEdge st edge)) =
      out (if ok then published else if dead then .never else .wait st)
    cases ok <;> cases dead <;> first | rfl | exact ih next hx'

theorem edge_native (zz : Zigzag P) (pre post : List (Seg P)) (hx : zz.toAltSeq.items = pre++post)
    {i s : Nat} {z : Center P} {v : Seg P}
    (h : Broken zz.toAltSeq.items i s pre.length z) (hv : zz.toAltSeq.items[pre.length]? = some v)
    (past : List Nat) :
    firstCut (startEdge i pre.length (decide (s+4 ≤ pre.length)) (edgeOf z v) (bank (pre.drop i))) post =
      (confirmedWalk rule 0 zz.toAltSeq.items past i).head?.map (i,·) := by
  exact (edge_run zz pre [] post (by simpa using hx) h hv).trans (firstCut_native_eq zz pre post hx h past)
end AfterBreak
