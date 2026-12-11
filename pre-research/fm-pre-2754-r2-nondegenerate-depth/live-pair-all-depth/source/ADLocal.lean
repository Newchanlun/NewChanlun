import ADGeometry
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND R2.Delayed R2.Whole R2.WholeDeep R2.LivePair
namespace R2.AllDepth

def quota (m : Nat) := (m-10)/21

theorem subVL {α : Type} {a b : Nat} (f : Nat→α) (h : a≤b) : vlist a f <+: vlist b f := by
  rw [show b=a+(b-a) by omega,vl_join]; exact List.prefix_append _ _

theorem pathShape {p : List Nat} {n : Nat} (pre : p <+: evens 0 n) : p=evens 0 p.length := by
  rw [evIndex] at pre ⊢
  have le := pre.length_le
  simp only [vl_len] at le
  have own := subVL (fun j=>2*(0+j+1)) le
  rcases List.prefix_or_prefix_of_prefix pre own with h|h
  · exact h.eq_of_length (by simp)
  · exact (h.eq_of_length (by simp)).symm

theorem coordinate (t h k m : Nat) (hh : 0<h) {j : Nat}
    (fit : j<(R2.Whole.marks rule k (row t m h).items).length) :
    (R2.Whole.marks rule k (row t m h).items)[j] = cut j := by
  have pre := coordsPre (itemsPre t h (by omega : m≤21*(m+1)))
  have f : j<(coords (row t m h)).length := by rwa [levelCoords] at fit
  have val := pre.getElem f
  have top : coords (row t (21*(m+1)) h)=bounds (m+1) := conf21 t _ h 0 hh
  rw [List.getElem_of_eq top] at val
  simpa only [List.getElem_of_eq (levelCoords k _),bounds,vl_get] using val

theorem decoded (t h k m n : Nat) (hh : 0<h)
    (room : ∀ j, j<n → 2*(j+1)<(R2.Whole.marks rule k (row t m h).items).length) :
    let ms := R2.Whole.marks rule k (row t m h).items
    Scratch.WF1M9RevLive.pairs (0::((evens 0 n).map (fun j=>ms[j]!))) = R2.LivePair.ids n := by
  intro ms
  have ends : 0::((evens 0 n).map (fun j=>ms[j]!))=R2.CanonDeep.marks n 21 := by
    rw [evIndex]; unfold R2.CanonDeep.marks; rw [vl_succ]
    apply congrArg (List.cons 0)
    apply List.ext_getElem (by simp)
    intro j hj _
    have hi:j<n:=by simpa using hj
    simp only [List.getElem_map,vl_get,Nat.zero_add]
    rw [getElem!_pos ms (2*(j+1)) (show 2*(j+1)<ms.length from room j hi)]
    dsimp only [ms]
    rw [coordinate t h k m hh (room j hi),evenCut];omega
  rw [ends,Scratch.WF1M9RevLive.pairs,consecutive]
  unfold R2.LivePair.ids
  apply congrArg (vlist n);funext j;simp [cellID,Nat.mul_comm]

theorem proposalBound {t h k m z : Nat} (hh : 0<h) {p : List Nat}
    (pub : publishAt (row t m h) k z=some p) :
    p=evens 0 p.length ∧ p.length≤quota m := by
  obtain ⟨_,_,_,res,_,_,_,_⟩:=(signedRow t (m+1) h k hh (by omega)).ledger
  have shape:=pathShape (onSuccessfulFuture (itemsPre t h (by omega : m≤21*(m+1))) pub res)
  refine ⟨shape,?_⟩
  cases l:p.length with
  | zero => omega
  | succ i =>
    have mem : 2*(i+1)∈p := (shape.trans (congrArg (evens 0) l)) ▸ lastEven i
    have fit:=gatedMin hh pub mem
    unfold quota;omega

theorem offerCap (t h k m : Nat) (hh : 0<h) : offer k (row t m h) <+: R2.LivePair.ids (quota m) := by
  let s:=row t m h
  let ms:=R2.Whole.marks rule k s.items
  unfold offer
  cases pub : publishAt s k (ms.length-3) with
  | none =>
    change ((((publishAt s k (ms.length-3)).map _).map _).getD []) <+: _
    rw [pub];exact List.nil_prefix
  | some p =>
    obtain ⟨shape,cap⟩:=proposalBound hh pub
    change ((((publishAt s k (ms.length-3)).map _).map _).getD []) <+: _
    rw [pub]
    change Scratch.WF1M9RevLive.pairs (0::(p.map (fun j=>ms[j]!))) <+: _
    conv_lhs => rw [shape]
    rw [decoded t h k m p.length hh]
    · exact idsPrefix cap
    · intro j hj
      have inP : 2*(j+1) ∈ p := by
        have sub : evens 0 (j+1) <+: evens 0 p.length := by rw [evIndex,evIndex];exact subVL _ (by omega)
        exact shape ▸ sub.subset (lastEven j)
      exact (Nat.lt_succ_self _).trans (nextCutFits pub inP)

theorem latestWall (t h k i : Nat) (hh : 0<h) :
    let s:=row t (21*(i+1)+10) h
    publishAt s k ((R2.Whole.marks rule k s.items).length-3)=some (evens 0 (i+1)) := by
  intro s
  rw [levelCoords k,midpoint t h (i+1) hh,vl_len,show 2*(i+1)+2-3=2*i+1 by omega]
  have eq : publishAt s k (2*i+1)=publishAt s 0 (2*i+1) := by unfold publishAt;rw [levelCoords k]
  exact eq.trans (wallRead t h i hh)

theorem offerWall (t h k i : Nat) (hh : 0<h) :
    offer k (row t (21*(i+1)+10) h)=R2.LivePair.ids (i+1) := by
  simp only [offer];rw [latestWall t h k i hh]
  apply decoded t h k _ _ hh
  intro j hj;rw [levelCoords,midpoint t h (i+1) hh,vl_len];omega

end R2.AllDepth
