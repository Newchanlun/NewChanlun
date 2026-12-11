import BoundBooks
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Order Chan.Defs.Path Chan.Defs.Limits
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws ChanLab.Tower
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND R2.Delayed R2.Whole R2.WholeDeep R2.LivePair
open R2.Directional R2.Interval R2.AllDepth
namespace R2.Bounded
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
theorem lineAscend (t : Lane) (k m: Nat) {n h:Nat} (fit:21*n≤m) (hn:0<n) (hh:0<h) :
   (st t.w m h).ascend .firstSegment (R2.CanonDeep.marks n (21*h)) =
    some (R2.CanonDeep.marks n 21,st t.u n (21*h)) := by
  have hmem : (R2.CanonDeep.marks n (21*h)).all (fun j => (R2.CanonDeep.marks m h).contains j) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
    simp [R2.CanonDeep.marks] at hj ⊢
    rw [show j*(21*h) = (21*j)*h by ring]
    exact marks_mem (by omega)
  have hlocal : (R2.CanonDeep.marks n (21*h)).map (fun j => (R2.CanonDeep.marks m h).idxOf j) = R2.CanonDeep.marks n 21 := by
    apply List.ext_getElem (by simp [R2.CanonDeep.marks])
    intro i hi _
    simp only [List.length_map,R2.CanonDeep.marks,vl_len] at hi
    simp only [List.getElem_map,R2.CanonDeep.marks,vl_get]
    rw [show i*(21*h) = (i*21)*h by ring]
    exact bound_idx hh (by omega)
  unfold Stage.ascend
  change (do
    if (R2.CanonDeep.marks n (21*h)).length < 2 || !(R2.CanonDeep.marks n (21*h)).all (fun j => (R2.CanonDeep.marks m h).contains j) then none else
      let lc := (R2.CanonDeep.marks n (21*h)).map (fun j => (R2.CanonDeep.marks m h).idxOf j)
      let blocks ← (lc.zip lc.tail).mapM fun (p : Nat × Nat) => BlockRule.coarsen (items t.w m h) p.1 p.2 .firstSegment
      some (lc,(⟨blocks,marks n (21*h)⟩ : Stage ℚ))) = _
  have hlen : ¬(R2.CanonDeep.marks n (21*h)).length < 2 := by simp [R2.CanonDeep.marks]; omega
  simp only [hlen,decide_false,hmem,Bool.not_true,Bool.false_or,Bool.false_eq_true,ite_false,hlocal,consecutive]
  have hfun (i:Nat) (hi:i<n) :
      BlockRule.coarsen (items t.w m h) (i*21) (i*21+21) .firstSegment
        = some (seg (t.u i) i (21*h)) := by
    rw [Nat.mul_comm i 21]
    exact (coarsen_prefix (linePre t h fit) (by simp [line,st,items];omega) .firstSegment).trans
      (tile t.cert n h i k hi hh).2.2
  rw [vl_mapM n _ (fun i=>seg (t.u i) i (21*h)) _ hfun]
  rfl



theorem lineLift (t : Lane) (m n h : Nat) (fit : 21*n≤m) (pos : 0<n) (hh : 0<h) :
    liftPrefix (line t m h) (ids n)=some (st t.u n (21*h)) := by
  have get (j : Nat) (hj : j<n+1) :
      ((line t m h).raw)[j*21]? = some (j*(21*h)) := by
    change (R2.CanonDeep.marks m h)[j*21]?=_
    rw [List.getElem?_eq_getElem (by simp [R2.CanonDeep.marks];omega)]
    simp only [R2.CanonDeep.marks,vl_get]
    ring_nf
  unfold liftPrefix
  rw [idStops]
  have mapped : (R2.CanonDeep.marks n 21).mapM (fun j=>(line t m h).raw[j]?) =
      some (R2.CanonDeep.marks n (21*h)) :=
    vl_mapM _ _ _ _ get
  rw [mapped]
  simp [lineAscend t 0 m fit pos hh]
theorem lineMin {l : Lane} {h k m n t : Nat} (hh : 0<h) {p : List Nat}
    (call : publishAt (line l m h) k t = some p) (mem : 2*n ∈ p) : 21*n+10 ≤ m := by
  by_contra! early
  let s := line l m h
  let w := line l (21*n+10) h
  have fit := nextCutFits call mem
  rw [levelCoords] at fit
  have sub : R2.LivePair.coords s <+: R2.LivePair.coords w := coordsPre (linePre l h (by omega))
  have eq := sub.getElem fit
  have eqw : R2.LivePair.coords w = vlist (2*n+2) cut := lineMid l h n hh
  simp only [List.getElem_of_eq eqw, vl_get, oddCut] at eq
  have ht := (true_bounds rule 0 s.items).2 _ (List.getElem_mem (l := R2.LivePair.coords s) fit)
  have count : s.items.length = m := by simp [s,st,items]
  rw [count] at ht
  omega

theorem lineCoord (t : Lane) (h k m : Nat) (hh : 0<h) {j : Nat}
    (fit : j<(R2.Whole.marks rule k (line t m h).items).length) :
    (R2.Whole.marks rule k (line t m h).items)[j] = cut j := by
  have pre := coordsPre (linePre t h (by omega : m≤21*(m+1)))
  have f : j<(R2.LivePair.coords (line t m h)).length := by rwa [levelCoords] at fit
  have val := pre.getElem f
  have top : R2.LivePair.coords (line t (21*(m+1)) h)=bounds (m+1) := lineConf t _ h 0 hh
  rw [List.getElem_of_eq top] at val
  simpa only [List.getElem_of_eq (levelCoords k _),bounds,vl_get] using val

theorem lineDecoded (t : Lane) (h k m n : Nat) (hh : 0<h)
    (room : ∀ j, j<n → 2*(j+1)<(R2.Whole.marks rule k (line t m h).items).length) :
    let ms := R2.Whole.marks rule k (line t m h).items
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
    rw [lineCoord t h k m hh (room j hi),evenCut];omega
  rw [ends,Scratch.WF1M9RevLive.pairs,consecutive]
  unfold R2.LivePair.ids
  apply congrArg (vlist n);funext j;simp [cellID,Nat.mul_comm]

theorem lineBound {t : Lane} {h k m z : Nat} (hh : 0<h) {p : List Nat}
    (pub : publishAt (line t m h) k z=some p) :
    p=evens 0 p.length ∧ p.length≤quota m := by
  obtain ⟨_,_,_,res,_,_,_,_⟩:=(lineSigned t (m+1) h k hh (by omega)).ledger
  have shape:=pathShape (onSuccessfulFuture (linePre t h (by omega : m≤21*(m+1))) pub res)
  refine ⟨shape,?_⟩
  cases l:p.length with
  | zero => omega
  | succ i =>
    have mem : 2*(i+1)∈p := (shape.trans (congrArg (evens 0) l)) ▸ lastEven i
    have fit:=lineMin hh pub mem
    unfold quota;omega

theorem lineCap (t : Lane) (h k m : Nat) (hh : 0<h) : offer k (line t m h) <+: R2.LivePair.ids (quota m) := by
  let s:=line t m h
  let ms:=R2.Whole.marks rule k s.items
  unfold offer
  cases pub : publishAt s k (ms.length-3) with
  | none =>
    change ((((publishAt s k (ms.length-3)).map _).map _).getD []) <+: _
    rw [pub];exact List.nil_prefix
  | some p =>
    obtain ⟨shape,cap⟩:=lineBound hh pub
    change ((((publishAt s k (ms.length-3)).map _).map _).getD []) <+: _
    rw [pub]
    change Scratch.WF1M9RevLive.pairs (0::(p.map (fun j=>ms[j]!))) <+: _
    conv_lhs => rw [shape]
    rw [lineDecoded t h k m p.length hh]
    · exact idsPrefix cap
    · intro j hj
      have inP : 2*(j+1) ∈ p := by
        have sub : evens 0 (j+1) <+: evens 0 p.length := by rw [evIndex,evIndex];exact subVL _ (by omega)
        exact shape ▸ sub.subset (lastEven j)
      exact (Nat.lt_succ_self _).trans (nextCutFits pub inP)

theorem lineLatest (t : Lane) (h k i : Nat) (hh : 0<h) :
    let s:=line t (21*(i+1)+10) h
    publishAt s k ((R2.Whole.marks rule k s.items).length-3)=some (evens 0 (i+1)) := by
  intro s
  rw [levelCoords k,lineMid t h (i+1) hh,vl_len,show 2*(i+1)+2-3=2*i+1 by omega]
  have eq : publishAt s k (2*i+1)=publishAt s 0 (2*i+1) := by unfold publishAt;rw [levelCoords k]
  exact eq.trans (lineWall t h i hh)

theorem lineOffer (t : Lane) (h k i : Nat) (hh : 0<h) :
    offer k (line t (21*(i+1)+10) h)=R2.LivePair.ids (i+1) := by
  simp only [offer];rw [lineLatest t h k i hh]
  apply lineDecoded t h k _ _ hh
  intro j hj;rw [levelCoords,lineMid t h (i+1) hh,vl_len];omega


end R2.Bounded
