import ADReader

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Limits Chan.Proofs.CanonicalTower
open Chan.Proofs.InterfaceLaws
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND R2.Delayed R2.Whole R2.WholeDeep R2.LivePair
namespace R2.AllDepth

theorem ascendPart (t k m:Nat) {n h:Nat} (fit:21*n≤m) (hn:0<n) (hh:0<h) :
   (st (spine t) m h).ascend .firstSegment (R2.CanonDeep.marks n (21*h)) =
    some (R2.CanonDeep.marks n 21,st (spine (t+1)) n (21*h)) := by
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
      let blocks ← (lc.zip lc.tail).mapM fun (p : Nat × Nat) => BlockRule.coarsen (items (spine t) m h) p.1 p.2 .firstSegment
      some (lc,(⟨blocks,marks n (21*h)⟩ : Stage ℚ))) = _
  have hlen : ¬(R2.CanonDeep.marks n (21*h)).length < 2 := by simp [R2.CanonDeep.marks]; omega
  simp only [hlen,decide_false,hmem,Bool.not_true,Bool.false_or,Bool.false_eq_true,ite_false,hlocal,consecutive]
  have hfun (i:Nat) (hi:i<n) :
      BlockRule.coarsen (items (spine t) m h) (i*21) (i*21+21) .firstSegment
        = some (seg (spine (t+1) i) i (21*h)) := by
    rw [Nat.mul_comm i 21]
    exact (coarsen_prefix (itemsPre t h fit) (by simp [row,st,items];omega) .firstSegment).trans
      (cellData t n h i k hi hh).2.2
  rw [vl_mapM n _ (fun i=>seg (spine (t+1) i) i (21*h)) _ hfun]
  rfl



theorem liftIds (t m n h : Nat) (fit : 21*n≤m) (pos : 0<n) (hh : 0<h) :
    liftPrefix (row t m h) (ids n)=some (row (t+1) n (21*h)) := by
  have get (j : Nat) (hj : j<n+1) :
      ((row t m h).raw)[j*21]? = some (j*(21*h)) := by
    change (R2.CanonDeep.marks m h)[j*21]?=_
    rw [List.getElem?_eq_getElem (by simp [R2.CanonDeep.marks];omega)]
    simp only [R2.CanonDeep.marks,vl_get]
    ring_nf
  unfold liftPrefix
  rw [idStops]
  have mapped : (R2.CanonDeep.marks n 21).mapM (fun j=>(row t m h).raw[j]?) =
      some (R2.CanonDeep.marks n (21*h)) :=
    vl_mapM _ _ _ _ get
  rw [mapped]
  simp [ascendPart t 0 m fit pos hh]
theorem boundOnPath {E n a path x} (r : Route E n a path) (mem : x ∈ path) : x ≤ n := by
  induction r with
  | done => simp at mem
  | step _ _ tail ih =>
    rcases List.mem_cons.mp mem with eq | later
    · subst x; exact tail.le
    · exact ih later

/-- 提议包含第 z 个子界序号时，右侧还必须有一份实取子账。 -/
theorem nextCutFits {s : Stage ℚ} {k t z : Nat} {p : List Nat}
    (call : publishAt s k t = some p) (mem : z ∈ p) :
    z+1 < (R2.Whole.marks rule k s.items).length := by
  let ms := R2.Whole.marks rule k s.items
  cases br : netBank s.items ms with
  | none =>
    unfold publishAt at call
    change (netBank s.items ms).bind _ = _ at call
    simp [br] at call
  | some bank =>
    have len := bankCount br
    change ms.length = bank.length+1 at len
    unfold publishAt at call
    change (netBank s.items ms).bind _ = _ at call
    rw [br] at call
    change (bank[t]?).bind _ = _ at call
    obtain ⟨u, _, h⟩ := Option.bind_eq_some_iff.mp call
    change (bank[t+1]?).bind _ = _ at h
    obtain ⟨v, hit, gate⟩ := Option.bind_eq_some_iff.mp h
    change (if Opp (classifyTrend u) (classifyTrend v) then solve _ (t+1) else none) = some p at gate
    split at gate
    · have endBound := boundOnPath (solve_best gate).route mem
      have room := (List.getElem_of_getElem? hit).choose
      change z+1 < ms.length
      omega
    · contradiction

theorem gatedMin {l h k m n t : Nat} (hh : 0<h) {p : List Nat}
    (call : publishAt (row l m h) k t = some p) (mem : 2*n ∈ p) : 21*n+10 ≤ m := by
  by_contra! early
  let s := row l m h
  let w := row l (21*n+10) h
  have fit := nextCutFits call mem
  rw [levelCoords] at fit
  have sub : coords s <+: coords w := coordsPre (itemsPre l h (by omega))
  have eq := sub.getElem fit
  have eqw : coords w = vlist (2*n+2) cut := midpoint l h n hh
  simp only [List.getElem_of_eq eqw, vl_get, oddCut] at eq
  have ht := (true_bounds rule 0 s.items).2 _ (List.getElem_mem (l := coords s) fit)
  have count : s.items.length = m := by simp [s,st,items]
  rw [count] at ht
  omega

theorem lastEven (i : Nat) : 2*(i+1) ∈ evens 0 (i+1) := by
  rw [evIndex]
  have fit : i < (vlist (i+1) (fun j => 2*(0+j+1))).length := by simp
  simpa only [vl_get, Nat.zero_add] using List.getElem_mem (l := vlist (i+1) (fun j => 2*(0+j+1))) fit


end R2.AllDepth
