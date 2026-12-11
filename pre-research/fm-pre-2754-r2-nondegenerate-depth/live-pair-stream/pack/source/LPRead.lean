import LPClock
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Limits Chan.Proofs.CanonicalTower
open Chan.Proofs.InterfaceLaws ChanLab.Tower
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND R2.Delayed R2.Whole R2.WholeDeep
namespace R2.LivePair

theorem levelCoords (k : Nat) (s : Stage ℚ) : R2.Whole.marks rule k s.items = coords s := by
  have same (p : List Nat) (i : Nat) : confirmedWalk rule k s.items p i = confirmedWalk rule 0 s.items p i := by
    induction p,i using confirmedWalk.induct rule k s.items with
    | case1 p i j w c ih =>
      have w0 : winners rule 0 s.items p i=[j] := w
      have c0 : rule.confirmed 0 s.items p i j=true := c
      rw [confirmed_cons w c,confirmed_cons w0 c0,ih]
    | case2 p i j w c =>
      have w0 : winners rule 0 s.items p i=[j] := w
      have c0 : ¬rule.confirmed 0 s.items p i j=true := c
      have neg (u : Nat) (w' : winners rule u s.items p i=[j]) (c' : ¬rule.confirmed u s.items p i j=true) :
          confirmedWalk rule u s.items p i=[] := by
        rw [confirmedWalk]; split
        · rename_i b hb; have eq := (List.cons.inj (hb.symm.trans w')).1; subst b; simp [c']
        · rfl
      rw [neg k w c,neg 0 w0 c0]
    | case3 p i w =>
      have stop (u : Nat) (w' : ∀ j,winners rule u s.items p i=[j] → False) :
          confirmedWalk rule u s.items p i=[] := by
        rw [confirmedWalk]; split
        · rename_i b hb; exact (w' _ hb).elim
        · rfl
      rw [stop k w,stop 0 w]
  exact congrArg (List.cons 0) (same [] 0)

theorem coordsPre {s u : Stage ℚ} (pre : s.items <+: u.items) : coords s <+: coords u :=
  (List.prefix_cons_inj 0).mpr (confirmedWalk_stable (carryNine_interfaceLaws prm) carry_det 0 pre [] 0).2

theorem getKind {xs:List (Seg ℚ)} {fs:List (Finished xs)} {j : Nat} {z : Finished xs}
    (hit : fs[j]?=some z) {v} (kind : classifyTrend z=v) (hj : j<fs.length) :
    classifyTrend fs[j]=v := by
  rw [List.getElem?_eq_getElem hj] at hit
  exact (Option.some.inj hit) ▸ kind

/-- 最后一个旧格已完整；下一格只确认了左子。此刻原 publishAt 可发到旧格尾。 -/
theorem wallRead (t h n : Nat) (hh : 0<h) :
    publishAt (row t (21*(n+1)+10) h) 0 (2*n+1) = some (evens 0 (n+1)) := by
  let a := row t (21*(n+1)) h
  let b := row t (21*(n+1)+10) h
  let c := row t (21*(n+2)) h
  have ab : a.items <+: b.items := itemsPre t h (by omega)
  have bc : b.items <+: c.items := itemsPre t h (by omega)
  have A : SignedRow 0 (n+1) a := signedRow t _ h 0 hh (by omega)
  have C : SignedRow 0 (n+2) c := signedRow t _ h 0 hh (by omega)
  have B : coords b = vlist (2*(n+1)+2) cut := midpoint t h (n+1) hh
  obtain ⟨af,ap,ar,ad,_,al,_,_⟩ := A.ledger
  obtain ⟨cf,_,cr,_,_,cl,_,cells⟩ := C.ledger
  rw [←A.confirmed] at ar
  rw [←C.confirmed] at cr
  have ok := healthyRow t (21*(n+1)+10) h hh
  rw [domain] at ok
  obtain ⟨bf,br⟩ := Option.isSome_iff_exists.mp ok
  change netBank b.items (coords b) = some bf at br
  have bl := bankCount br
  change (coords b).length=bf.length+1 at bl
  rw [B,vl_len] at bl
  have booksAB := bankPrefix (s:=a) (s':=b) ab ar br
  have booksBC := bankPrefix (s:=b) (s':=c) bc br cr
  obtain ⟨p,_,pR,_,_⟩ := cells n (by omega)
  obtain ⟨q,qL,_,_,_⟩ := cells (n+1) (by omega)
  have same1 := sameKinds bf cf (2*n+1) booksBC (by omega)
  have same2 := sameKinds bf cf (2*(n+1)) booksBC (by omega)
  have opp : Opp (classifyTrend bf[2*n+1]) (classifyTrend bf[2*(n+1)]) = true := by
    rw [same1,same2,getKind pR p.rk,getKind qL q.lk]
    exact oppositeFlags n
  let E := fun i j => (fixedF b.items (coords b) bf i j).isSome
  have ca : (coords a).length=2*(n+1)+1 := by rw [show coords a=bounds (n+1) from A.confirmed]; simp [bounds]
  have edges := fixed_prefix ab (coords a) (coords b) af bf (2*(n+1)) (coordsPre ab) booksAB
    (by omega) (by omega) (fun j _ => (true_bounds rule 0 a.items).2 _ (List.getElem_mem _))
  have da : decompose (fixedF a.items (coords a) af) (2*(n+1))=some (evens 0 (n+1),ap) := by
    change (netBank a.items (coords a)).bind _ = _ at ad
    rw [ar] at ad
    change decompose _ ((coords a).length-1)=_ at ad
    simpa only [ca,Nat.add_sub_cancel] using ad
  have best : Best E (2*(n+1)) 0 (evens 0 (n+1)) := bestCong edges (recovered da).1
  obtain ⟨path,sol⟩ := Option.isSome_iff_exists.mp ((solve_iff _ _).2 ⟨_,best.route⟩)
  have solution : solve E (2*(n+1)) = some (evens 0 (n+1)) :=
    sol.trans (congrArg some ((solve_best sol).unique best))
  change publishAt b 0 (2*n+1) = _
  unfold publishAt
  change (netBank b.items (coords b)).bind _ = _
  rw [br]
  change (bf[2*n+1]?).bind _ = _
  rw [List.getElem?_eq_getElem (by omega : 2*n+1<bf.length)]
  change (bf[2*n+1+1]?).bind _ = _
  rw [show 2*n+1+1=2*(n+1) by omega,List.getElem?_eq_getElem (by omega : 2*(n+1)<bf.length)]
  change (if Opp _ _ then solve E _ else none) = _
  rw [opp]
  exact solution

end R2.LivePair
