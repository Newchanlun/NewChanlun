import BoundLane
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Order Chan.Defs.Path Chan.Defs.Limits
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws ChanLab.Tower
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND R2.Delayed R2.Whole R2.WholeDeep R2.LivePair
open R2.Directional R2.Interval R2.AllDepth
namespace R2.Bounded
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
theorem lineWall (t : Lane) (h n : Nat) (hh : 0<h) :
    publishAt (line t (21*(n+1)+10) h) 0 (2*n+1) = some (evens 0 (n+1)) := by
  let a := line t (21*(n+1)) h
  let b := line t (21*(n+1)+10) h
  let c := line t (21*(n+2)) h
  have ab : a.items <+: b.items := linePre t h (by omega)
  have bc : b.items <+: c.items := linePre t h (by omega)
  have A : SignedRow 0 (n+1) a := lineSigned t _ h 0 hh (by omega)
  have C : SignedRow 0 (n+2) c := lineSigned t _ h 0 hh (by omega)
  have B : R2.LivePair.coords b = vlist (2*(n+1)+2) cut := lineMid t h (n+1) hh
  obtain ⟨af,ap,ar,ad,_,al,_,_⟩ := A.ledger
  obtain ⟨cf,_,cr,_,_,cl,_,cells⟩ := C.ledger
  rw [←A.confirmed] at ar
  rw [←C.confirmed] at cr
  have ok := lineHealthy t (21*(n+1)+10) h hh
  rw [domain] at ok
  obtain ⟨bf,br⟩ := Option.isSome_iff_exists.mp ok
  change netBank b.items (R2.LivePair.coords b) = some bf at br
  have bl := bankCount br
  change (R2.LivePair.coords b).length=bf.length+1 at bl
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
  let E := fun i j => (fixedF b.items (R2.LivePair.coords b) bf i j).isSome
  have ca : (R2.LivePair.coords a).length=2*(n+1)+1 := by rw [show R2.LivePair.coords a=bounds (n+1) from A.confirmed]; simp [bounds]
  have edges := fixed_prefix ab (R2.LivePair.coords a) (R2.LivePair.coords b) af bf (2*(n+1)) (coordsPre ab) booksAB
    (by omega) (by omega) (fun j _ => (true_bounds rule 0 a.items).2 _ (List.getElem_mem _))
  have da : decompose (fixedF a.items (R2.LivePair.coords a) af) (2*(n+1))=some (evens 0 (n+1),ap) := by
    change (netBank a.items (R2.LivePair.coords a)).bind _ = _ at ad
    rw [ar] at ad
    change decompose _ ((R2.LivePair.coords a).length-1)=_ at ad
    simpa only [ca,Nat.add_sub_cancel] using ad
  have best : Best E (2*(n+1)) 0 (evens 0 (n+1)) := bestCong edges (recovered da).1
  obtain ⟨path,sol⟩ := Option.isSome_iff_exists.mp ((solve_iff _ _).2 ⟨_,best.route⟩)
  have solution : solve E (2*(n+1)) = some (evens 0 (n+1)) :=
    sol.trans (congrArg some ((solve_best sol).unique best))
  change publishAt b 0 (2*n+1) = _
  unfold publishAt
  change (netBank b.items (R2.LivePair.coords b)).bind _ = _
  rw [br]
  change (bf[2*n+1]?).bind _ = _
  rw [List.getElem?_eq_getElem (by omega : 2*n+1<bf.length)]
  change (bf[2*n+1+1]?).bind _ = _
  rw [show 2*n+1+1=2*(n+1) by omega,List.getElem?_eq_getElem (by omega : 2*(n+1)<bf.length)]
  change (if Opp _ _ then solve E _ else none) = _
  rw [opp]
  exact solution

theorem lineReal (t : Lane) (h k i m : Nat) (hh:0<h) (time:21*(i+1)+10≤m) :
    OnBooks (line t m h) k i := by
  let s:=line t m h
  let old:=line t (21*(i+1)) h
  let mid:=line t (21*(i+1)+10) h
  have pre : old.items<+:s.items := linePre t h (by omega)
  have after : mid.items<+:s.items := linePre t h time
  have A : SignedRow 0 (i+1) old := lineSigned t _ h 0 hh (by omega)
  have cutAt (j:Nat) (hj:j≤2*(i+1)) : (R2.LivePair.coords s)[j]?=some (cut j) := by
    apply coordAt pre
    rw [show R2.LivePair.coords old=bounds (i+1) from A.confirmed,
        List.getElem?_eq_getElem (by simp [bounds];omega)]
    simp [bounds]
  obtain ⟨⟨path,ps⟩,read⟩:=Option.isSome_iff_exists.mp (lineHealthy t m h hh)
  have can: (netBank s.items (R2.LivePair.coords s)).isSome=true := (domain s 0).symm.trans (by rw [read];rfl)
  obtain ⟨bank,br⟩:=Option.isSome_iff_exists.mp can
  have inc:=onSuccessfulFuture (s:=mid) (s':=s) after (lineWall t h i hh) read
  obtain ⟨rest,pathEq⟩:=inc
  have booksRead:=getBooks br read
  rw [←pathEq] at booksRead
  obtain ⟨g,fg,pg⟩:=bookAt 0 i rest booksRead
  simp only [Nat.zero_add] at fg
  have left:=cutAt (2*i) (by omega)
  have middle:=cutAt (2*i+1) (by omega)
  have right:=cutAt (2*(i+1)) (by omega)
  rw [evenCut] at left right
  rw [oddCut] at middle
  have len:=bankCount br
  change (R2.LivePair.coords s).length=bank.length+1 at len
  have bd:2*(i+1)<(R2.LivePair.coords s).length:=(List.getElem_of_getElem? right).choose
  have hL : 2*i<bank.length := by omega
  have hR : 2*i+1<bank.length := by omega
  let l:=bank[2*i]
  let r:=bank[2*i+1]
  have ls : R2.Directional.sameTrend s.items (21*i) (21*i+10)=some l := bankAt br left middle hL
  have rs : R2.Directional.sameTrend s.items (21*i+10) (21*i+21)=some r := by
    apply bankAt br middle _ hR
    simpa only [show 2*i+1+1=2*(i+1) by omega,show 21*(i+1)=21*i+21 by omega] using right
  obtain ⟨_,_,_,_,_,_,_,cells⟩:=A.ledger
  obtain ⟨u,_,_,_,_⟩:=cells i (by omega)
  have T (a b:Nat) (hb:b≤old.items.length) :
      R2.Directional.target s.items a b=R2.Directional.target old.items a b := by
    rw [←R2.Directional.target_clip _ _ _ (hb.trans pre.length_le),←R2.Directional.clip_eq pre hb,
      R2.Directional.target_clip _ _ _ hb]
  have oldLen : old.items.length=21*(i+1) := by simp [old,st,items]
  have ltgt: R2.Directional.target s.items (21*i) (21*i+10)=some (flag i) := (T _ _ (by omega)).trans u.ltgt
  have rtgt: R2.Directional.target s.items (21*i+10) (21*i+21)=some (flag i) := (T _ _ (by omega)).trans u.rtgt
  have gtgt: R2.Directional.target s.items (21*i) (21*i+21)=some (flag i) := (T _ _ (by omega)).trans u.gtgt
  have typeOf {a b : Nat} {f : Finished s.items} (tg:R2.Directional.target s.items a b=some (flag i))
      (rd:R2.Directional.sameTrend s.items a b=some f) : classifyTrend f=some (flag i) := by
    unfold R2.Directional.sameTrend at rd; rw [tg] at rd; exact (R2.Interval.search_sound rd).2.2
  have lk:=typeOf ltgt ls
  have rk:=typeOf rtgt rs
  have ex : (bank.map Finished.centers).extract (2*i) (2*(i+1))=[l.centers,r.centers] := by
    apply List.ext_getElem (by simp; omega)
    intro j _ hj; have jj:j=0 ∨ j=1 := by simp at hj;omega
    rcases jj with rfl|rfl <;> simp [List.extract,l,r]
  have glued : prescribed s.items (21*i) (21*i+21) (l.centers++r.centers)=some g := by
    simpa [fixedF,bookOracle,oracle,left,right,ex,show 21*(i+1)=21*i+21 by omega] using fg
  obtain ⟨v,kg⟩:=Option.isSome_iff_exists.mp (fixed_hit glued).2.2.2
  have sign:=innerKind fg (r:=2*i) (by omega) (by omega) (by omega) (trendFlag i) lk kg
  let trio : Trio s.items (21*i) (21*i+10) (21*i+21) (flag i) :=
    ⟨l,r,g,ls,rs,glued,lk,rk,sign ▸ kg,ltgt,rtgt,gtgt⟩
  refine ⟨fun j hj=>?_,bank,ps,path,trio,?_,?_,?_,?_,pg,?_,(fixed_hit glued).2.2.1⟩
  · rw [levelCoords]; exact cutAt _ (by omega)
  · rw [levelCoords];exact br
  · have keq:result k s=result 0 s := by unfold result; rw [levelCoords k]
    exact keq.trans read
  · exact List.getElem?_eq_getElem hL
  · exact List.getElem?_eq_getElem hR
  · rw [levelCoords]; exact fg


end R2.Bounded
