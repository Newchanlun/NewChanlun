import LPRead
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Limits Chan.Proofs.CanonicalTower
open Chan.Proofs.InterfaceLaws ChanLab.Tower
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND R2.Delayed R2.Whole R2.WholeDeep
namespace R2.LivePair

def cellID (i : Nat) := (21*i,21*i+21)
def ids (n : Nat) := vlist n cellID
def release (n : Nat) := 21*n+12

def stageIDs (s : Stage ℚ) := (result 0 s).map (fun a=>a.2.map (fun f=>(f.first,f.stop)))

theorem fullSnapshot (n : Nat) (hn : 0<n) :
    snap (hist (21*n+2)) = some (ids n) := by
  have A := signedRow 0 n 1 0 (by decide) hn
  obtain ⟨_,ps,_,res,_,_,len,all⟩ := A.ledger
  change stageIDs (tape (21*n+2))=_
  rw [baseAt,stageIDs,res]
  apply congrArg some
  apply List.ext_getElem (by simp [ids,len])
  intro i hi _
  have ii:i<n := by simpa [len] using hi
  obtain ⟨u,_,_,pg,_⟩ := all i ii
  have ep := fixed_hit u.pg
  have ig:i<ps.length := by omega
  rw [List.getElem?_eq_getElem ig] at pg
  simp [ids,Option.some.inj pg,cellID,ep]

theorem observedBase (m : Nat) : observed (hist (m+2)) = coords (row 0 m 1) := by
  change coords (tape (m+2))=_; rw [baseAt]

theorem evIndex (i n : Nat) : evens i n = vlist n (fun j=>2*(i+j+1)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [evens,vl_succ,ih]; congr 1
    apply congrArg (vlist n); funext j; omega

theorem offeredAt (m : Nat) :
    offered (hist (release (m+1))) = ids (m+1) := by
  let n := m+1
  let h := hist (release n)
  have tm : release n = (21*n+10)+2 := by rfl
  have ms : observed h=vlist (2*n+2) cut := by
    dsimp only [h]; rw [tm,observedBase,midpoint 0 1 n (by decide)]
  have atWall : (observed h).length-3=2*m+1 := by rw [ms,vl_len]; dsimp [n]; omega
  have pub : publishAt (tape (release n)) 0 (2*m+1)=some (evens 0 n) := by
    rw [tm,baseAt]; exact wallRead 0 1 m (by decide)
  have ur : 0 :: ((evens 0 n).map fun j=>(observed h)[j]!) = R2.CanonDeep.marks n 21 := by
    rw [ms,evIndex]; unfold R2.CanonDeep.marks; rw [vl_succ n (fun i=>i*21)]
    apply congrArg (List.cons 0)
    apply List.ext_getElem (by simp)
    intro i hi _
    have ii:i<n := by simpa using hi
    have hit:2*(0+i+1)<(vlist (2*n+2) cut).length := by simp; omega
    simp only [List.getElem_map,vl_get,getElem!_pos (vlist (2*n+2) cut) (2*(0+i+1)) hit,evenCut]
    omega
  change offered h=ids n
  unfold offered rawAt; rw [atWall]
  change ((((publishAt (tape (release n)) 0 (2*m+1)).map _).map _).getD _) = _
  rw [pub]
  change Scratch.WF1M9RevLive.pairs (0::((evens 0 n).map fun j=>(observed h)[j]!))=_
  rw [ur,Scratch.WF1M9RevLive.pairs,consecutive]
  unfold ids; apply congrArg (vlist n); funext i
  simp [cellID,Nat.mul_comm]

theorem archiveAtLeast (n q : Nat) (hq : release n ≤ q) :
    ids n <+: archive (hist q) := by
  cases n with
  | zero => exact List.nil_prefix
  | succ m =>
    obtain ⟨⟨p,fs⟩,res⟩ := Option.isSome_iff_exists.mp (healthyEveryQuote (release (m+1)))
    have ok : snap (hist (release (m+1)))=some (fs.map fun f=>(f.first,f.stop)) := by
      change (result 0 (tape _)).map _=_; rw [res]; rfl
    have sub := latestIn ok
    rw [offeredAt] at sub
    obtain ⟨tail,eq⟩ := prefixMono theTick hq
    change ids (m+1) <+: archive (prefixOf theTick q)
    rw [←eq]
    exact sub.trans (archiveMono _ _)

theorem archiveUpper (q : Nat) : archive (hist q) <+: ids (q+1) := by
  exact archiveGood _ _ (prefixMono theTick (by omega : q≤21*(q+1)+2)) (fullSnapshot _ (by omega))

theorem idsPrefix {a b:Nat} (h:a≤b) : ids a <+: ids b := by
  unfold ids; rw [show b=a+(b-a) by omega,vl_join]; exact List.prefix_append _ _

theorem exactShape (q : Nat) : archive (hist q)=ids (archive (hist q)).length := by
  let xs := archive (hist q)
  have sub := archiveUpper q
  have cap : xs.length ≤ q+1 := by simpa [xs,ids] using sub.length_le
  rcases List.prefix_or_prefix_of_prefix sub (idsPrefix cap) with smaller|larger
  · exact smaller.eq_of_length (by simp [ids,xs])
  · exact (larger.eq_of_length (by simp [ids,xs])).symm

theorem lengthCap (m : Nat) : (archive (hist (m+2))).length ≤ m/21 := by
  let xs := archive (hist (m+2))
  obtain ⟨⟨_,fs⟩,res⟩ := Option.isSome_iff_exists.mp (healthyEveryQuote (m+2))
  have ok : snap (hist (m+2))=some (fs.map fun f=>(f.first,f.stop)) := by
    change (result 0 (tape _)).map _=_; rw [res]; rfl
  have sub := archiveGood _ _ (List.prefix_refl _) ok
  change xs.length≤m/21
  by_contra! excess
  have ii : m/21<xs.length := excess
  have el := List.getElem_mem (l:=xs) ii
  have val : xs[m/21]=cellID (m/21) := by
    rw [List.getElem_of_eq (exactShape _) ii]; exact vl_get _ _ _ _
  rw [val] at el
  have hm := sub.subset el
  have seen : cellID (m/21) ∈ (snap (hist (m+2))).getD [] := by simpa [ok] using hm
  have bound := (snapEnds _ seen).2
  rw [observedBase] at bound
  have le := (true_bounds rule 0 (row 0 m 1).items).2 _ bound
  simp only [cellID,row,st,items,vl_len] at le
  omega

theorem exactAt (n : Nat) : archive (hist (release n))=ids n := by
  have sub := archiveAtLeast n (release n) le_rfl
  exact (sub.eq_of_length_le (by
    have le:=lengthCap (21*n+10)
    change (archive (hist (release n))).length≤(ids n).length
    simp only [ids,vl_len]; change (archive (hist (21*n+10+2))).length ≤ n; omega)).symm

theorem histMono {a b:Nat} (h:a≤b) : archive (hist a)<+:archive (hist b) := by
  obtain ⟨t,e⟩:=prefixMono theTick h
  unfold hist;rw [←e];exact archiveMono _ _

theorem beforeMark (n r:Nat) (hr:r<10) :
    coords (row 0 (21*n+r) 1)=bounds n := by
  have p:=itemsPre 0 1 (by omega : 21*n+r≤21*(n+1))
  have eq:=marksRestrict p
  rw [conf21 0 (n+1) 1 0 (by decide)] at eq
  unfold coords;rw [eq]; simp only [row,st,items,vl_len]
  have e : bounds (n+1) = (bounds n ++ [21*n+10])++[21*(n+1)] := by
    unfold bounds
    rw [show 2*(n+1)+1=(2*n+1+1)+1 by omega,vl_end,vl_end (2*n+1),
        show 2*n+1+1=2*(n+1) by omega,evenCut,oddCut]
  have old : (bounds n).filter (·≤21*n+r)=bounds n := by
    apply List.filter_eq_self.mpr;intro x hx
    have := (true_bounds rule 0 (row 0 (21*n) 1).items).2 x
    rw [conf21 0 n 1 0 (by decide)] at this
    have b:=this hx; simp only [row,st,items,vl_len] at b
    simpa using (show x≤21*n+r by omega)
  simp [e,List.filter_append,old,show ¬21*n+10≤21*n+r by omega,show ¬21*(n+1)≤21*n+r by omega]

/-- 格已合满但下一格左子尚未确认：实选末两子方向相同，旧程序不提议新父。 -/
theorem offeredQuiet (i r:Nat) (hr:r<10) :
    offered (hist (21*(i+1)+r+2))=[] := by
  let m:=21*(i+1)+r
  let s:=row 0 m 1
  let o:=row 0 (21*(i+1)) 1
  have pre:o.items<+:s.items:=itemsPre 0 1 (by dsimp [m];omega)
  have marksNow:coords s=bounds (i+1):=beforeMark _ r hr
  have A:SignedRow 0 (i+1) o:=signedRow 0 _ 1 0 (by decide) (by omega)
  obtain ⟨bank,_,br,_,_,len,_,all⟩:=A.ledger
  obtain ⟨u,ul,ur,_,_⟩:=all i (by omega)
  have hb:=healthyRow 0 m 1 (by decide)
  rw [domain] at hb
  obtain ⟨fs,rd⟩:=Option.isSome_iff_exists.mp hb
  change netBank s.items (coords s)=some fs at rd
  rw [←A.confirmed] at br
  have mapPre:=bankPrefix (s:=o) (s':=s) pre br rd
  have l:=sameKinds bank fs (2*i) mapPre (by omega)
  have z:=sameKinds bank fs (2*i+1) mapPre (by omega)
  have eq :(observed (hist (m+2))).length-3=2*i := by rw [observedBase,marksNow];simp [bounds];omega
  have no : publishAt s 0 (2*i)=none := by
    have length:=mapPre.length_le; simp only [List.length_map] at length
    have left:classifyTrend fs[2*i]=some (flag i):=l.symm.trans (getKind ul u.lk _)
    have right:classifyTrend fs[2*i+1]=some (flag i):=z.symm.trans (getKind ur u.rk _)
    unfold publishAt
    change (netBank s.items (coords s)).bind _=_
    rw [rd];simp only [Option.bind_some,List.getElem?_eq_getElem (by omega : 2*i<fs.length),
      List.getElem?_eq_getElem (by omega : 2*i+1<fs.length)]
    change (if Opp (classifyTrend fs[2*i]) (classifyTrend fs[2*i+1]) then _ else _) = _
    rw [left,right]
    cases flag i <;> rfl
  change offered (hist (m+2))=_
  unfold offered rawAt;rw [eq]
  change ((((publishAt (tape (m+2)) 0 (2*i)).map _).map _).getD _)=_
  rw [baseAt,no];rfl

theorem idleAt (i r:Nat) (hr:r<10) :
    archive (hist (21*(i+1)+r+2))=archive (hist (21*(i+1)+1)) := by
  have step (j:Nat) (offer:offered (hist (j+1))=[]) : archive (hist (j+1))=archive (hist j) := by
    have sn:hist (j+1)=hist j++[theTick j]:=vl_end _ _
    rw [sn,archiveSnoc,←sn,offer]
    unfold advanceTable
    split
    · rename_i p;exact (p.eq_of_length_le (Nat.zero_le _)).symm
    · rfl
  induction r with
  | zero => exact step _ (offeredQuiet i 0 (by decide))
  | succ j ih => exact (step _ (offeredQuiet i (j+1) hr)).trans (ih (by omega))

theorem entryTime (i q:Nat) :
    i<(archive (hist q)).length ↔ release (i+1)≤q := by
  constructor
  · intro present
    by_contra! early
    have deadline:q≤21*(i+1)+9+2:=by unfold release at early;omega
    have inc:=(histMono deadline).length_le
    rw [idleAt i 9 (by decide)] at inc
    have cap:=lengthCap (21*i+20)
    rw [show 21*i+20+2=21*(i+1)+1 by omega] at cap
    omega
  · intro h
    have sub:=(archiveAtLeast (i+1) q h).length_le
    simp only [ids,vl_len] at sub;omega

/-- 包括开头两拍、未结算尾子和相邻两次发布之间的每一拍。 -/
theorem everyClock (q:Nat) : archive (hist q)=ids ((q-12)/21) := by
  rw [exactShape q]
  congr 1
  have iff:=entryTime
  apply Nat.le_antisymm
  · by_contra! e;have h:=(iff _ q).1 e;unfold release at h;omega
  · by_contra! e
    let n:=(archive (hist q)).length
    have h:release (n+1)≤q:=by unfold release;dsimp [n];omega
    have boom:=(iff n q).2 h
    exact (Nat.lt_irrefl n) boom

end R2.LivePair
