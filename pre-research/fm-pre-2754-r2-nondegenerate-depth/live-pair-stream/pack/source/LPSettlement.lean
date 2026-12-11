import LPArchive
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Limits Chan.Proofs.CanonicalTower
open Chan.Proofs.InterfaceLaws ChanLab.Tower
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND R2.Delayed R2.Whole R2.WholeDeep
namespace R2.LivePair

theorem coordAt {s u : Stage ℚ} (pre : s.items <+: u.items) {j v : Nat}
    (hv : (coords s)[j]?=some v) : (coords u)[j]?=some v := by
  obtain ⟨bound,eq⟩ := List.getElem_of_getElem? hv
  have sub := coordsPre pre
  rw [List.getElem?_eq_getElem (bound.trans_le sub.length_le),←sub.getElem bound,eq]

theorem bankAt {s : Stage ℚ} {fs:List (Finished s.items)} (br : netBank s.items (coords s)=some fs)
    {j a b : Nat} (first : (coords s)[j]?=some a) (last : (coords s)[j+1]?=some b)
    (hj : j<fs.length) : R2.Directional.sameTrend s.items a b=some fs[j] := by
  let ms := coords s
  have len := bankCount br
  change ms.length=fs.length+1 at len
  have fit : j<(ms.zip ms.tail).length := by simp [len]; omega
  have hit:=pickSpec (fun (c:Nat×Nat)=>R2.Directional.sameTrend s.items c.1 c.2) (ms.zip ms.tail) br j fit
  have a' : ms[j]=a := (List.getElem_of_getElem? first).choose_spec
  have b' : ms[j+1]=b := (List.getElem_of_getElem? last).choose_spec
  rw [←a',←b']
  simpa [List.getElem_tail] using hit

theorem bookAt {W:Type} {F:Nat→Nat→Option W} (a n : Nat) (tail : List Nat) {ps : List W}
    (read : books F (2*a) (evens a (n+1)++tail)=some ps) :
    ∃ g, F (2*(a+n)) (2*(a+n+1))=some g ∧ ps[n]?=some g := by
  change (do return (←F (2*a) (2*(a+1))) :: (←books F (2*(a+1)) (evens (a+1) n++tail))) = _ at read
  cases x:F (2*a) (2*(a+1)) with
  | none => simp [x] at read
  | some g =>
    cases y:books F (2*(a+1)) (evens (a+1) n++tail) with
    | none => simp [x,y] at read
    | some gs =>
      simp [x,y] at read; subst ps
      cases n with
      | zero => exact ⟨g,by simpa using x,rfl⟩
      | succ d =>
        obtain ⟨z,hit,e⟩ := bookAt (a+1) d tail y
        exact ⟨z,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hit,e⟩
termination_by n

theorem getBooks {s:Stage ℚ} {bank ps:List (Finished s.items)} {path:List Nat}
    (br:netBank s.items (coords s)=some bank) (r:result 0 s=some (path,ps)) :
    books (fixedF s.items (coords s) bank) 0 path=some ps := by
  change (netBank s.items (coords s)).bind _=_ at r
  rw [br] at r
  change decompose _ _=_ at r
  unfold decompose at r
  cases f:solve (fun i j=>(fixedF s.items (coords s) bank i j).isSome) ((coords s).length-1) with
  | none => simp [f] at r
  | some p =>
    cases g:books (fixedF s.items (coords s) bank) 0 p with
    | none => simp [f,g] at r
    | some v => simp [f,g] at r; obtain ⟨rfl,rfl⟩ := r; exact g

/-- 直接从当前确认行、当前银行、当前返回父表解出两个真子和其父。 -/
structure OnBooks (s:Stage ℚ) (k i:Nat) : Prop where
  cuts : ∀ r, r<3 → (R2.Whole.marks rule k s.items)[2*i+r]?=some (cut (2*i+r))
  actual : ∃ (bank ps:List (Finished s.items)) (path:List Nat)
      (u:Trio s.items (21*i) (21*i+10) (21*i+21) (flag i)),
    netBank s.items (R2.Whole.marks rule k s.items)=some bank ∧ result k s=some (path,ps) ∧
    bank[2*i]?=some u.l ∧ bank[2*i+1]?=some u.r ∧ ps[i]?=some u.g ∧
    fixedF s.items (R2.Whole.marks rule k s.items) bank (2*i) (2*(i+1))=some u.g ∧
    u.g.centers=u.l.centers++u.r.centers

theorem realAt (t h k i m : Nat) (hh:0<h) (time:21*(i+1)+10≤m) :
    OnBooks (row t m h) k i := by
  let s:=row t m h
  let old:=row t (21*(i+1)) h
  let mid:=row t (21*(i+1)+10) h
  have pre : old.items<+:s.items := itemsPre t h (by omega)
  have after : mid.items<+:s.items := itemsPre t h time
  have A : SignedRow 0 (i+1) old := signedRow t _ h 0 hh (by omega)
  have cutAt (j:Nat) (hj:j≤2*(i+1)) : (coords s)[j]?=some (cut j) := by
    apply coordAt pre
    rw [show coords old=bounds (i+1) from A.confirmed,
        List.getElem?_eq_getElem (by simp [bounds];omega)]
    simp [bounds]
  obtain ⟨⟨path,ps⟩,read⟩:=Option.isSome_iff_exists.mp (healthyRow t m h hh)
  have can: (netBank s.items (coords s)).isSome=true := (domain s 0).symm.trans (by rw [read];rfl)
  obtain ⟨bank,br⟩:=Option.isSome_iff_exists.mp can
  have inc:=onSuccessfulFuture (s:=mid) (s':=s) after (wallRead t h i hh) read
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
  change (coords s).length=bank.length+1 at len
  have bd:2*(i+1)<(coords s).length:=(List.getElem_of_getElem? right).choose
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

theorem actualEvery (i q:Nat) (published:i<(archive (hist q)).length) : OnBooks (tape q) 0 i := by
  have h:=(entryTime i q).1 published
  have qq:q=q-2+2:=by unfold release at h;omega
  rw [qq,baseAt];exact realAt 0 1 0 i _ (by decide) (by unfold release at h;omega)

end R2.LivePair
