import EntryRead
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs
namespace R2.Head
universe u v
variable {P:Type u} [LinearOrder P] {S:Type v} [DecidableEq S]
def turn (a b c:Bar P):Option FractalKind:=
 match classifyTriple a b c with | some .top=>some .top | some .bottom=>some .bottom | _=>none
def cell (m:Reader P S) (t:Table P S) (b:Bar P):Option FractalKind→Table P S × List (Tag P S)
 | none=>(pushBar t b,[])
 | some k=>let res:=readTag m t k b; (pushBar (disk t k b res.own) b,[res])
def sweep (m:Reader P S) (t:Table P S):List (Bar P)→Table P S × List (Tag P S)
 | a::b::c::l=>let z:=cell m t b (turn a b c)
               let rest:=sweep m z.1 (b::c::l)
               (rest.1,z.2++rest.2)
 | _=>(t,[])
def empty:Table P S:=⟨[],by simp⟩
theorem winCases (i:Nat) (a b c:K P):
 (window3 i a b c=[] ∧ turn a.range b.range c.range=none) ∨
 ∃x,window3 i a b c=[x] ∧ x.center=i+1 ∧ x.middle=b ∧ turn a.range b.range c.range=some x.kind:=by
 cases h:classifyTriple a.range b.range c.range with
 | none=>left;simp [window3,scanFractalsFrom,turn,h]
 | some k=>cases k <;> simp [window3,scanFractalsFrom,turn,h,LocalFractal.center] <;> split <;> simp_all
theorem floorScan (i:Nat) (xs:List (K P)) (x:Fr P) (m:x∈scanFractalsFrom i xs):i+1≤x.center:=by
 match xs with
 | []|[_]|[_,_]=>simp [scanFractalsFrom] at m
 | a::b::c::t=>
   rw [scanHead] at m;rcases List.mem_append.mp m with mem|mem
   · rcases winCases i a b c with ⟨z,_⟩|⟨p,z,eq,_,_⟩
     · simp [z] at mem
     · simp [z] at mem;subst p;omega
   · have:=floorScan (i+1) (b::c::t) x mem;omega
termination_by xs.length
abbrev eAt (bars:List (K P)) (a b:Fr P):Bool:=decide (ValidPenPair oldPenRule bars a b)
theorem noBack (bs:List (K P)) (a b:Fr P) (h:b.center≤a.center):eAt bs a b=false:=by
 apply decide_eq_false;intro ed;have:=ed.2.1;unfold LocalFractal.center at h;omega
def allGood (m:Reader P S) (bars:List (K P)) (rs:List (Node P S)):Prop:=
 ∀z∈rs,Cert m (eAt bars) (scanLocalFractals bars) z.1 z.2
def ContextOK (m:Reader P S) (bars:List (K P)) (pre:List (K P)) (xs:List (K P)) (rs:List (Node P S)) (t:Table P S):Prop:=
 bars=pre++xs ∧ scanLocalFractals bars=rs.map Prod.fst++scanFractalsFrom pre.length xs ∧
 Same t.1 (picture (pre++xs.take 1) rs) ∧ allGood m bars rs ∧ (∀z∈rs,z.1.center≤(pre++xs.take 1).length)
theorem sweepCert (m:Reader P S) (pol:InitIncludePolicy) (h:List (Bar P)) (pre xs:List (K P)) (rs:List (Node P S)) (t:Table P S)
 (ctx:ContextOK m (norm pol h) pre xs rs t):
 List.Forall₂ (Cert m (eAt (norm pol h)) (scanLocalFractals (norm pol h))) (scanFractalsFrom pre.length xs) (sweep m t (xs.map MergedBar.range)).2:=by
 match xs with
 | []|[_]|[_,_]=>simp [scanFractalsFrom,sweep]
 | a::b::c::ls=>
   let bs:=norm pol h
   obtain ⟨split,partition,sim,known,early⟩:=ctx
   change Same t.1 (picture (pre++[a]) rs) at sim
   change ∀z∈rs,z.1.center≤(pre++[a]).length at early
   let e:=eAt bs
   have zero:bs=(pre++[a])++b::c::ls:=by simpa [List.append_assoc] using split
   rw [scanHead] at partition ⊢
   have span:(pre++[a]).length=pre.length+1:=by simp
   have glob:∀z∈rs,z.1∈scanLocalFractals bs ∧ z.1.center≤(pre++[a]).length:=by
     intro z hz;exact ⟨partition ▸ List.mem_append_left _ (List.mem_map.mpr ⟨z,hz,rfl⟩),early _ hz⟩
   rcases winCases pre.length a b c with ⟨wn,tr⟩|⟨x,wn,here,mid,tr⟩
   · simp only [List.map_cons,sweep,tr,cell,wn,List.nil_append]
     have later:=sweepCert m pol h (pre++[a]) (b::c::ls) rs (pushBar t b.range) (by
       refine ⟨zero,?_,?_,known,?_⟩
       · simpa [wn,span] using partition
       · exact growSame t (pre++[a]) rs early sim b
       · intro z hz;have zz:=early z hz;simp at zz ⊢;omega)
     rw [span] at later;exact later
   · have part:scanLocalFractals bs=rs.map Prod.fst++(x::scanFractalsFrom (pre.length+1) (b::c::ls)):=by simpa [wn] using partition
     have mem:x∈scanLocalFractals bs:=by rw [part];simp
     have fixed:x.center=(pre++[a]).length:=here.trans span.symm
     let tag:=readTag m t x.kind b.range
     have eq:tag=build m rs (fun z=>e z x) (mark x):=by
       have g:=rawObserve m pol h (pre++[a]) (b::c::ls) x rs t sim zero fixed (by simp [mid]) mem glob
       simpa only [tag,mid] using g
     have cert:Cert m e (scanLocalFractals bs) x tag:=by
       rw [eq];apply novel _ _ _ _ _ _ part _ (fun z hz=>(known _ hz).1)
       intro q hq;rcases List.mem_cons.mp hq with rfl|later
       · exact noBack _ _ _ le_rfl
       · exact noBack _ _ _ (by have mm:=floorScan (pre.length+1) _ _ later;omega)
     let next:=disk t x.kind b.range tag.own
     have ns:Same next.1 (picture (pre++[a]) (rs++[(x,tag)])):=by
       simpa only [next,mid] using diskSame t (pre++[a]) rs sim x tag fixed
     have ne:∀z∈rs++[(x,tag)],z.1.center≤(pre++[a]).length:=by
       intro z hz;rcases List.mem_append.mp hz with p|p
       · exact early _ p
       · simp at p;subst z;exact fixed.le
     have recur:=sweepCert m pol h (pre++[a]) (b::c::ls) (rs++[(x,tag)]) (pushBar next b.range) (by
       refine ⟨zero,?_,growSame next _ _ ne ns b,?_,?_⟩
       · simpa [List.append_assoc,span] using part
       · intro z hz;rcases List.mem_append.mp hz with p|p
         · exact known _ p
         · simp at p;subst z;exact cert
       · intro z hz;have h0:=ne z hz;simp at h0 ⊢;omega)
     rw [span] at recur
     simpa only [List.map_cons,sweep,tr,cell,wn,List.cons_append,List.nil_append] using (List.Forall₂.cons cert recur)
termination_by xs.length
theorem fromPrices (m:Reader P S) (pol:InitIncludePolicy) (h:List (Bar P)):
 List.Forall₂ (Cert m (eAt (norm pol h)) (scanLocalFractals (norm pol h))) (scanLocalFractals (norm pol h))
 (sweep m empty ((norm pol h).map MergedBar.range)).2:=
 sweepCert m pol h [] _ [] empty ⟨rfl,rfl,(fun _=>rfl),(by simp [allGood]),(by simp)⟩
#print axioms fromPrices
end R2.Head
