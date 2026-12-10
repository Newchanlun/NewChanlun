import Count
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt Chan.Exec
namespace R2.Binary
structure Counter where
 sealed:Fin 18
 current:Option B
 dir:Dir
def cap (n:Nat):Fin 18:=⟨min n 17,by omega⟩
def tick (s:Counter) (b:B):Counter:=
 match s.current with
 | none=>{s with current:=some b}
 | some a=>if hasInclusion a b then {s with current:=some (R2.SegEmpty.Raw.combine s.dir a b)}
   else ⟨cap (s.sealed.val+1),some b,if a.hi<b.hi then .up else .down⟩
def out (s:Counter):Bool:=s.current.isNone || decide (s.sealed.val<17)
def ctr (pol:InitIncludePolicy):Machine B Bool:=⟨Counter,⟨cap 0,none,pol.initial⟩,tick,out⟩
def proj (s:KlineState F):Counter:=⟨cap s.doneRev.length,s.pending.map MergedBar.range,s.dir⟩
theorem capSucc (n:Nat):cap ((cap n).val+1)=cap (n+1):=by apply Fin.ext;change min (min n 17+1) 17=min (n+1) 17;omega
theorem sync (s:KlineState F) (b:B):proj (s.step b)=tick (proj s) b:=by
 rcases s with ⟨rev,p,d,i⟩
 cases p with
 | none=>rfl
 | some a=>by_cases h:hasInclusion a.range b <;> simp [KlineState.step,proj,tick,h,MergedBar.singleton,R2.SegEmpty.Raw.rangeComb,capSucc]
theorem projectRead (s:KlineState F):out (proj s) = decide (s.read.length<18):=by
 cases s with | mk rev p d n=>cases p <;> simp [out,proj,KlineState.read,cap];omega
theorem runEq (pol:InitIncludePolicy) (h:List B):proj ((klineMachine pol).run h)=(ctr pol).run h:=by
 induction h using List.reverseRecOn with
 | nil=>rfl
 | append_singleton h b ih=>
   simp only [Machine.run,List.foldl_append,List.foldl_cons,List.foldl_nil]
   exact (sync _ _).trans (congrArg (fun s=>tick s b) ih)
theorem counts (pol:InitIncludePolicy) (h:List B):(ctr pol).eval h=decide ((Normal pol h).length<18):=by
 change out ((ctr pol).run h)=_
 rw [←runEq]
 exact (projectRead ((klineMachine pol).run h)).trans (congrArg (fun (xs:List K)=>decide (xs.length<18)) (klineMachine_refines pol h))
instance : Finite Counter:=Finite.of_injective (fun (s:Counter)=>(s.sealed,s.current,s.dir)) (by intro a b e;cases a;cases b;simpa using e)
theorem raw (pol:InitIncludePolicy) (tie:PenTiePolicy):Refines (ctr pol)
 (fun (h:List B)=>(segView 2 pol ⟨oldPenRule,tie⟩ .main h).isEmpty):=by
 intro h;rw [counts];simp only [segView,List.isEmpty_map]
 apply Bool.eq_iff_iff.mpr
 rw [decide_eq_true_eq,List.isEmpty_iff]
 have e:=not_congr (exact18 pol h tie);simpa [not_le] using e.symm
theorem noTwo (pol:InitIncludePolicy) (tie:PenTiePolicy):
 ¬NerodeInfinite (fun (h:List B)=>(segView 2 pol ⟨oldPenRule,tie⟩ .main h).isEmpty):=by
 intro inf
 exact not_finiteStateImpl_of_nerodeInfinite _ inf ⟨ctr pol,inferInstanceAs (Finite Counter),raw pol tie⟩
theorem tiny {P:Type} [LinearOrder P] [Subsingleton P] (r:PenRule) (bs:List (MergedBar P)) (tie:PenTiePolicy):
 parsePens r bs tie=[]:=by
 cases e:parsePens r bs tie with
 | nil=>rfl
 | cons p ps=>
   exfalso
   have h:=Chan.Proofs.PenBridge.parsePens_advances r bs tie p (by rw [e];simp)
   rw [Subsingleton.elim p.start.pivot.extreme p.stop.pivot.extreme] at h
   cases p.dir <;> simp_all [advances]
theorem noTiny (n:Nat) [Subsingleton (Fin n)] (pol:InitIncludePolicy) (p:PenExecParams):
 ¬NerodeInfinite (fun (h:List (GridBar n))=>(segView n pol p .main h).isEmpty):=by
 have constant (h:List (GridBar n)):(segView n pol p .main h).isEmpty=true:=by change (List.map _ (segmentTrace .main (parsePens _ _ _) 0)).isEmpty=true; rw [tiny];rfl
 rintro ⟨hs,w⟩; obtain ⟨t,ne⟩:=w (show (0:Nat)≠1 by decide);simp only [constant] at ne;exact ne rfl
theorem needsThree (pol:InitIncludePolicy) (tie:PenTiePolicy) (claim:SegEmptyNerodeConj pol ⟨oldPenRule,tie⟩ .main):
 ∃n,3≤n ∧ NerodeInfinite (fun (h:List (GridBar n))=>(segView n pol ⟨oldPenRule,tie⟩ .main h).isEmpty):=by
 obtain ⟨n,w⟩:=claim
 cases n with
 | zero=>exact (noTiny 0 _ _ w).elim
 | succ n=>cases n with
   | zero=>exact (noTiny 1 _ _ w).elim
   | succ n=>cases n with
     | zero=>exact (noTwo _ _ w).elim
     | succ n=>exact ⟨_,by omega,w⟩
#print axioms raw
#print axioms noTwo
#print axioms needsThree
end R2.Binary
