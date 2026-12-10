import Decision
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower ChanLab.Tower R2.CanonDeep
namespace R2.RowZero
variable {P:Type} [LinearOrder P]
structure Cursor (P:Type) [LinearOrder P] where
 off:Nat
 startsRev:List Nat
 pending:Option (List (Seg P) × Option Nat)
def start : Cursor P := ⟨0,[],some ([],none)⟩
def marksOf (s:Cursor P) := (s.off :: s.startsRev).reverse
/-- K=none 适用于任意段；19 仅在共端折线条件下生效，不能用于任意交替段。 -/
def feed (K:Option Nat) (s:Cursor P) (a:Seg P) : Cursor P :=
 match s.pending with
 | none=>s
 | some (buf,seed)=>
   let v:=buf++[a]
   let u:=advanceSeed v seed
   if u.any (probe v) then ⟨s.off+v.length,s.off::s.startsRev,some ([],none)⟩
   else if K.any (fun k=>decide (k≤v.length)) then ⟨s.off,s.startsRev,none⟩
   else ⟨s.off,s.startsRev,some (v,u)⟩
def scan (K:Option Nat) (xs:List (Seg P)) := xs.foldl (feed K) start
def CoreWalk (all:List (Seg P)) (s:Cursor P) := confirmedWalk rule 0 all s.startsRev s.off
def Valid (all used:List (Seg P)) (s:Cursor P) : Prop :=
 (0::confirmedRow rule 0 all=marksOf s++CoreWalk all s) ∧
 (∀j≤used.length, rule.confirmed 0 all s.startsRev s.off j=false) ∧
 match s.pending with
 | none=>∀j,rule.confirmed 0 all s.startsRev s.off j=false
 | some (buf,seed)=>∃ pre,used=pre++buf ∧ s.off=pre.length ∧ seed=firstSeedFrom buf 0
def Licensing (K:Option Nat) (all:List (Seg P)) :=
 ∀ L,K=some L→∀ (p:List Nat) (i j:Nat),rule.confirmed 0 all p i j=true→j≤i+L
theorem beginOK (all:List (Seg P)) : Valid all [] start := by
 refine ⟨rfl,?_,⟨[],rfl,rfl,rfl⟩⟩
 intro j hj;apply Bool.eq_false_iff.mpr;intro hc;have b:=bounds hc;change 0<j ∧ _ at b;simp at hj;omega
theorem walkCons {all:List (Seg P)} {p:List Nat} {i j:Nat}
 (hc:rule.confirmed 0 all p i j=true):
 confirmedWalk rule 0 all p i=j::confirmedWalk rule 0 all (i::p) j := by
 have hw:=wins hc
 rw [confirmedWalk];split
 · rename_i b hb;rw [hw] at hb;have e: j=b :=(List.cons.inj hb).1;subst b;simp [hc]
 · rename_i h;exact (h _ hw).elim
theorem progress {K:Option Nat} {all used:List (Seg P)} {s:Cursor P} (a:Seg P)
 (lic:Licensing K all) (hp:used++[a]<+:all) (iv:Valid all used s) :
 Valid all (used++[a]) (feed K s a) := by
 obtain ⟨head,no,phase⟩:=iv
 cases e:s.pending with
 | none=>
   simp only [e] at phase
   simpa only [feed,e,Valid] using And.intro head (And.intro (fun j _=>phase j) phase)
 | some cell=>
   rcases cell with ⟨buf,seed⟩;simp only [e] at phase
   obtain ⟨pre,hpre,hoff,hseed⟩:=phase
   let v:=buf++[a]
   let u:=advanceSeed v seed
   let j:=(used++[a]).length
   have uj:j=pre.length+v.length:=by simp [j,v,hpre,Nat.add_assoc]
   have ltOld (t) (ht:t<j):rule.confirmed 0 all s.startsRev s.off t=false :=no t (by simp [j] at ht;omega)
   have us:u=firstSeedFrom v 0:=by simpa [u,v,hseed] using seedStep buf a
   have tested:rule.confirmed 0 all s.startsRev s.off j=u.any (probe v):=by
     rw [bare ltOld,flag_local hp (le_refl _),us,exactProbe,hpre,List.append_assoc,hoff,List.length_append]
     exact flag_shift pre v 0 v.length
   by_cases hit:u.any (probe v)=true
   · have yes:=tested.trans hit
     have eff:feed K s a=⟨j,s.off::s.startsRev,some ([],none)⟩:=by
       simp only [feed,e,show (advanceSeed (buf++[a]) seed).any (probe (buf++[a]))=true from hit,ite_true]
       rw [hoff,uj]
     rw [eff]
     refine ⟨?_,?_,⟨used++[a],by simp,rfl,rfl⟩⟩
     · rw [head];unfold CoreWalk;rw [walkCons yes];simp [marksOf,List.append_assoc]
     · intro b hb;apply Bool.eq_false_iff.mpr;intro hc
       have bd:=bounds hc;change j<b ∧ _ at bd;change b≤j at hb;omega
   · have miss:u.any (probe v)=false:=Bool.eq_false_iff.mpr hit
     have no':∀t≤j,rule.confirmed 0 all s.startsRev s.off t=false := by
       intro t ht;rcases lt_or_eq_of_le ht with hl|rfl
       · exact ltOld t hl
       · exact tested.trans miss
     have eff:=show feed K s a= (if K.any (fun k=>decide (k≤v.length)) then ⟨s.off,s.startsRev,none⟩
                           else ⟨s.off,s.startsRev,some (v,u)⟩) by
       simp only [feed,e,show (advanceSeed (buf++[a]) seed).any (probe (buf++[a]))=false from miss];rfl
     rw [eff];split
     · rename_i lim
       refine ⟨head,no',?_⟩
       intro t;apply Bool.eq_false_iff.mpr;intro hc
       cases ek:K with
       | none=>simp [ek] at lim
       | some L=>
         simp [ek] at lim
         have hb:t≤s.off+L:=lic L ek _ _ _ hc
         have tt:t≤j:=by rw [uj,←hoff];omega
         rw [no' t tt] at hc;contradiction
     · refine ⟨head,no',⟨pre,?_,hoff,us⟩⟩;simp [hpre,v]
theorem consume {K:Option Nat} {all used:List (Seg P)} {s:Cursor P} (rest:List (Seg P))
 (lic:Licensing K all) (hp:used++rest<+:all) (iv:Valid all used s):
 Valid all (used++rest) (rest.foldl (feed K) s) := by
 induction rest generalizing used s with
 | nil=>simpa using iv
 | cons a r ih=>
   have hp':(used++[a])++r<+:all:=by simpa using hp
   have hinit:used++[a]<+:all:=(List.prefix_append _ _).trans hp'
   simpa using ih (used:=used++[a]) hp' (progress a lic hinit iv)
theorem correct (K:Option Nat) (xs:List (Seg P)) (lic:Licensing K xs) :
 marksOf (scan K xs)=0::confirmedRow rule 0 xs := by
 have iv:=consume (used:=([]:List (Seg P))) xs lic (by simp) (beginOK xs)
 change Valid xs ([]++xs) (scan K xs) at iv
 obtain ⟨he,no,_⟩:=iv
 have noall:∀j,rule.confirmed 0 xs (scan K xs).startsRev (scan K xs).off j=false:=by
   intro j;apply Bool.eq_false_iff.mpr;intro h
   have bd:=bounds h;rw [no j (by simpa using bd.2)] at h;contradiction
 unfold CoreWalk at he;simpa [noWalk noall] using he.symm
#print axioms correct
end R2.RowZero
