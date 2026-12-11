import HeadNormalized
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.SegEmpty
namespace R2.Head.Checked
abbrev Z:=Raw.G F
local instance rowEq : DecidableEq (Row F Z) := inferInstanceAs (DecidableEq (Key F × Option Z))
def pol:InitIncludePolicy:=⟨.up⟩
def getNode (u:List B) (i:Nat):= (nodes gate pol u).find? (fun z=>z.1.center=i)
def pairView (u:List B) (i j:Nat):Option (Bool×Bool×Bool):=do
 let a←getNode u i;let b←getNode u j
 let w:=resolve gate a.2.named a.2.own b.2.byMark
 return (a.2.own.isSome,(b.2.byMark a.2.named).isSome,accepts (((anc u).drop 1|>.map mark).foldl Raw.add w).2)
def oneView (u:List B) (i:Nat):Option (Bool×Bool×Bool):=do
 let a←getNode u i
 let g:=viewMemo gate (play (estep gate) (estart pol) u).1
 return (a.2.own.isSome,(g a.2.named).isSome,accepts (resolve gate a.2.named a.2.own g).2)
def codeBuf:Buf F→Option (B⊕B×B)
 | .none=>none|.one a=>some (.inl a)|.two a b=>some (.inr (a,b))
def codeMemo (g:Memo F Z):=([(.top,0),(.top,1),(.top,2),(.bottom,0),(.bottom,1),(.bottom,2)]:List (L F)).map g
def checkpoint (u:List B):Enriched F Z:=(play (estep gate) (estart pol) u).1
def pulseBlock:List B:=[A,C1]
def loc(n:Nat):=checkpoint (repeatWord pulseBlock n)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
#eval (oneView h 6,oneView h' 4,pairView (h++t) 6 11,pairView (h'++t) 4 9)
def cmpState (s t:Enriched F Z):Bool:=
 decide (codeBuf s.1.site.1=codeBuf t.1.site.1) && decide (s.1.site.2.1=t.1.site.2.1) && decide (s.1.pending=t.1.pending) && decide (s.1.dir=t.1.dir) && decide (codeMemo s.2=codeMemo t.2)
#eval (List.range 17).filter (fun i=>cmpState (loc i) (loc (i+1)))
#eval (List.range 14).map (fun i=>(i,(oldSuffix pol (repeatWord pulseBlock i)).length))
def pts (n:Nat) (a b:B):List B:=(List.range n).map (fun i=>if i%2=0 then a else b)
def wide:B:=⟨0,2,by decide⟩
def beltEx:=pts 10 E C1++pts 3 A C1++[wide]++pts 6 C1 A
#eval ((oldSuffix pol beltEx).map stamp,(nodes gate pol beltEx).map (fun z=>(z.1.center,z.2.named.2.val,z.2.own.isSome)))
theorem cmpInj (s t:Enriched F Z) (eq:cmpState s t=true):s=t:=by
 simp only [cmpState,Bool.and_eq_true,decide_eq_true_eq] at eq
 obtain ⟨⟨⟨⟨hb,ht⟩,hp⟩,hd⟩,hm⟩:=eq
 have buf:Function.Injective codeBuf:=by intro a b;cases a <;> cases b <;> simp [codeBuf]
 have b:=buf hb
 have tab:=Subtype.ext ht
 have mem:s.2=t.2:=by
   simp only [codeMemo,List.map_cons,List.map_nil,List.cons.injEq,and_true] at hm
   obtain ⟨h0,h1,h2,h3,h4,h5⟩:=hm
   funext k
   rcases k with ⟨v,n⟩
   have finite3:∀i:F,i=0 ∨ i=1 ∨ i=2:=by decide
   rcases finite3 n with rfl|rfl|rfl <;> cases v <;> assumption
 rcases s with ⟨⟨⟨bs,ts⟩,ps,ds⟩,ms⟩;rcases t with ⟨⟨⟨bt,tt⟩,pt,dt⟩,mt⟩
 dsimp only at b tab hp hd mem
 subst bt;subst tt;subst pt;subst dt;subst mt;rfl
theorem steadyStep:loc 9=loc 10:=cmpInj _ _ (by decide +kernel)
theorem steady (n:Nat):loc (9+n)=loc 9:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
   have step (i:Nat):loc (i+1)=(play (estep gate) (loc i) pulseBlock).1:=by simp only [loc,checkpoint,repeatWord,joinPlay]
   change loc ((9+n)+1)=loc 9
   rw [step,ih,←step];exact steadyStep.symm
theorem suffixStable (n k:Nat) (u:List B):
 play (estep gate) (loc (9+n)) u=play (estep gate) (loc (9+k)) u:=by rw [steady,steady]
theorem shortEvidence:
 (oldSuffix pol h).length=0 ∧ (oldSuffix pol h').length=0 ∧
 (oldSuffix pol (h++t)).length=0 ∧ (oldSuffix pol (h'++t)).length=0 ∧
 oneView h 6=some (true,true,false) ∧ oneView h' 4=some (false,true,false) ∧
 pairView (h++t) 6 11=some (true,true,true) ∧ pairView (h'++t) 4 9=some (false,false,false) :=by
 repeat' apply And.intro
 all_goals rfl
theorem bandEvidence:
 (oldSuffix pol beltEx).map stamp=[(10,0),(15,1)] ∧ beltEx[13]?=some wide ∧
 (getNode beltEx 10).map (fun z=>z.2.own.isSome)=some true ∧
 (getNode beltEx 15).map (fun z=> (z.2.byMark (.bottom,0)).isSome)=some true ∧
 (oldSuffix pol (repeatWord pulseBlock 10)).length=2 ∧ (oldSuffix pol (repeatWord pulseBlock 12)).length=3 :=by
 repeat' apply And.intro
 all_goals rfl
#print axioms shortEvidence
#print axioms bandEvidence
#print axioms suffixStable
def sparseBelt:=pts 10 E C1++pts 3 A C1++pts 6 C1 A
theorem wideControl:
 sealedValues (stream pol beltEx)=sealedValues (stream pol sparseBelt) ∧
 (stream pol beltEx).pending.map MergedBar.range=(stream pol sparseBelt).pending.map MergedBar.range ∧
 (stream pol beltEx).dir=(stream pol sparseBelt).dir ∧
 (oldSuffix pol sparseBelt).map stamp=[(10,0),(15,1)] ∧ beltEx.length=sparseBelt.length+1:=by
 repeat' apply And.intro
 all_goals rfl
theorem wideFuture (v:List B):play (estep gate) (checkpoint beltEx) v=play (estep gate) (checkpoint sparseBelt) v:=by
 simp only [checkpoint,projected,wideControl.1,wideControl.2.1,wideControl.2.2.1]
def pure:=repeatWord pulseBlock 10
def pool:=scanLocalFractals (bs pure)
def edge:=rawEdge oldPenRule (bs pure)
/-- 在该行情的真实相邻锚 11、16 上单独查询；不把其误称为整份行情的最初二锚。 -/
def pk (i:Fin 18):Fr F:=pool[i.val]'(by
 have len:pool.length=18:=by decide +kernel
 rw [len];exact i.isLt)
theorem twoSteps:
 let a:=pk 10;let b:=pk 15;let z:=pk 1;let r:=pk 5;let q:=pk 0
 edge a b=true ∧ beforeChoice edge pool none a b=some (z,a) ∧
 beforeChoice edge pool none z a=some (q,r) ∧ beforeChoice edge pool none q r=none ∧
 Run edge pool a b [q,r,a]:=by
 dsimp only
 refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
 exact .more (by decide +kernel : beforeChoice edge pool none (pk 10) (pk 15)=some (pk 1,pk 10))
   (.more (by decide +kernel : beforeChoice edge pool none (pk 1) (pk 10)=some (pk 0,pk 5)) (.stop (by decide +kernel)))
#print axioms wideFuture
#print axioms twoSteps
end R2.Head.Checked
