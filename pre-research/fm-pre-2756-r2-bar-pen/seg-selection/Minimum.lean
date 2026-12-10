import Tables
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt Chan.Exec
namespace R2.Binary.Minimal
abbrev Q:=Fin 37
def bar (x:Fin 3):B:=if x=0 then point 0 else if x=1 then point 1 else full
def symbol (b:B):Fin 3:=if b.lo=1 then 1 else if b.hi=0 then 0 else 2
theorem allBars (b:B):bar (symbol b)=b:=by
 rcases b with ⟨l,r,ord⟩;fin_cases l <;> fin_cases r <;> decide +revert
def rep (q:Q):List B:=match q.val with
 | 0=>[] | 1=>[point 0] | 2=>[point 1] | 3=>[full]
 | j=>zig (j%2) (j/2)
abbrev small:Machine B Bool:=⟨Q,0,fun q b=>δ q (symbol b),fun q=>decide (q≠36)⟩
def closed (s:Counter):Prop:=s.sealed.val=17 ∧ s.current.isSome=true
def proto (q:Q):Counter:=(ctr p).run (rep q)
def Rel (s:Counter) (q:Q):Prop:=if q=36 then closed s else s=proto q
deriving instance DecidableEq for Counter
instance (s:Counter) (q:Q):Decidable (Rel s q):=by unfold Rel closed;split <;> infer_instance
theorem keepClosed (s:Counter) (b:B) (g:closed s):closed (tick s b):=by
 rcases s with ⟨n,a,d⟩;cases a with
 | none=>simp [closed] at g
 | some a=>obtain ⟨e,_⟩:=g;change n.val=17 at e;by_cases i:hasInclusion a b <;> simp [closed,tick,i,cap,e]
theorem stepRows:∀q:Q,∀x:Fin 3, Rel (tick ((ctr p).run (rep q)) (bar x)) (δ q x):=by decide +kernel
theorem baseRows:∀q:Q,out ((ctr p).run (rep q))=decide (q≠36):=by decide +kernel
theorem relStep (s:Counter) (q:Q) (r:Rel s q) (b:B):Rel (tick s b) (δ q (symbol b)):=by
 by_cases e:q=36
 · subst q;change closed (tick s b);exact keepClosed _ _ (by simpa [Rel] using r)
 · have z:s=(ctr p).run (rep q):=by simpa [Rel,proto,e] using r
   rw [z];simpa only [allBars] using stepRows q (symbol b)
theorem relRun (h:List B):Rel ((ctr p).run h) (small.run h):=by
 induction h using List.reverseRecOn with
 | nil=>rfl
 | append_singleton h b ih=>
   simp only [Machine.run,List.foldl_append,List.foldl_cons,List.foldl_nil];exact relStep _ _ ih b
theorem eqr (h:List B):small.eval h=(ctr p).eval h:=by
 have u:=relRun h
 change decide (small.run h≠36)=out ((ctr p).run h)
 by_cases e:small.run h=36
 · rw [e] at u ⊢
   change closed _ at u
   obtain ⟨v,b⟩:=u;simp only [ne_eq,not_true_eq_false,decide_false,out,v,lt_self_iff_false,Bool.or_false]
   cases val:((ctr p).run h : Counter).current <;> simp_all
 · have z:@Eq Counter ((ctr p).run h) (proto (small.run h)):=by simpa [Rel,proto,e] using u
   exact (baseRows (small.run h)).symm.trans (congrArg out z.symm)
theorem refined (tie:PenTiePolicy):Refines small (fun (h:List B)=>(segView 2 p ⟨oldPenRule,tie⟩ .main h).isEmpty):=fun h=>(eqr h).trans (raw p tie h)
theorem readEq (tie:PenTiePolicy) (h:List B):small.eval h=(segView 2 p ⟨oldPenRule,tie⟩ .main h).isEmpty:=refined tie h
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
theorem reached :∀ q:Q,small.run (rep q)=q:=by decide +kernel
/-- 零长、两种首向的长 1..17 交错字，及从 0 起长 18 的字，共 36 个测试后缀。 -/
def trial (j:Fin 36):List B:=if j=0 then [] else if j=35 then zig 0 18 else zig ((j.val-1)%2) ((j.val+1)/2)
def key (q:Q):Nat:=(List.finRange 36).foldl (fun val j=>
 let stop:Q:=(trial j).foldl (fun a b=>δ a (symbol b)) q
 2*val+(if stop=36 then 0 else 1)) 0
theorem keyRows:∀q:Q,key q=code q:=by decide +kernel
theorem codeInj:∀i j:Q,code i=code j→i=j:=by decide +kernel
theorem rightEq (tie:PenTiePolicy) (h k:List B):
 (∀t,(segView 2 p ⟨oldPenRule,tie⟩ .main (h++t)).isEmpty=(segView 2 p ⟨oldPenRule,tie⟩ .main (k++t)).isEmpty) ↔ small.run h=small.run k:=by
 constructor
 · intro a
   apply codeInj;rw [←keyRows,←keyRows]
   have each (v:Nat) (j:Fin 36):
     2*v+(if (trial j).foldl (fun a b=>δ a (symbol b)) (small.run h)=36 then 0 else 1)=
     2*v+(if (trial j).foldl (fun a b=>δ a (symbol b)) (small.run k)=36 then 0 else 1):=by
     have eq:=((readEq tie _).trans (a (trial j))).trans (readEq tie _).symm
     simp only [Machine.eval,Machine.run,List.foldl_append] at eq
     change decide ((trial j).foldl (fun a b=>δ a (symbol b)) (small.run h)≠36)=decide ((trial j).foldl (fun a b=>δ a (symbol b)) (small.run k)≠36) at eq
     split <;> split <;> simp_all
   exact congrArg (fun op : Nat→Fin 36→Nat=>(List.finRange 36).foldl op 0) (funext (fun v=>funext (each v)))
 · intro eq t;rw [←readEq tie _,←readEq tie _];unfold Machine.run at eq;simp only [Machine.eval,Machine.run,List.foldl_append,eq]
theorem minimal (tie:PenTiePolicy) (m:Machine.{0,0,0} B Bool) [Finite m.State]
 (v:Refines m (fun (h:List B)=>(segView 2 p ⟨oldPenRule,tie⟩ .main h).isEmpty)):
 37≤Nat.card m.State:=by
 have inj:Function.Injective (fun q:Q=>m.run (rep q)):=by
   intro i j eq
   rw [←reached i,←reached j]
   apply (rightEq tie _ _).mp
   intro t;apply (v _).symm.trans;apply Eq.trans _ (v _);unfold Machine.run at eq;simp only [Machine.eval,Machine.run,List.foldl_append,eq]
 simpa using Nat.card_le_card_of_injective _ inj
#print axioms refined
#print axioms rightEq
#print axioms reached
#print axioms minimal
end R2.Binary.Minimal
