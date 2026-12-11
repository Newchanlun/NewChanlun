import HeadMachine
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs
namespace R2.Head
universe u v
variable {P:Type u} [LinearOrder P] {S:Type v}
abbrev Memo (P:Type u) (S:Type v):=L P→Option S
def nilMemo:Memo P S:=fun _=>none
def ins (g:Memo P S) (t:Tag P S):Memo P S:=fun k=> (g k).or (if t.named=k then t.own else none)
def memo (ts:List (Tag P S)):Memo P S:=ts.foldl ins nilMemo
theorem appMemo (ts us:List (Tag P S)):memo (ts++us)=us.foldl ins (memo ts):=List.foldl_append
def oneCandidate (e:Fr P→Fr P→Bool) (p:List (Fr P)) (k:L P) (x:Fr P):Option (Fr P×Fr P):=
 if mark x=k then (pred e p x).map (·,x) else none
def oneBefore (e:Fr P→Fr P→Bool) (p:List (Fr P)) (a:Fr P):=(a::p).findSome? (oneCandidate e p (mark a))
theorem oneTrue (tie:PenTiePolicy) (e:Fr P→Fr P→Bool) (p:List (Fr P)) (a y x:Fr P)
 (has:oneBefore e p a=some (y,x)):penPivots.penRepair tie e p none [a]=some [y,x]:=by
 unfold penPivots.penRepair;dsimp only
 simp only [List.head?_nil,Option.isNone_none,ite_true,Option.all_none, Bool.and_true,ee]
 simp only [decide_eq_true_eq]
 unfold oneBefore oneCandidate pred at has
 rw [has]
theorem firstCons {A B:Type*} (f:A→Option B) (a:A) (ls:List A):(a::ls).findSome? f=(f a).or (ls.findSome? f):=by
 rw [List.findSome?_cons];cases f a <;> rfl
theorem seqMemo (g:Memo P S) (ts:List (Tag P S)) (k:L P):
 ts.foldl ins g k=(g k).or (ts.findSome? (fun t=>if t.named=k then t.own else none)):=by
 induction ts generalizing g with
 | nil=>simp
 | cons t l ih=>simp only [List.foldl_cons,ih,ins,firstCons,Option.or_assoc]
theorem memoCorrect (m:Reader P S) (e:Fr P→Fr P→Bool) (pool ls:List (Fr P)) (ts:List (Tag P S))
 (ok:List.Forall₂ (Cert m e pool) ls ts) (k:L P):
 Rep m e pool (ls.findSome? (oneCandidate e pool k)) (memo ts k):=by
 rw [memo,seqMemo];change Rep m e pool _ (none.or _);rw [Option.none_or]
 induction ok with
 | nil=>trivial
 | @cons a t l ys rel rec ih=>
   rw [firstCons,firstCons];apply orRep _ ih
   unfold oneCandidate;rw [rel.2.2];split
   · exact rel.1
   · trivial
inductive Solo (e:Fr P→Fr P→Bool) (p:List (Fr P)) (a:Fr P):List (Fr P)→Prop
 | stop:(oneBefore e p a=none)→Solo e p a [a]
 | more {y x w}:oneBefore e p a=some (y,x)→Run e p y x w→Solo e p a (w++[x])
theorem soloConsume (m:Reader P S) (e:Fr P→Fr P→Bool) (pool:List (Fr P)) (ts:List (Tag P S)) (a:Fr P) (t:Tag P S)
 (all:List.Forall₂ (Cert m e pool) pool ts) (self:Cert m e pool a t):
 ∃w,Solo e pool a w ∧ val m w=resolve m (mark a) t.own (memo ts):=by
 have rr:=orRep self.1 (memoCorrect _ _ _ _ _ all (mark a))
 have perm:oneBefore e pool a=((pred e pool a).map (·,a)).or (pool.findSome? (oneCandidate e pool (mark a))):=by rw [oneBefore,firstCons];simp [oneCandidate]
 rw [←perm] at rr
 unfold resolve
 cases b:oneBefore e pool a with
 | none=>rw [b] at rr;cases v:t.own.or (memo ts (mark a)) with
         | none=>exact ⟨_,.stop b,rfl⟩
         | some z=>rw [v] at rr;contradiction
 | some pair=>obtain ⟨y,x⟩:=pair;rw [b] at rr
              cases v:t.own.or (memo ts (mark a)) with
              | none=>rw [v] at rr;contradiction
              | some z=>rw [v] at rr; obtain ⟨w,u,c⟩:=rr;exact ⟨_,.more b u,c⟩
abbrev Enriched (P:Type u) [LinearOrder P] (S:Type v):=RawState P S × Memo P S
def estart (pol:InitIncludePolicy):Enriched P S:=(start pol,nilMemo)
def estep [DecidableEq S] (m:Reader P S) (s:Enriched P S) (b:Bar P):Enriched P S×List (Tag P S):=
 let q:=rawStep m s.1 b;((q.1,q.2.foldl ins s.2),q.2)
theorem sim [DecidableEq S] (m:Reader P S) (s:Enriched P S) (h:List (Bar P)):
 play (estep m) s h=let q:=play (rawStep m) s.1 h;((q.1,q.2.foldl ins s.2),q.2):=by
 induction h generalizing s with
 | nil=>cases s;rfl
 | cons b u ih=>simp only [play,estep,ih,List.foldl_append]
def viewMemo [DecidableEq S] (m:Reader P S) (s:Enriched P S):Memo P S:=(finalTag m s.1).foldl ins s.2
theorem memoOnline [DecidableEq S] (m:Reader P S) (pol:InitIncludePolicy) (h:List (Bar P)):
 viewMemo m (play (estep m) (estart pol) h).1=memo (rawTags m pol h):=by
 simp only [viewMemo,sim,estart,rawTags,memo,List.foldl_append]
#print axioms oneTrue
#print axioms soloConsume
#print axioms memoOnline
end R2.Head
