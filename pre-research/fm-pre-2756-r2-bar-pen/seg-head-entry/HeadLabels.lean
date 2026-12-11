import HeadRun
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs
namespace R2.Head
universe u v
variable {P:Type u} [LinearOrder P] {S:Type v}
structure Tag (P:Type u) (S:Type v) where
 own:Option S
 byMark:L P→Option S
 named:L P
abbrev Node (P:Type u) [LinearOrder P] (S:Type v):=Fr P×Tag P S
def resolve (m:Reader P S) (k:L P) (own:Option S) (backup:L P→Option S):S:=
 (own.or (backup k)).getD (m.add m.init k)
def eligible (k:L P) (f:Fr P→Bool) (z:Node P S):Bool:=mark z.1=k && f z.1 && z.2.own.isSome
def backup (rs:List (Node P S)) (f:Fr P→Bool) (k:L P):Option S:=(rs.find? (eligible k f)).bind (fun z=>z.2.own)
def build (m:Reader P S) (rs:List (Node P S)) (f:Fr P→Bool) (k:L P):Tag P S:=
 let g:=backup rs f
 ⟨(rs.find? (fun z=>f z.1)).map (fun y=>m.add (resolve m (mark y.1) y.2.own g) k),g,k⟩
def Cert (m:Reader P S) (e:Fr P→Fr P→Bool) (pool:List (Fr P)) (b:Fr P) (t:Tag P S):Prop:=
 Own m e pool b t.own ∧ (∀k,Rep m e pool (pool.findSome? (cand e pool k b)) (t.byMark k)) ∧ t.named=mark b
theorem orRep {m:Reader P S} {e:Fr P→Fr P→Bool} {pool:List (Fr P)} {p p':Option (Fr P×Fr P)} {q q':Option S}
 (a:Rep m e pool p q) (b:Rep m e pool p' q'):Rep m e pool (p.or p') (q.or q'):=by
 cases p <;> cases q <;> simp_all [Rep]
theorem queryCert (m:Reader P S) (e:Fr P→Fr P→Bool) (pool:List (Fr P)) (a b:Fr P) (o:Option S) (g:L P→Option S)
 (valid:e a b=true) (pa:Own m e pool a o) (pb:∀k,Rep m e pool (pool.findSome? (cand e pool k b)) (g k)):
 ∃w,Run e pool a b w ∧ val m w=resolve m (mark a) o g:=by
 apply represented
 rw [before,List.findSome?_cons,cand];simp only [valid,decide_true,Bool.and_self,ite_true]
 have z:=orRep pa (pb (mark a));cases eq:(pred e pool a).map (·,a) <;> simpa only [eq,Option.some_or,Option.none_or] using z
theorem backupLocal (m:Reader P S) (e:Fr P→Fr P→Bool) (pool:List (Fr P)) (rs:List (Node P S)) (b:Fr P)
 (h:∀z∈rs,Own m e pool z.1 z.2.own) (k:L P):
 Rep m e pool ((rs.map Prod.fst).findSome? (cand e pool k b)) (backup rs (e · b) k):=by
 induction rs with
 | nil=>trivial
 | cons z t ih=>
   have hz:=h z (by simp);have prior:=ih (fun v hv=>h _ (by simp [hv]))
   rw [List.map_cons,List.findSome?_cons,cand]
   unfold backup;rw [List.find?_cons];unfold eligible
   by_cases ok: (decide (mark z.1=k) && e z.1 b)=true
   · rw [ok];simp only [Bool.true_and,ite_true]
     cases op:z.2.own with
     | none=>
       have eq:((pred e pool z.1).map (·,z.1))=none:=by
         unfold Own at hz;rw [op] at hz;cases ee:(pred e pool z.1).map (·,z.1) <;> simp_all [Rep]
       simp only [eq,Option.isSome_none,Bool.false_eq_true,ite_false];exact prior
     | some v=>
       unfold Own at hz;rw [op] at hz
       cases eq:((pred e pool z.1).map (·,z.1)) with
       | none=>rw [eq] at hz;contradiction
       | some pp=>rw [eq] at hz;simpa [op,eq] using hz
   · have no:(decide (mark z.1=k) && e z.1 b)=false:=Bool.eq_false_iff.mpr ok
     simp only [no,Bool.false_and];exact prior
theorem novel (m:Reader P S) (e:Fr P→Fr P→Bool) (pool:List (Fr P)) (rs:List (Node P S)) (b:Fr P) (rest:List (Fr P))
 (partition:pool=rs.map Prod.fst++rest) (late:∀x∈rest,e x b=false)
 (goods:∀z∈rs,Own m e pool z.1 z.2.own):
 Cert m e pool b (build m rs (e · b) (mark b)):=by
 have pb (k:L P):Rep m e pool (pool.findSome? (cand e pool k b)) (backup rs (e · b) k):=by
   have extra:rest.findSome? (cand e pool k b)=none:=List.findSome?_eq_none_iff.mpr (fun x hx=>by simp [cand,late x hx])
   have trunc:=congrArg (fun xs=>xs.findSome? (cand e pool k b)) partition
   simp only [List.findSome?_append,extra,Option.or_none] at trunc
   rw [trunc];exact backupLocal m e pool rs b goods k
 refine ⟨?_,pb,rfl⟩
 unfold Own pred;have none':rest.find? (e · b)=none:=List.find?_eq_none.mpr (by intro x hx;simp [late x hx])
 have first:=congrArg (fun xs=>xs.find? (e · b)) partition
 simp only [List.find?_append,none',Option.or_none,List.find?_map,Function.comp_def] at first
 rw [first];unfold build
 cases eq:rs.find? (fun z=>e z.1 b) with
 | none=>trivial
 | some y=>
   have member:=List.mem_of_find?_eq_some eq
   have ed:=List.find?_some eq
   obtain ⟨w,done,read⟩:=queryCert m e pool y.1 b y.2.own (backup rs (e · b)) ed (goods _ member) pb
   exact ⟨w,done,by rw [snoc,read]⟩
theorem consume (m:Reader P S) (e:Fr P→Fr P→Bool) (pool:List (Fr P)) (x y:Node P S) (a:Cert m e pool x.1 x.2) (b:Cert m e pool y.1 y.2)
 (ed:e x.1 y.1=true):
 ∃w,Run e pool x.1 y.1 w ∧ val m w=resolve m (mark x.1) x.2.own y.2.byMark:=
 queryCert _ _ _ _ _ _ _ ed a.1 b.2.1
#print axioms novel
#print axioms consume
end R2.Head
