import HeadSolo
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs
namespace R2.Head
universe u v w
def repeatWord {A:Type u} (block:List A):Nat→List A
 | 0=>[]
 | n+1=> repeatWord block n++block
theorem repAdd {A:Type u} (block:List A) (i n:Nat):repeatWord block (i+n)=repeatWord block i++repeatWord block n:=by
 induction n with
 | zero=>simp [repeatWord]
 | succ n ih=>change repeatWord block (i+n)++block=repeatWord block i++(repeatWord block n++block);rw [ih,List.append_assoc]
/-- 全部入口共享一对指数。比较的输出是泵段之后新产生的标签，非泵段内部的历史标签。 -/
theorem uniformPump {X:Type u} {I:Type v} {O:Type w} [Finite X] (f:X→I→X×List O) (b:List I):
 ∃i j:Nat,i<j ∧ ∀(s:X) (n:Nat) (u:List I),
 play f (play f s (repeatWord b (i+n))).1 u=play f (play f s (repeatWord b (j+n))).1 u:=by
 let tr:=fun (n:Nat) (s:X)=>(play f s (repeatWord b n)).1
 obtain ⟨a,c,neq,eq⟩:=Finite.exists_ne_map_eq_of_infinite tr
 have aux (i j:Nat) (e:tr i=tr j) (s:X) (n:Nat) (u:List I):
   play f (play f s (repeatWord b (i+n))).1 u=play f (play f s (repeatWord b (j+n))).1 u:=by
   have pt:=congrFun e s
   change (play f s (repeatWord b i)).1=(play f s (repeatWord b j)).1 at pt
   simp only [repAdd,joinPlay,pt]
 rcases lt_or_gt_of_ne neq with lt|gt
 · exact ⟨a,c,lt,aux _ _ eq⟩
 · exact ⟨c,a,gt,aux _ _ eq.symm⟩
variable {P:Type u} [LinearOrder P] [Finite P] {S:Type v} [DecidableEq S] [Finite S]
theorem entryPumps (m:Reader P S) (block:List (Bar P)):
 ∃i j:Nat,i<j ∧ ∀ (s:Enriched P S) (n:Nat) (u:List (Bar P)),
 play (estep m) (play (estep m) s (repeatWord block (i+n))).1 u=
 play (estep m) (play (estep m) s (repeatWord block (j+n))).1 u:=
 uniformPump (estep m) block
#print axioms entryPumps
end R2.Head
