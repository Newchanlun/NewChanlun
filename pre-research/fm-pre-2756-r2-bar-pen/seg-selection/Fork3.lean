import Machine
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec
namespace R2.Ternary
abbrev F:=Fin 3
abbrev B:=Bar F
def pt (x:F):B:=⟨x,x,le_rfl⟩
def wig (a b:F) (n:Nat):List B:=(List.range n).map fun i=>pt (if i%2=0 then a else b)
def h (n:Nat):=wig 2 1 n++[pt 0]
def snap (raw:List B):Nat×List Nat×Bool:=
 let bs:=klineNormalize ⟨.up⟩ raw
 let pv:=penPivots oldPenRule bs .preferEarlier
 (bs.length,pv.map (fun p=>p.extreme.val),(segView 3 ⟨.up⟩ ⟨oldPenRule,.preferEarlier⟩ .main raw).isEmpty)
def a:List B:=(h 20).set 2 (pt 0)
def b:List B:=(h 20).set 3 (pt 0)
def indices (raw:List B):List (Nat×Nat):=
 (penPivots oldPenRule (klineNormalize ⟨.up⟩ raw) .preferEarlier).map fun f=>(f.center,f.extreme.val)
def anchor (raw:List B):List (Nat×Nat):=
 let bs:=klineNormalize ⟨.up⟩ raw
 let data:=scanLocalFractals bs
 (R2.Wipe.anchor (data.foldl (penPivots.stepPivots (fun a b=>decide (ValidPenPair oldPenRule bs a b))) [])).map fun f=>(f.center,f.extreme.val)
set_option maxRecDepth 5000
/-- 跨度恰为四根时可接；只有两根时，实际折栈撤回到早前的极顶。 -/
theorem fork:
 a.drop 4=b.drop 4 ∧ (a.drop 4).length=17 ∧
 snap a=(21,[0,2,1,2],false) ∧ snap b=(21,[0,2,1,2],false) ∧
 indices a=[(2,0),(6,2),(11,1),(16,2)] ∧ indices b=[(3,0),(8,2),(13,1),(18,2)] ∧
 indices (a++[pt 1])=[(2,0),(6,2),(11,1),(16,2),(20,0)] ∧
 indices (b++[pt 1])=[(3,0),(8,2),(20,0)] ∧
 snap (a++[pt 1])=(22,[0,2,1,2,0],false) ∧ snap (b++[pt 1])=(22,[0,2,0],true) ∧
 [a,b,a++[pt 1],b++[pt 1]].all (fun w=>decide (anchor w=indices w))=true:=by decide +kernel
#print axioms fork
end R2.Ternary
