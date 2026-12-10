import Machine
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec
namespace R2.Binary
def point (v:F):B:=⟨v,v,le_rfl⟩
def zig (start len:Nat):List B:=(List.range len).map (fun i=>point ⟨(start+i)%2,by omega⟩)
abbrev p:InitIncludePolicy:=⟨.up⟩
theorem sepCounts:∀ i j:Fin 19,i<j→
 (ctr p).eval (zig 0 i.val++zig j.val (18-j.val))=true ∧
 (ctr p).eval (zig 0 j.val++zig j.val (18-j.val))=false:=by decide +kernel
theorem nineteen (tie:PenTiePolicy):
 Pairwise (fun (i j:Fin 19)=>Distinguishes (fun (h:List B)=>(segView 2 p ⟨oldPenRule,tie⟩ .main h).isEmpty) (zig 0 i) (zig 0 j)):=by
 intro i j ne
 rcases lt_or_gt_of_ne ne with lt|gt
 · refine ⟨zig j.val (18-j.val),?_⟩
   rw [←raw p tie _,←raw p tie _,(sepCounts i j lt).1,(sepCounts i j lt).2];decide
 · refine ⟨zig i.val (18-i.val),?_⟩
   rw [←raw p tie _,←raw p tie _,(sepCounts j i gt).2,(sepCounts j i gt).1];decide
def full:B:=⟨0,1,by decide⟩
/-- 加的是包含根 [0,1]，不能把“18 根原始报价”当作“18 根已规范 K 线”。 -/
theorem fullControl:
 ((Normal p (zig 0 17++[full])).length,(ctr p).eval (zig 0 17++[full]))=(17,true) ∧
 ((Normal p (zig 0 17++[point 1])).length,(ctr p).eval (zig 0 17++[point 1]))=(18,false):=by decide +kernel
#print axioms nineteen
#print axioms fullControl
end R2.Binary
