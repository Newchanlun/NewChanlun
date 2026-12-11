import WholeDepth
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Proofs.CanonicalTower
open R2.CanonDeep R2.StreamDepth R2.UniversalStream R2.Whole
namespace R2.WholeDeep.Refit
set_option maxRecDepth 45000
set_option maxHeartbeats 5000000
def s:=st (edge 0) 72 1
def ms:=R2.Whole.marks rule 0 s.items
def E (a b:Nat):=(bookOracle s.items ms none a b).isSome
def actualBook : Option (Finished s.items) := do
  let z←Center.window? s.items 55 59
  let w←Center.window? s.items 60 70
  prescribed s.items 54 72 [z,w]
structure Print where
  a : Nat
  b : Nat
  k : Option TrendKind
  windows : List (Nat×Nat×ℚ×ℚ)
  deriving DecidableEq
def observe (f:Finished s.items) : Print := ⟨f.first,f.stop,classifyTrend f,f.centers.map fun (z:Center ℚ)=>
  (z.start,z.stop,z.zZone.hull.lo,z.zZone.hull.hi)⟩
theorem bookStamp :
    actualBook.map observe=some ⟨54,72,some .uptrend,[(55,59,63/16,75/16),(60,70,39/8,45/8)]⟩ := by
  decide +kernel
theorem milestone : Stage.bottom (base (clock 0 8))=s ∧ ms=marks 8 9 ∧ clock 0 8=74 := by
  refine ⟨bottomAt _ _,?_,rfl⟩
  unfold ms s R2.Whole.marks;rw [self 0];exact emittedRow (edge 1) (n:=8) (by decide : 0<1) (strict 1 8) 0
theorem trueEdge : E 6 8=true := by
  obtain ⟨f,_,stamp⟩:=Option.map_eq_some_iff.mp bookStamp
  simp only [observe,Print.mk.injEq] at stamp
  have a:ms[6]?=some 54 :=by rw [milestone.2.1];decide +kernel
  have b:ms[8]?=some 72 :=by rw [milestone.2.1];decide +kernel
  unfold E bookOracle oracle;rw [a,b]
  exact (free_iff s.items 54 72).2 ⟨f,.uptrend,stamp.1,stamp.2.1,stamp.2.2.1⟩
private theorem tail {E n i j rs} (h:Best E n i (j::rs)) : Best E n j rs := by cases h;assumption
theorem differs : ∃ ps,solve E 8=some ps ∧ ps≠allEnd 0 8 := by
  obtain ⟨fs,_,_,len,cfg,_⟩:=readCells 0 8 1 0 (by decide) (by decide)
  have unit (i) (hi:i<8) : E i (i+1)=true := by
    have hb:i<fs.length:=by omega
    have a:ms[i]?=some fs[i].first:=cfg.start i hb
    have b:ms[i+1]?=some fs[i].stop:=cfg.stop i hb
    unfold E bookOracle oracle;rw [a,b]
    exact (free_iff _ _ _).2 ⟨fs[i],_,rfl,rfl,cfg.kind i hb⟩
  obtain ⟨ps,h⟩:=Option.isSome_iff_exists.mp ((solve_iff E 8).2 ⟨_,routeEnd unit 0 8 rfl⟩)
  refine ⟨ps,h,?_⟩; rintro rfl
  have best : Best E 8 0 [1,2,3,4,5,6,7,8] := solve_best h
  have no: E 6 8=false := (tail (tail (tail (tail (tail (tail best)))))).noJoin
  rw [trueEdge] at no;contradiction
#print axioms bookStamp
#print axioms trueEdge
#print axioms differs
end R2.WholeDeep.Refit
