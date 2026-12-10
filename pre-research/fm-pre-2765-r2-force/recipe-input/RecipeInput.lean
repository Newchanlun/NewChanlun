import Ledger
open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Dynamics
open Chan.Proofs.ForceSpecBasics Chan.Proofs.CanonicalTower
namespace Q1
/-- 对已选定分解，按来源结束下标，只保留最后一个在 t 已走完的段；无段时保留 none。 -/
def clockOf (d:Decomposition ℚ) (t:Nat) : Option (Nat×Nat) :=
 ((coarsened d).filter (fun s=>decide (s.source.last≤t))).getLast? |>.map (fun s=>(s.source.first,s.source.last))
def recipeOf (d:Decomposition ℚ) (kind:ReadingKind):ForceRecipe :=
 ⟨scheduledSpeedPotential (clockOf d),kind,.fromRest⟩
def w : ForceWindow := ⟨⟨8,9,by decide⟩,⟨22,23,by decide⟩,none,by decide⟩
def leg (a:Bool) (i:Fin 3) : ImpulseLeg :=
 let s:=(coarsened (view a))[i.val]'(by have e:(coarsened (view a)).length=3:=by cases a <;> decide +kernel
                                        rw [e];exact i.isLt)
 ⟨s,DirectedEndpoints.fromSeg s,by cases a <;> fin_cases i <;> decide +kernel⟩
def earlier (a:Bool):ImpulseWindow := ⟨leg a 0,[],by simp⟩
def later (a:Bool):ImpulseWindow := ⟨leg a 1,[leg a 2],by cases a <;> decide +kernel⟩
def values (q:ForceRecipe) : Option ℚ × Option ℚ :=
 (evalForce (q.atWindow w) p .down .earlier,evalForce (q.atWindow w) p .down .later)
def weak (q:ForceRecipe) (mode:ForceCompareMode) := forceWeaker mode (q.atWindow w) p .down
/-- 两个真正的 ForceWindow.ofDecomp? 相等。每个实测端点值均与原始行情中该时间的价格一致。 -/
theorem sameWindowAndClock (a:Bool) :
 ForceWindow.ofDecomp? (view a) 8 22 none=some w ∧ p.length=25 ∧
 ((view a).steps[8]?.map Seg.dir)=some .down ∧ ((view a).steps[22]?.map Seg.dir)=some .down ∧
 (∀ i : Fin 3, p[(leg a i).seg.source.first]?=some (leg a i).prices.entry ∧
                 p[(leg a i).seg.source.last]?=some (leg a i).prices.exit) ∧
 ((leg a 0).seg.source.first,(leg a 0).seg.source.last)=(0,9) ∧
 ((leg a 1).seg.source.first,(leg a 2).seg.source.last)=(9,23) ∧
 (leg a 1).seg.source.last=(leg a 2).seg.source.first ∧
 [8,9,22,23].map (clockOf (view a))=
  (if a then [none,some (0,9),some (9,14),some (14,23)]
   else [none,some (0,9),some (9,18),some (18,23)]) := by cases a <;> decide +kernel

/-- 直接从实际速度段构造的冲量，与实际带时刻表势的两种 evalForce 读数逐项相等。 -/
theorem matchImpulse (a:Bool) (kind:ReadingKind) :
 values (recipeOf (view a) kind)=
 (some (impulseZero kind .down 0 (earlier a)),some (impulseZero kind .down 0 (later a))) := by
 cases a <;> cases kind <;> decide +kernel

theorem answers :
 values (recipeOf (view true) .endpointDiff)=(some (1/3),some (2/9)) ∧
 values (recipeOf (view false) .endpointDiff)=(some (1/3),some (3/5)) ∧
 values (recipeOf (view true) .posVar)=(some (1/3),some (38/9)) ∧
 values (recipeOf (view false) .posVar)=(some (1/3),some (44/15)) := by decide +kernel

theorem weakChecks (mode:ForceCompareMode) :
 weak (recipeOf (view true) .endpointDiff) mode=true ∧
 weak (recipeOf (view false) .endpointDiff) mode=false ∧
 weak (recipeOf (view true) .posVar) mode=false ∧
 weak (recipeOf (view false) .posVar) mode=false := by cases mode <;> decide +kernel

/-- 单个配方只从同一价格史、同一窗口和方向取值，不能同时复现两份合法账本的冲量。 -/
theorem noConstant (kind:ReadingKind) :
 ¬ ∃ q:ForceRecipe, ∀ a:Bool, values q=
 (some (impulseZero kind .down 0 (earlier a)),some (impulseZero kind .down 0 (later a))) := by
 rintro ⟨q,h⟩
 have e:=(matchImpulse true kind).trans ((h true).symm.trans ((h false).trans (matchImpulse false kind).symm))
 cases kind with
 | endpointDiff=>rw [answers.1,answers.2.1] at e;norm_num at e
 | posVar=>rw [answers.2.2.1,answers.2.2.2] at e;norm_num at e

theorem noConstantWeak (mode:ForceCompareMode) :
 ¬∃ q:ForceRecipe,∀ a:Bool,weak q mode=weak (recipeOf (view a) .endpointDiff) mode := by
 rintro ⟨q,h⟩;have e:=(h true).symm.trans (h false)
 rw [(weakChecks mode).1,(weakChecks mode).2.1] at e;contradiction

/-- 以下才是本例的一个局部规范塔；合法二选一的定理并没有比较两个规范塔。 -/
def rowC:CutChain b.items.length:=⟨[0,9,17,23],by decide,by decide,by decide⟩
def twC:LevelTower r .firstSegment b:=⟨⟨[rowC],by decide⟩,by decide,by decide⟩
theorem canonicalContrast : ValidDecomp twC=true ∧ IsLocalCanonical twC=true ∧
 IsLocalCanonical (tw true)=false ∧ IsLocalCanonical (tw false)=false := by decide +kernel
#print axioms actual
#print axioms towerChecks
#print axioms sameWindowAndClock
#print axioms matchImpulse
#print axioms answers
#print axioms noConstant
#print axioms noConstantWeak
#print axioms canonicalContrast
end Q1
