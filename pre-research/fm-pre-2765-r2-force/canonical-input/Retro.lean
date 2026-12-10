import Canon
import Chan.Proofs.DivergenceBasics
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Order
open Chan.Proofs.ForceSpecBasics Chan.Proofs.DivergenceBasics
namespace Q1Canonical
def lastAt (ss:List (Seg ℚ)) (t:Nat) := (ss.filter fun s=>decide (s.source.last ≤ t)).getLast?
def clock (ss:List (Seg ℚ)) (t:Nat) := (lastAt ss t).map (fun s=>(s.source.first,s.source.last))
/-- 在最终规范塔内，按来源结束时间回填各历史时刻最近走完的粗段。 -/
def retro (a:Bool)(k:ReadingKind) : ForceRecipe :=
 ⟨scheduledSpeedPotential (clock (segs a)),k,.fromRest⟩
def values (q:ForceRecipe)(h:List ℚ) : Option ℚ × Option ℚ :=
 (evalForce (q.atWindow w) h .up .earlier, evalForce (q.atWindow w) h .up .later)
def weak (q:ForceRecipe)(h:List ℚ)(m:ForceCompareMode):= forceWeaker m (q.atWindow w) h .up
def sel (a late:Bool) : Seg ℚ := (lastAt (segs a) (if late then 23 else 9)).get
 (by cases a <;> cases late <;> decide +kernel)
def leg (a late:Bool) : ImpulseLeg :=
 ⟨sel a late,DirectedEndpoints.fromSeg _,by cases a <;> cases late <;> decide +kernel⟩
def one (a late:Bool):ImpulseWindow:=⟨leg a late,[],by simp⟩
theorem endpoints (a late:Bool) : (family a)[(leg a late).seg.source.first]?=some (leg a late).prices.entry ∧
 (family a)[(leg a late).seg.source.last]?=some (leg a late).prices.exit := by
 cases a <;> cases late <;> decide +kernel
theorem timing (a:Bool):[8,9,22,23].map (clock (segs a)) =
 (if a then [some (0,8),some (0,8),some (17,21),some (17,21)] else
 [some (0,8),some (0,8),some (8,17),some (8,17)]) := by cases a <;> decide +kernel
theorem matchReal (a:Bool)(k:ReadingKind): values (retro a k) (family a)=
 (some (impulseZero k .up 0 (one a false)),some (impulseZero k .up 0 (one a true))) := by
 cases a <;> cases k <;> decide +kernel
theorem answers (k:ReadingKind) : values (retro true k) (family true)=(some (2/5),some (1/2)) ∧
 values (retro false k) (family false)=(some (2/5),some (1/3)) := by cases k <;> decide +kernel
theorem weakAnswers (k:ReadingKind)(m:ForceCompareMode):
 weak (retro true k) (family true) m=false ∧ weak (retro false k) (family false) m=true := by
 cases k <;> cases m <;> decide +kernel
theorem noSingleRecipe (k:ReadingKind): ¬∃q:ForceRecipe, ∀a:Bool, values q (family a)=
 (some (impulseZero k .up 0 (one a false)),some (impulseZero k .up 0 (one a true))) := by
 rintro ⟨q,h⟩
 have e:=evalForce_causal (q.atWindow w) (family true) (family false) .up .later
   (by change (family true).take 24=(family false).take 24;decide +kernel)
 change (values q (family true)).2=(values q (family false)).2 at e
 rw [(h true).trans (matchReal true k).symm,(h false).trans (matchReal false k).symm,
     (answers k).1,(answers k).2] at e
 norm_num at e
theorem noSingleWeak (k:ReadingKind)(m:ForceCompareMode): ¬∃q:ForceRecipe,
 ∀a:Bool, weak q (family a) m=weak (retro a k) (family a) m := by
 rintro ⟨q,h⟩
 have e:= forceWeaker_causal m (q.atWindow w) (family true) (family false) .up
   (by change (family true).take 24=(family false).take 24;decide +kernel)
 change weak q (family true) m = weak q (family false) m at e
 rw [h true,h false,(weakAnswers k m).1,(weakAnswers k m).2] at e
 contradiction
end Q1Canonical
