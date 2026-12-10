import GreeksTower.Path
import GreeksTower.Transport
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Path
open ChanLab.Tower R2.Vertices R2.CanonDeep
namespace R2.SurfaceTowers
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
def original {P : Type} [LinearOrder P] (f:I→P) := ChanLab.Signal.segsOfPts (List.ofFn f)
def stockSmall : AltSeq ℚ := ⟨original stockQ,by decide +kernel⟩
def codeSmall : AltSeq ℚ := ⟨original codeQ,by decide +kernel⟩
theorem smallResults :
 (canonicalCuts rule .firstSegment stockSmall).take 2 = [0::Case.fineCuts,[0,72]] ∧
 (canonicalCuts rule .firstSegment codeSmall).take 2 = [0::Case.fineCuts,[0,81]] ∧
 (confirmedCuts rule .firstSegment stockSmall).take 2 = [0::Case.fineCuts,[0,72]] ∧
 (confirmedCuts rule .firstSegment codeSmall).take 2 = [0::Case.fineCuts,[0,81]] := by decide +kernel
theorem smallStrict :
 RawStrict stockQ ∧ RawStrict codeQ := by unfold RawStrict;decide +kernel
theorem fullSource (xs: List (Seg ℚ)) (h:xs=original codeQ) :
 original actual=xs.map (Seg.mapEmb qEmb) := by
 rw [h];change rowSegs actual= (rowSegs codeQ).map (Seg.mapEmb qEmb)
 rw [show actual=(fun t=>qEmb.apply (codeQ t)) from funext codeToPrice,segsMap]
theorem stockSource : original stockR= stockSmall.items.map (Seg.mapEmb castEmb) :=
 segsMap castEmb stockQ
noncomputable def stockBase : AltSeq ℝ :=
 ⟨original stockR,by rw [stockSource];exact (stockSmall.mapEmb castEmb).alternating⟩
noncomputable def optionBase : AltSeq ℝ :=
 ⟨original actual,by rw [fullSource codeSmall.items rfl];exact (codeSmall.mapEmb qEmb).alternating⟩
theorem sourceStrict : RawStrict stockR ∧ RawStrict actual := by
 constructor
 · intro t h;exact smallStrict.1 t (Rat.cast_inj.mp h)
 · intro t h;rw [codeToPrice,codeToPrice] at h
   have h1:= (qEmb.le_iff _ _).1 h.le;have h2:= (qEmb.le_iff _ _).1 h.ge
   exact smallStrict.2 t (le_antisymm h1 h2)
private theorem sameBase {A:Type} [LinearOrder A] {s t:AltSeq A} (h:s.items=t.items):s=t:=by
 cases s;cases t;congr
theorem realResults :
 (canonicalCuts rule .firstSegment stockBase).take 2 = [0::Case.fineCuts,[0,72]] ∧
 (canonicalCuts rule .firstSegment optionBase).take 2 = [0::Case.fineCuts,[0,81]] ∧
 (confirmedCuts rule .firstSegment stockBase).take 2 = [0::Case.fineCuts,[0,72]] ∧
 (confirmedCuts rule .firstSegment optionBase).take 2 = [0::Case.fineCuts,[0,81]] := by
 have es:stockBase=stockSmall.mapEmb castEmb:=sameBase stockSource
 have eo:optionBase=codeSmall.mapEmb qEmb:=sameBase (fullSource _ rfl)
 rw [es,eo,canonicalCuts_carry_default_mapEmb,canonicalCuts_carry_default_mapEmb,confMap,confMap]
 exact smallResults
/-- 不是全序嵌入：底层第 1 和 40 顶点已严格翻序。 -/
theorem remoteFlip : stockR 1<stockR 40 ∧ actual 40<actual 1 := by
 constructor
 · exact Rat.cast_lt.mpr (by decide +kernel : stockQ 1<stockQ 40)
 · rw [codeToPrice,codeToPrice];apply liftStrict;exact Rat.cast_lt.mpr (by decide +kernel : codeQ 40 < codeQ 1)
def upperEdges {P:Type} [LinearOrder P] (base:AltSeq P) := do
 let (_,up) ← (Stage.bottom base).ascend .firstSegment (0::Case.fineCuts)
 let a ← up.items[0]?
 let b ← up.items[6]?
 pure (a.range.hi,b.range.lo)
theorem upperEdgeValues :
 upperEdges stockSmall=some (1274,1324) ∧ upperEdges codeSmall=some (734,559) := by decide +kernel
/-- 同一实体现有曲面、同一组到期时钟、同一个默认读数器。 -/
theorem marginDoesNotFixNext :
 Finance.Margin surface state stockR 20 ∧ Finance.Tie surface state stockR 20 ∧
 VAgree 20 stockR actual ∧
 canonicalCuts rule .firstSegment stockBase ≠ canonicalCuts rule .firstSegment optionBase ∧
 confirmedCuts rule .firstSegment stockBase ≠ confirmedCuts rule .firstSegment optionBase := by
 refine ⟨margin,ties,band20,?_,?_⟩
 · intro h;have e:=realResults.1;rw [h,realResults.2.1] at e;contradiction
 · intro h;have e:=realResults.2.2.1;rw [h,realResults.2.2.2] at e;contradiction
#print axioms marginDoesNotFixNext
#print axioms realResults
#print axioms remoteFlip
end R2.SurfaceTowers
