module

public import ChanLab.Proved.Fin.Pricing.GreeksTwoRows.Prices
public import ChanLab.Proved.Tower.Polyline
public import ChanLab.Proved.Tower.RowInvariance

/-! # TO1-F2：同一张曲面保住两塔首行，保不住第二行

`realResults` 在底层顶点坐标读取两座塔。正股与期权的首行都是
`[0,9,18,27,36,45,54,63,72,81]`，第二行分别是 `[0,72]` 与 `[0,81]`。
`marginDoesNotFixNext` 把两塔分歧与同一报价的带内 Greeks 裕量、并列条件和弱序放在一起。
有理表到实报价的保序换价是 `codeQ ↦ actual`，不是 `stockR ↦ actual`。

来源：#2761 的 GreeksTower.Market 与 Transport。折线用 P0a 的 `Tower.segsOfPts`；
下列两处换价桥分别复用主线的段端点换价律、确认行换价律和真实升层。
-/

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Path
open Chan.Proofs.InterfaceLaws ChanLab.Tower
namespace ChanLab.Fin.GreeksTwoRows

@[expose] public section

variable {A B : Type} [LinearOrder A] [LinearOrder B]

/-- Transport.segsMap：直接展开项目折线，在同一索引核对方向、区间、端价及来源。 -/
private theorem polylineMap (f : OrderEmb A B) {n : Nat} (xs : Fin n → A) :
    segsOfPts (List.ofFn (fun i => f.apply (xs i))) =
      (segsOfPts (List.ofFn xs)).map (Seg.mapEmb f) := by
  apply List.ext_getElem (by simp [segsOfPts])
  intro i hi hj
  simp only [segsOfPts, List.getElem_map, List.getElem_zipIdx, List.getElem_zip,
    List.getElem_tail, List.getElem_ofFn, Nat.zero_add, Seg.ofBounds, Seg.mapEmb, mapBarEmb,
    emb_lt_iff, emb_min, emb_max]

/-- Transport.confGoMap：只把已有的确认行换价律沿真实升层递推。 -/
private theorem confGoMap (f:OrderEmb A B) (dir:CoarseDirPolicy) (k:Nat) (s:Stage A) (fuel:Nat):
 confirmedCutsGo (carryNineRule CarryNineParams.default) dir k (mapStageEmb f s) fuel=confirmedCutsGo (carryNineRule CarryNineParams.default) dir k s fuel:=by
 induction fuel generalizing k s with
 | zero => rfl
 | succ fuel ih =>
   unfold confirmedCutsGo
   have e : confirmedRow (carryNineRule CarryNineParams.default) k (mapStageEmb f s).items=confirmedRow (carryNineRule CarryNineParams.default) k s.items :=
    confirmedRow_carry_default_mapEmb k f s.items
   rw [e]
   cases confirmedRow (carryNineRule CarryNineParams.default) k s.items with
   | nil => rfl
   | cons j js =>
     dsimp only [mapStageEmb]
     rw [show (⟨s.items.map (Seg.mapEmb f), s.raw⟩ : Stage B) = mapStageEmb f s from rfl,
       ascend_mapStageEmb]
     cases s.ascend dir ((0 :: j :: js).map fun idx => s.raw[idx]?.getD 0) with
     | none => rfl
     | some p =>
        simp only [Option.map_some]
        exact congrArg (_ :: ·) (ih (k + 1) p.2)

private theorem confMap (dir:CoarseDirPolicy) (f:OrderEmb A B) (base:AltSeq A) :
 confirmedCuts (carryNineRule CarryNineParams.default) dir (base.mapEmb f)=confirmedCuts (carryNineRule CarryNineParams.default) dir base:=by
 unfold confirmedCuts
 have hstage : Stage.bottom (base.mapEmb f) = mapStageEmb f (Stage.bottom base) := by
    simp [Stage.bottom, AltSeq.mapEmb, mapStageEmb]
 rw [hstage]
 simp only [AltSeq.mapEmb, List.length_map]
 exact confGoMap f dir 0 _ _

/-- 第 0 行的底层顶点坐标，含初始顶点。 -/
def firstRow : List Nat := [0,9,18,27,36,45,54,63,72,81]

set_option maxHeartbeats 50000000
set_option maxRecDepth 100000

def original {P : Type} [LinearOrder P] (f:I→P) := ChanLab.Tower.segsOfPts (List.ofFn f)

def stockSmall : AltSeq ℚ := ⟨original stockQ,by decide +kernel⟩

def codeSmall : AltSeq ℚ := ⟨original codeQ,by decide +kernel⟩

theorem smallResults :
 (canonicalCuts (carryNineRule CarryNineParams.default) .firstSegment stockSmall).take 2 = [firstRow,[0,72]] ∧
 (canonicalCuts (carryNineRule CarryNineParams.default) .firstSegment codeSmall).take 2 = [firstRow,[0,81]] ∧
 (confirmedCuts (carryNineRule CarryNineParams.default) .firstSegment stockSmall).take 2 = [firstRow,[0,72]] ∧
 (confirmedCuts (carryNineRule CarryNineParams.default) .firstSegment codeSmall).take 2 = [firstRow,[0,81]] := by decide +kernel

/-- 校准后的期权段是有理坐标 q 经严格递增的 L 换价，不是从正股保序换价。 -/
theorem optionSource : original actual = codeSmall.items.map (Seg.mapEmb qEmb) := by
  rw [show actual = (fun t => qEmb.apply (codeQ t)) from funext codeToPrice]
  exact polylineMap qEmb codeQ

theorem stockSource : original stockR= stockSmall.items.map (Seg.mapEmb castEmb) :=
 polylineMap castEmb stockQ

noncomputable def stockBase : AltSeq ℝ :=
 ⟨original stockR,by rw [stockSource];exact (stockSmall.mapEmb castEmb).alternating⟩

noncomputable def optionBase : AltSeq ℝ :=
 ⟨original actual,by rw [optionSource];exact (codeSmall.mapEmb qEmb).alternating⟩

private theorem sameBase {A:Type} [LinearOrder A] {s t:AltSeq A} (h:s.items=t.items):s=t:=by
 cases s;cases t;congr

theorem realResults :
 (canonicalCuts (carryNineRule CarryNineParams.default) .firstSegment stockBase).take 2 = [firstRow,[0,72]] ∧
 (canonicalCuts (carryNineRule CarryNineParams.default) .firstSegment optionBase).take 2 = [firstRow,[0,81]] ∧
 (confirmedCuts (carryNineRule CarryNineParams.default) .firstSegment stockBase).take 2 = [firstRow,[0,72]] ∧
 (confirmedCuts (carryNineRule CarryNineParams.default) .firstSegment optionBase).take 2 = [firstRow,[0,81]] := by
 have es:stockBase=stockSmall.mapEmb castEmb:=sameBase stockSource
 have eo:optionBase=codeSmall.mapEmb qEmb:=sameBase optionSource
 rw [es,eo,canonicalCuts_carry_default_mapEmb,canonicalCuts_carry_default_mapEmb,confMap,confMap]
 exact smallResults

/-- 不是全序嵌入：底层第 1 和 40 顶点已严格翻序。 -/
theorem remoteFlip : stockR 1<stockR 40 ∧ actual 40<actual 1 := by
 constructor
 · exact Rat.cast_lt.mpr (by decide +kernel : stockQ 1<stockQ 40)
 · rw [codeToPrice,codeToPrice];apply liftStrict;exact Rat.cast_lt.mpr (by decide +kernel : codeQ 40 < codeQ 1)

/-- 同一曲面与时钟下，带内持序，但规范塔与确认塔均在第二行分歧。 -/
theorem marginDoesNotFixNext :
 Margin surface state stockR 20 ∧ Tie surface state stockR 20 ∧
 VAgree 20 stockR actual ∧
 canonicalCuts (carryNineRule CarryNineParams.default) .firstSegment stockBase ≠ canonicalCuts (carryNineRule CarryNineParams.default) .firstSegment optionBase ∧
 confirmedCuts (carryNineRule CarryNineParams.default) .firstSegment stockBase ≠ confirmedCuts (carryNineRule CarryNineParams.default) .firstSegment optionBase := by
 refine ⟨margin,ties,band20,?_,?_⟩
 · intro h;have e:=realResults.1;rw [h,realResults.2.1] at e;contradiction
 · intro h;have e:=realResults.2.2.1;rw [h,realResults.2.2.2] at e;contradiction

end
end ChanLab.Fin.GreeksTwoRows
