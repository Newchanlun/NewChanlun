module

public import ChanLab.Proved.Fin.Expiry.KlineTowerSpan
public import ChanLab.Proved.Tower.Evaluator

/-! 343 根真实 K 线导出九个底段的规范块。该例只证非空，不作紧性声明。 -/
public section
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level
open ChanLab.Base ChanLab.Tower Chan.Proofs.CanonicalTower
namespace ChanLab.Fin.KlineSpan.Witness
@[expose] def interp : List Nat → List Nat
  | a :: b :: rest =>
    let leg := if a ≤ b then (List.range (b-a)).map (a+·) else (List.range (a-b)).map (a-·)
    leg ++ interp (b :: rest)
  | xs => xs

@[expose] def sample (m : Nat) : List (Bar Nat) := mkPtRawBars <|
  ((interp ([5,1] ++ (List.range m).flatMap (fun _ => [9,5,13,9,17,9,13,5,9,1]) ++ [17]))
    ++ [18,0]).map (·+1)
@[expose] def seq (raw : List (Bar Nat)) := ((segmentBase ⟨.up⟩ oldPenRule 0 .main).build raw).seq
@[expose] def rule : BlockRule := carryNineRule CarryNineParams.default

@[expose] def tape := sample 5
@[expose] def market := seq tape
@[expose] def realized := realize .firstSegment (Stage.bottom market) [[0,9]]
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000
/-- 读数取自同一份原始 K 线输入：不是把人造线段事后贴上 K 线时间。 -/
theorem observed : tape.length=343 ∧ market.items.length=10 ∧
    canonicalCuts rule .firstSegment market = [[0,9]] ∧
    realized.map (fun st => st.2.raw) = some [0,9] ∧
    realized.map (fun st => st.2.items.map (fun a => (a.source.first,a.source.last))) =
      some [(4,292)] := by decide +kernel

theorem realCover : ∃ t : LevelTower rule .firstSegment market,
    ValidDecomp t = true ∧ IsLocalCanonical t = true ∧ t.cuts = [[0,9]] ∧
    ChanLab.Fin.KlineSpan.RawCover tape market 0 9 108 ∧
    ChanLab.Fin.KlineSpan.RawCover tape market 0 9 36 := by
  obtain ⟨t,h,e⟩ := canonicalCuts_exists_localCanonical (dir:=.firstSegment) carry_det carry_minThree market
  have row : t.cuts = [[0,9]] := e.trans observed.2.2.1
  have h0 : t.cuts[0]? = some [0,9] := by rw [row]; rfl
  have v := validDecomp_of_localCanonical t h
  have exactSpan := (ChanLab.Fin.KlineSpan.blockSpan carry_minThree ⟨.up⟩ oldPenRule 0 .main tape t v
    0 0 h0 (a:=0) (b:=9) rfl rfl).2.2
  have byLevel := (ChanLab.Fin.KlineSpan.layerSpan carry_minThree ⟨.up⟩ oldPenRule 0 .main tape t v
    0 0 h0 (a:=0) (b:=9) rfl rfl).1
  exact ⟨t,v,h,row,exactSpan,byLevel⟩

end ChanLab.Fin.KlineSpan.Witness
