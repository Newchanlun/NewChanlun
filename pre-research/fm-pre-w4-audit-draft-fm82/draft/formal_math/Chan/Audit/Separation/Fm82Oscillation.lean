module

public import Chan.Audit.Separation.Fm82SecondBuy
public import Chan.Defs.Level.SameLevel
public import Chan.Defs.Level.Canonical

/-!
# FM-82：B-13 震荡买点不被一二三类信号覆盖

构造在 #2555 正深度判例的折线后加一个合法三段块，用同一个账本和切点核对在线、
确认及一二三类信号。此处只检验信号归类，不检验必然获利或所有结构切点覆盖。
-/

@[expose] public section

namespace Chan.Audit.Separation.Fm82Oscillation

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics
open Chan.Audit.Separation.Fm82ThirdPoints

set_option maxRecDepth 32768

def path : List ℚ := [150, 165, 155, 170, 145, 160, 140, 162, 148, 165, 145, 155, 148, 155, 149, 156]
def base : AltSeq ℚ := ⟨legs path, by decide +kernel⟩
def rule : BlockRule.{0} := sameLevelRule 0 noCapRule
def row : CutChain base.items.length := ⟨[0, 3, 6, 9, 12, 15], by decide, by decide, by decide⟩
def tower : LevelTower rule .firstSegment base := ⟨⟨[row], by decide⟩, by decide +kernel, by decide +kernel⟩
def xs := ((tower.stages?).get (by decide +kernel)).2.items
def z := (Center.window? xs 0 4).get (by decide +kernel)

def ledger : StageLedger rule 1 xs [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg xs[i.val]
  legal := by decide
  completed := []
  aligned := rfl
  centers := [z]
  chronological := by decide
  actual := by decide +kernel
  respectsCuts := by decide
  accounts := by decide
  origin := 0
  originBounded := by decide

def certify (ys : List (Seg ℚ)) (marks : List Nat) : Option (StageLedger rule 1 ys marks) :=
  if h : ys = xs then
    if hm : marks = [0] then some (h ▸ hm ▸ ledger) else none
  else none

def observed := Decomposition.ofTowerStage? tower 1 certify
def stage := observed.get (by decide +kernel)
def strength := divJudge Fm82SecondBuy.amplitude .strict path

/-- B-13：15 段规范塔在深度 1 提取成功，切点 4 贴核回落，在线和随后确认的震荡买成立；
同一分解的同一切点两侧一、二、三类信号与两侧类三点均为假。 -/
theorem oscillationWithoutAnyClass :
    ValidDecomp tower = true ∧ IsCanonical tower = true ∧ observed.isSome = true ∧
    phaseAt stage 4 = some .oscillation ∧
    isOscillationBuy stage 4 = true ∧ isConfirmedOscillationBuy stage 4 = true ∧
    isFirstBuy stage strength 4 = false ∧ isFirstSell stage strength 4 = false ∧
    isSecondBuy stage strength 4 = false ∧ isSecondSell stage strength 4 = false ∧
    isThirdBuy stage 4 = false ∧ isThirdSell stage 4 = false ∧
    isPseudoThirdBuy stage 4 = false ∧ isPseudoThirdSell stage 4 = false := by
  decide +kernel

end Chan.Audit.Separation.Fm82Oscillation

