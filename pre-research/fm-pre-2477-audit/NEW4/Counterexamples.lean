import ChanExplore.NoCapUpperWitnesses
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.Fm10bExpandBranch ChanExplore.NoCapUpper
namespace Independent2477
local instance : Inhabited (Seg Int) := ⟨mkSegI .up 0 0 0⟩
set_option maxRecDepth 32000

def zz9 := mkZigzag (ps_C9_b2_some.extract 11 32) (by decide +kernel) (by decide +kernel)
def t9 := mkTower1 rCarryNine zz9.toAltSeq
  (mkCutChain 20 [0,9,16,19] (by decide +kernel) (by decide +kernel) (by decide +kernel))
  (by decide +kernel) (by decide +kernel)
def zzN := mkZigzag [0,2,-8,-5,-8,1,-1,8,0,3,-6,0,-10,-9,-20,-18,-19,-17,-23,-15,-25,-13,-15,-12,-19,-14,-23,-16]
  (by decide +kernel) (by decide +kernel)
def tN := mkTower1 rNoCap zzN.toAltSeq
  (mkCutChain 27 [0,5,12,21,26] (by decide +kernel) (by decide +kernel) (by decide +kernel))
  (by decide +kernel) (by decide +kernel)
example : ValidDecomp t9 = true ∧ IsLocalCanonical t9 = true := by decide +kernel
example : ValidDecomp tN = true ∧ IsLocalCanonical tN = true := by decide +kernel

def getYs {r : BlockRule.{0}} {b : AltSeq Int} (t : LevelTower r .firstSegment b) := (level1Of t).getD []
-- 默认九段第二块向下，却须由至多 9 走到至少 10。
example : ¬ SeamMonotone (getYs t9) := by
  rintro (h|⟨p,h⟩)
  · have hn : (getYs t9) ≠ [] := by decide +kernel
    exact hn h
  · have h0 := h (i := 0) (s := (getYs t9)[0]!) (by rfl)
    have h1 := h (i := 1) (s := (getYs t9)[1]!) (by rfl)
    have h2 := h (i := 2) (s := (getYs t9)[2]!) (by rfl)
    have a : p 1 ≤ 9 := h0.2.2.2.1
    have b : p 2 ≤ p 1 := h1.2.2.2.2
    have c : 10 ≤ p 2 := h2.1
    omega
-- 无上限第三块向上，却须由至少 -10 走到至多 -12。
example : ¬ SeamMonotone (getYs tN) := by
  rintro (h|⟨p,h⟩)
  · have hn : (getYs tN) ≠ [] := by decide +kernel
    exact hn h
  · have h1 := h (i := 1) (s := (getYs tN)[1]!) (by rfl)
    have h2 := h (i := 2) (s := (getYs tN)[2]!) (by rfl)
    have h3 := h (i := 3) (s := (getYs tN)[3]!) (by rfl)
    have a : -10 ≤ p 2 := h1.2.2.1
    have b : p 2 ≤ p 3 := h2.2.2.2.2
    have c : p 3 ≤ -12 := h3.2.1
    omega

def zzJ := mkZigzag [0,1,0,1,0,1,0] (by decide +kernel) (by decide +kernel)
def tJ := mkTower1 rSameLevel0 zzJ.toAltSeq
  (mkCutChain 6 [0,3,6] (by decide +kernel) (by decide +kernel) (by decide +kernel))
  (by decide +kernel) (by decide +kernel)
example : ValidDecomp tJ = true ∧ IsLocalCanonical tJ = true := by decide +kernel
example : (getYs tJ).length = 2 := rfl
example : Joined (getYs tJ) := by
  intro i a b ha hb
  have hlt := (List.getElem?_eq_some_iff.mp hb).1
  change i + 1 < 2 at hlt
  have hi : i = 0 := by omega
  subst i
  obtain rfl := Option.some.inj ha
  obtain rfl := Option.some.inj hb
  rfl

-- 原 46 段默认九段见证有接缝的显式赋值。
def p46 (i : Nat) : Int := ([16,16,9,9,5,5,11,11] : List Int)[i]?.getD 0
example : SeamMonotone (getYs tower_C9_b3_exp) := by
  right
  refine ⟨p46, ?_⟩
  intro i s hs
  have hi := (List.getElem?_eq_some_iff.mp hs).1
  change i < 7 at hi
  have disj : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases disj with h|h|h|h|h|h|h <;> subst i <;> obtain rfl := Option.some.inj hs
  · change (16:Int) ≤ 16 ∧ 16 ≤ 25 ∧ 16 ≤ 16 ∧ 16 ≤ 25 ∧ 16 ≤ 16
    decide +kernel
  · change (9:Int) ≤ 16 ∧ 16 ≤ 21 ∧ 9 ≤ 9 ∧ 9 ≤ 21 ∧ 9 ≤ 16
    decide +kernel
  · change (9:Int) ≤ 9 ∧ 9 ≤ 19 ∧ 9 ≤ 9 ∧ 9 ≤ 19 ∧ 9 ≤ 9
    decide +kernel
  · change (2:Int) ≤ 9 ∧ 9 ≤ 21 ∧ 2 ≤ 5 ∧ 5 ≤ 21 ∧ 5 ≤ 9
    decide +kernel
  · change (0:Int) ≤ 5 ∧ 5 ≤ 12 ∧ 0 ≤ 5 ∧ 5 ≤ 12 ∧ 5 ≤ 5
    decide +kernel
  · change (5:Int) ≤ 5 ∧ 5 ≤ 16 ∧ 5 ≤ 11 ∧ 11 ≤ 16 ∧ 5 ≤ 11
    decide +kernel
  · change (11:Int) ≤ 11 ∧ 11 ≤ 19 ∧ 11 ≤ 11 ∧ 11 ≤ 19 ∧ 11 ≤ 11
    decide +kernel

def zzCount := mkZigzag [2,3,2,3,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1]
  (by decide +kernel) (by decide +kernel)
def tCount := mkTower1 rSameLevel0 zzCount.toAltSeq
  (mkCutChain 21 [0,3,6,9,12,15,18,21] (by decide +kernel) (by decide +kernel) (by decide +kernel))
  (by decide +kernel) (by decide +kernel)
example : ValidDecomp tCount = true ∧ IsLocalCanonical tCount = true ∧
    firstSeedFrom (getYs tCount) 0 = some 1 := by decide +kernel
def zzJN := mkZigzag [7,12,8,13,11,16,13,15,8,13,9,10] (by decide +kernel) (by decide +kernel)
def tJN := mkTower1 rNoCap zzJN.toAltSeq
  (mkCutChain 11 [0,5,10] (by decide +kernel) (by decide +kernel) (by decide +kernel))
  (by decide +kernel) (by decide +kernel)
def zzJ9 := mkZigzag [0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0] (by decide +kernel) (by decide +kernel)
def tJ9 := mkTower1 rCarryNine zzJ9.toAltSeq
  (mkCutChain 18 [0,9,18] (by decide +kernel) (by decide +kernel) (by decide +kernel))
  (by decide +kernel) (by decide +kernel)
example : ValidDecomp tJN = true ∧ IsLocalCanonical tJN = true ∧ (getYs tJN).length = 2 := by decide +kernel
example : Joined (getYs tJN) := by
  intro i a b ha hb
  have hlt := (List.getElem?_eq_some_iff.mp hb).1
  change i + 1 < 2 at hlt
  have hi : i = 0 := by omega
  subst i
  obtain rfl := Option.some.inj ha
  obtain rfl := Option.some.inj hb
  rfl

example : ValidDecomp tJ9 = true ∧ IsLocalCanonical tJ9 = true ∧ (getYs tJ9).length = 2 := by decide +kernel
example : Joined (getYs tJ9) := by
  intro i a b ha hb
  have hlt := (List.getElem?_eq_some_iff.mp hb).1
  change i + 1 < 2 at hlt
  have hi : i = 0 := by omega
  subst i
  obtain rfl := Option.some.inj ha
  obtain rfl := Option.some.inj hb
  rfl

end Independent2477
