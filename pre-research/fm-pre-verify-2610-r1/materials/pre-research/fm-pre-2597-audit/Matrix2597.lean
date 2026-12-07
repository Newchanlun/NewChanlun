import Audit2597

namespace Audit2597
open Research2597
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Level Chan.Defs.Dynamics
open ChanTest.Fm2556SmallToBigWitnesses

/-- 每行依次为 C0、C1a、C1b、C2a、C2aPos、C2b、C3、C4a、C4b、C5a、C5b、C6。 -/
def row (d : Decomposition ℚ) (j : StrengthJudge ℚ) (c : RetestConsolJudge ℚ)
    (s : Option (SubFirstCtx ℚ)) (x : Option DynamicsCtx) (side : Dir) (k : Nat) :=
  [cfgC0.toFull,cfgC1a,cfgC1b,cfgC2a.toFull,cfgC2aPos.toFull,cfgC2b,cfgC3.toFull,
   cfgC4a.toFull,cfgC4b.toFull,cfgC5a.toFull,cfgC5b.toFull,cfgC6.toFull].map
    (fun cfg => secondStrengthWith cfg d j c s x side k)

def bigRow (d : Decomposition ℚ) (h : List ℚ) (s : SubFirstCtx ℚ) (x : DynamicsCtx) :=
  row d (divJudge recipe2597 .strict h) (realConsolRetestJudge recipe2597 .strict h)
    (some s) (some x) .up 10
private abbrev I : Option SecondStrength := some .intermediate
private abbrev W : Option SecondStrength := some .weak
private abbrev S : Option SecondStrength := some .strongest
private abbrev N : Option SecondStrength := none
theorem allRows :
    bigRow dT1a hT1a subCtxT1a dynCtxT1aNow = [N,N,N,I,I,I,I,I,I,I,I,I] ∧
    bigRow dT1a hT1a subCtxT1a dynCtxT1aExt = [N,I,I,I,I,I,I,I,I,I,I,I] ∧
    bigRow dT1b hT1b subCtxT1b dynCtxT1b = [N,N,N,I,I,I,I,N,N,I,I,I] ∧
    bigRow dT2 hT2 subCtxT2 dynCtxT2 = [N,N,N,W,W,W,W,N,N,W,W,W] ∧
    row dT3 alwaysFalseJudge alwaysFalseConsol none (some dynCtxT3) .down 6 = [N,N,N,N,N,N,N,I,I,I,I,I] ∧
    row dT4 alwaysFalseJudge alwaysFalseConsol none none .up 6 = [N,N,N,N,N,N,N,N,I,N,I,N] ∧
    bigRow dT5 hT5 subCtxT5 dynCtxT5 = [N,N,N,N,W,N,N,N,N,N,N,W] ∧
    bigRow dT6New hT6 subCtxT6 dynCtxT6 = [N,N,N,S,S,S,S,S,S,S,S,S] ∧
    bigRow dT6OldWithExt hT6 subCtxT6 dynCtxT6 = [N,N,N,N,N,N,N,N,S,N,S,N] ∧
    row dT7 alwaysFalseJudge alwaysFalseConsol none none .down 3 = [N,N,N,N,N,N,N,N,N,I,I,I] := by
  decide +kernel

/-- 将小级一类点对在二类点结束时，而不是提前两段的转折。直接次级、同原始时刻、同末价。 -/
def firstAtEnd (level : Nat) (d : Decomposition ℚ) (s : SubFirstCtx ℚ) (side : Dir) (k : Nat) : Bool :=
  decide (level = d.depth ∧ s.dSub.depth + 1 = level ∧ k = d.origin + 2 ∧ 0 < s.subCut) &&
    decide (phaseAt d k = some .transition) &&
    firstPoint s.dSub s.subJudge side s.subCut &&
    match d.steps[k-2]?, d.steps[k-1]?, s.dSub.steps[s.subCut-1]? with
    | some a,some b,some t => decide (a.dir = side ∧ b.dir = side.flip ∧
        b.source.last = t.source.last ∧ b.exit = t.exit)
    | _,_,_ => false

def structuralSub : SubFirstCtx ℚ := {subCtxT1a with subJudge := fun _ _ _ _ => true}

theorem smallerAtEnd :
    let d := blank [sb5, mkSegQ .down 4 7 7 4 13 15 (by decide) (by decide) (by decide) (by decide)] 1 0 (by decide)
    firstAtEnd 1 d structuralSub .up 2 = true ∧
    firstAtEnd 1 dT1a structuralSub .up 10 = false ∧
    secondStrengthCore cfgC2a dT1a alwaysFalseJudge alwaysFalseConsol (some structuralSub) .up 10 = I := by
  decide +kernel

theorem contextsAreIndependent :
    secondStrengthCore cfgC2a dT1a alwaysFalseJudge alwaysFalseConsol (some structuralSub) .up 10 = I ∧
    secondStrengthWith cfgC2b dT1a alwaysFalseJudge alwaysFalseConsol (some structuralSub) none .up 10 = none := by
  decide +kernel
#print axioms contextsAreIndependent

/-- 非空的首点并不能令缺少反弹或回试的旧入口非空。这里 cut 后一段的方向被有意取成同向。 -/
theorem noneEvenAfterFirst :
    let d := mkBigDecomp10 b8T2 b8T2 8 (by decide)
    let j : StrengthJudge ℚ := fun _ _ _ _ => true
    firstPoint d j .up 8 = true ∧ secondStrength? d j .up 10 = none := by decide +kernel

theorem t1aPriceAndT4Phases :
    dT1a.prices? 9 = some (14,8) ∧ bgZ2.core.lo = 13 ∧ bgZ2.core.hi = 14 ∧
    phaseAt dT4 2 = some .transition ∧ phaseAt dT4 3 = some .oscillation ∧
    phaseAt dT4 6 = some .oscillation := by decide +kernel
#print axioms allRows
#print axioms smallerAtEnd
#print axioms noneEvenAfterFirst
#print axioms t1aPriceAndT4Phases
end Audit2597
