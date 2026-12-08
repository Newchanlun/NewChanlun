import Chan.Defs.Limits.Liveness
import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.CutChainBasics
import Chan.Proofs.DivergenceLimitsBoundedTerm

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Limits
open Chan.Defs.Order Chan.Defs.Path Chan.Defs.Signal
open Chan.Proofs.CanonicalTower Chan.Proofs.CutChainBasics

-- 1. Item 2 check: badNoLawsRule on 1-segment base
def oneSegBase : AltSeq Nat := ⟨prices [0, 2], by decide +kernel⟩

#eval badNoLawsRule.ends 0 oneSegBase.items [] 0
#eval (badNoLawsRule.rank 0 oneSegBase.items [] 0 1).isSome

-- 2. Item 2/4 check: carryNineRule default on 4-segment alternating base and bPos
def fourSegBase : AltSeq Nat := ⟨prices [0, 2, 0, 2, 0], by decide +kernel⟩

#eval (carryNineRule CarryNineParams.default).ends 0 fourSegBase.items [] 0
#eval (carryNineRule CarryNineParams.default).ends 0 bPos.items [] 0

-- 3. Item 3 check: 3-leg center with z.c.source.last = 3 (over Int)
def wsSteps : List (Seg Int) :=
  [ Seg.ofBounds .down ⟨6, 10, by decide⟩ ⟨0, 1, by decide⟩ 10 6 (by decide) (by decide)
  , Seg.ofBounds .up   ⟨6, 8,  by decide⟩ ⟨1, 2, by decide⟩ 6  8 (by decide) (by decide)
  , Seg.ofBounds .down ⟨5, 8,  by decide⟩ ⟨2, 3, by decide⟩ 8  5 (by decide) (by decide) ]

def wsCenter? : Option (Center Int) := Center.window? wsSteps 0 3

#eval wsCenter?.isSome
#eval wsCenter?.map (fun z => (z.core.lo, z.core.hi, z.c.source.first, z.c.source.last))
