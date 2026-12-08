#!/bin/bash
set -eu
root=/var/tmp/fm-pre-w4-cex-fm40b
cat > "$root/WitnessDiag3.lean" <<'LEAN_2625'
module

public import Chan.Defs.Dynamics.StructImpulse
public meta import Chan.Defs.Dynamics.StructImpulse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace ChanTest.StructImpulseWitnesses

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Dynamics

/-- 来源跨度 `[a, b]`、从价 `p` 走到价 `q` 的一段；方向按端价取。 -/
def leg (a b : Nat) (ab : a < b) (p q : ℚ) : ImpulseLeg :=
  let s := Seg.ofBounds (if p ≤ q then .up else .down) ⟨min p q, max p q, min_le_max⟩
    ⟨a, b, Nat.le_of_lt ab⟩ p q
    ⟨min_le_left .., le_max_left ..⟩ ⟨min_le_right .., le_max_right ..⟩
  ⟨s, DirectedEndpoints.fromSeg s, ab⟩

/-- 单段窗。 -/
def single (a : ImpulseLeg) : ImpulseWindow := ⟨a, [], List.IsChain.singleton _⟩

/-- 上、下、上三段：0 到 5，5 到 4，4 到 6，每段历时一格。速度依次是 5、-1、2。 -/
def legA : ImpulseLeg := leg 0 1 (by decide) 0 5

/-- 见 `legA`。 -/
def legB : ImpulseLeg := leg 1 2 (by decide) 5 4

/-- 见 `legA`。 -/
def legC : ImpulseLeg := leg 2 3 (by decide) 4 6

def wABC : ImpulseWindow := ⟨legA, [legB, legC], by decide +kernel⟩

def wBC : ImpulseWindow := ⟨legB, [legC], by decide +kernel⟩

/-- 另一条可作 `wBC` 前驱的段：从 0 到 9，历时一格，速度 9。 -/
def legA' : ImpulseLeg := leg 0 1 (by decide) 0 9

/-! ## 六种读数在同一个窗上的取值 -/

theorem six_readings_on_wBC :
    [impulseIn .endpointDiff .up wBC, impulseIn .posVar .up wBC,
      impulsePre .endpointDiff .up legA wBC (by decide +kernel),
      impulsePre .posVar .up legA wBC (by decide +kernel),
      impulseZero .endpointDiff .up 0 wBC, impulseZero .posVar .up 0 wBC] =
      [3, 3, -3, 3, 2, 3] := by decide +kernel

/-! ## 只读窗内的读数不可加；从静止起算的读数不可加 -/

theorem impulseIn_not_additive :
    [impulseIn .endpointDiff .up wABC, impulseIn .endpointDiff .up (single legA),
      impulseIn .endpointDiff .up wBC] = [-3, 0, 3] := by decide +kernel

theorem impulseZero_not_additive :
    [impulseZero .endpointDiff .up 0 wABC, impulseZero .endpointDiff .up 0 (single legA),
      impulseZero .endpointDiff .up 0 wBC] = [2, 5, 2] := by decide +kernel

/-! ## 带前驱的读数随前驱而变 -/

theorem impulsePre_depends_on_predecessor :
    [impulsePre .endpointDiff .up legA wBC (by decide +kernel),
      impulsePre .endpointDiff .up legA' wBC (by decide +kernel)] = [-3, -7] := by decide +kernel

/-! ## 末态速度与正变差在有回吐的窗上不同 -/

theorem fromRest_two_readings_differ :
    impulseFromRest .up wABC = ⟨2, 8⟩ ∧ impulseFromRest .up (single legA) = ⟨5, 5⟩ := by decide +kernel

/-! ## 回吐趋于消失时读数不趋于并成一段后的读数 -/

/-- 回吐幅度为 `eps` 的三段窗：0 到 5，5 到 `5 - eps`，`5 - eps` 到 6，每段历时一格。 -/
def dip (eps : ℚ) : List ImpulseLeg :=
  [leg 0 1 (by decide) 0 5, leg 1 2 (by decide) 5 (5 - eps), leg 2 3 (by decide) (5 - eps) 6]

def dipTenth : ImpulseWindow :=
  ⟨leg 0 1 (by decide) 0 5,
    [leg 1 2 (by decide) 5 (49 / 10), leg 2 3 (by decide) (49 / 10) 6], by decide +kernel⟩

def dipThousandth : ImpulseWindow :=
  ⟨leg 0 1 (by decide) 0 5,
    [leg 1 2 (by decide) 5 (4999 / 1000), leg 2 3 (by decide) (4999 / 1000) 6], by decide +kernel⟩

theorem readings_jump_across_merge :
    impulseFromRest .up dipTenth = ⟨11 / 10, 61 / 10⟩ ∧
      impulseFromRest .up dipThousandth = ⟨1001 / 1000, 6001 / 1000⟩ ∧
      impulseFromRest .up (single (leg 0 3 (by decide) 0 6)) = ⟨2, 2⟩ := by decide +kernel

#eval (impulseFromRest .up dipTenth).terminalSpeed
#eval (impulseFromRest .up dipTenth).positiveVariation
#eval (impulseFromRest .up dipThousandth).terminalSpeed
#eval (impulseFromRest .up dipThousandth).positiveVariation
#eval (impulseFromRest .up (single (leg 0 3 (by decide) 0 6))).terminalSpeed
#eval (impulseFromRest .up (single (leg 0 3 (by decide) 0 6))).positiveVariation
end ChanTest.StructImpulseWitnesses
LEAN_2625
bash "$root/lean.sh" "$root/WitnessDiag3.lean"
