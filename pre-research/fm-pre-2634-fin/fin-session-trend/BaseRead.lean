module
public import SessionRead
public import Pricing
namespace SessionResult
open NewClockTree SessionRead
open Chan.Defs Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Dynamics Chan.Defs.Level
@[expose] public section
def timed (m : Time) (w : Leaf := 18) := (tape width m w).take 16
def srcWindow : ForceWindow := ⟨⟨6,7,by decide⟩,⟨14,15,by decide⟩,none,by decide⟩
def spec : ForceSpec := ⟨srcWindow,⟨fun _ x => x⟩,.endpointDiff,.interiorOnly⟩
def force (h : List ℚ) := (evalForce spec h .down .earlier,evalForce spec h .down .later,
  MakesNewExtreme h .down srcWindow.earlier srcWindow.later)
def label (h : List ℚ) (p : CarryNineParams := standard) (cl : Clock := .confirmed) (mode : ForceCompareMode := .strict) :=
  (TrendDiv (rule p) (analysis p cl) 0 0 h .down spec mode,
  ConsolDiv (rule p) (analysis p cl) 0 0 h .down spec mode,
  DivOnline (rule p) (analysis p cl) 0 0 h .down spec mode)
def follow (h tail : List ℚ) (p : CarryNineParams := standard) (cl : Clock := .confirmed) :=
  (DivConfirmed (rule p) (analysis p cl) 0 0 h tail .down spec .strict,
  DivTouchedCore (rule p) (analysis p cl) 0 0 h tail .down spec .strict)
end
end SessionResult
