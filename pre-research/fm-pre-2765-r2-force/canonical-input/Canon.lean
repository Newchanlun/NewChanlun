import Chan.Proofs.ForceSpecBasics
import Chan.Audit.Separation.Fm82ThirdPoints
import ChanLab.Proved.Tower.Prefix
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Order
open Chan.Audit.Separation.Fm82ThirdPoints ChanLab.Tower
namespace Q1Canonical
def r : BlockRule.{0}:=carryNineRule CarryNineParams.default
def pattern : List ℚ :=
 ([0,10,6,9,7,20,16,19,17]:List ℚ).map (fun q=>q*(16/85)-16/5) ++
 [3,0,3,0,3,0,3,0,3] ++ [0,2,1,5,4,9,6,8,6,8,6,8,2]
def common: List ℚ :=pattern.map (·+4)
def hs (v:ℚ):=common++[v]
def family (a:Bool):=hs (if a then 13/2 else 11)
def base (a:Bool):AltSeq ℚ:=⟨legs (family a),by cases a <;> decide +kernel⟩
def cuts (a:Bool) : List (List Nat) := if a then [[0,8,17,21,30],[0,21]] else [[0,8,17,31]]
def tower (a:Bool):LevelTower r .firstSegment (base a) := by
 cases a with
 | false=>exact ⟨⟨[⟨[0,8,17,31],by decide,by decide,by decide⟩],by decide⟩,by decide,by decide +kernel⟩
 | true=>exact ⟨⟨[⟨[0,8,17,21,30],by decide,by decide,by decide⟩,
                   ⟨[0,21],by decide,by decide,by decide⟩],by decide⟩,by decide,by decide +kernel⟩
theorem real (a:Bool) : ValidDecomp (tower a)=true ∧ IsLocalCanonical (tower a)=true ∧
 (tower a).cuts=cuts a ∧ canonicalCuts r .firstSegment (base a)=cuts a := by
 cases a <;> decide +kernel
theorem allCanonical {a:Bool} (t:LevelTower r .firstSegment (base a))
 (hc:IsLocalCanonical t=true) : t.cuts=cuts a :=
 (localCanonical_carry_default_cuts_eq t hc).trans (real a).2.2.2
def firstSegments (base':AltSeq ℚ) (cs:List (List Nat)) : Option (List (Seg ℚ)) := do
 let row←cs[0]?
 let (_,upper)←(Stage.bottom base').ascend .firstSegment row
 return upper.items
def segs (a:Bool):List (Seg ℚ):=
 (firstSegments (base a) (canonicalCuts r .firstSegment (base a))).get (by cases a <;> decide +kernel)
theorem actualUpper (a:Bool) : ((tower a).stages?.bind (fun (lv,top)=>
 if lv.length=1 then some top.items else lv[1]?.map (fun s=>s.1.items)))=some (segs a) := by
 cases a <;> decide +kernel
def w:ForceWindow:=⟨⟨8,9,by decide⟩,⟨22,23,by decide⟩,none,by decide⟩
theorem commonInput : (family true).length=32 ∧ (family false).length=32 ∧
 (family true).take 31=common ∧ (family false).take 31=common ∧
 (family true)[31]?=some (13/2) ∧ (family false)[31]?=some 11 := by decide +kernel
theorem priceBand (a:Bool):∀p∈family a, (4/5:ℚ)≤p ∧ p≤13 := by cases a <;> decide +kernel
theorem windowFromSteps (a:Bool) (d:Decomposition ℚ) (same:d.steps=(base a).items) :
 ForceWindow.ofDecomp? d 8 22 none=some w := by
 unfold ForceWindow.ofDecomp?; simp only [same];cases a <;> decide +kernel
end Q1Canonical
