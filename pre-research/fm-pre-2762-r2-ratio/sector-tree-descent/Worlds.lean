import Native
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
namespace SectorTree.Worlds
open QSC QSC.Markets SectorTree.Native
inductive Stock where | a | b | c | d deriving DecidableEq, Repr
inductive World where | mixed | swap | uniform | edge deriving DecidableEq, Repr

def four (a b c d : ℚ) : Stock → ℚ | .a => a | .b => b | .c => c | .d => d
def q89 : World → Stock → ℚ
  | .mixed => four 531 533 (2123/4) (2129/4)
  | .swap => four 533 531 (2129/4) (2123/4)
  | .uniform => four (531+9/16) (531+11/16) (531+13/16) (531+15/16)
  | .edge => four 531 533 (1061/2) (1067/2)
def shift : World → Stock → ℚ
  | .swap => four 3 (-3) 2 (-2)
  | _ => fun _ => 0
def feed (w : World) (name : Stock) : Quotes := fun i => at89 (q89 w name) i + shift w name
def pair {N} (a b : Tree N) : Tree N :=
  .node (n:=1) (fun _ => 1/2) (fun _ => by decide +kernel) (fun i => if i=0 then a else b)
def L := pair (.leaf Stock.a) (.leaf .b)
def R := pair (.leaf Stock.c) (.leaf .d)
def root := pair L R
def nodes := [("根",root),("左",L),("右",R),("甲",.leaf .a),("乙",.leaf .b),("丙",.leaf .c),("丁",.leaf .d)]

@[simp] theorem pairQuote {I N} (v : N → Tape I) (a b : Tree N) (i : I) :
    (pair a b).quote v i = (a.quote v i+b.quote v i)/2 := by
  simp [pair,Tree.quote,basket,Fin.sum_univ_two]; ring

/-- All 111 timestamps, including the changed one. The first three markets
    have identical roots; the first two have identical immediate sectors too. -/
theorem rawRoot (w : World) :
    root.quote (feed w) = at89 (if w = .edge then 532 else 2127/4) := by
  funext i
  by_cases e : (89:Tick)=i <;> cases w <;>
    simp [root,L,R,pairQuote,Tree.quote,feed,at89,change,e,q89,shift,four] <;> ring
theorem sameSectors : L.quote (feed .mixed) = L.quote (feed .swap) ∧
    R.quote (feed .mixed) = R.quote (feed .swap) := by
  constructor <;> funext i <;> by_cases e : (89:Tick)=i <;>
    simp [L,R,pairQuote,Tree.quote,feed,at89,change,e,q89,shift,four] <;> ring

def br (t : Tree Stock) (w : World) :=
  ChanLab.Fin.Xidx.fullBranch (times.map (t.quote (feed w)))
set_option maxRecDepth 200000
set_option maxHeartbeats 0
/-- Equality of root and of both sector tapes does not identify the requested stock. -/
theorem namedCounter : br (.leaf .a) .mixed = some .expansionUp ∧
    br (.leaf .a) .swap = none ∧
    br L .mixed = none ∧ br R .mixed = some .expansionUp ∧
    br root .mixed = some .expansionUp := by decide +kernel

/-- Even knowing the two identical sector tapes does not identify a stock on the chain. -/
theorem rightFlip : br (.leaf .c) .mixed = some .expansionUp ∧ br (.leaf .d) .mixed = none ∧
    br (.leaf .c) .swap = none ∧ br (.leaf .d) .swap = some .expansionUp := by decide +kernel

/-- Unconditional existence already fails on the previously admitted 242-tick
    example: both actual children have a different (nonempty!) branch than the parent. -/
theorem noFreeDescent :
    let p := ChanLab.Fin.Xidx.P .a; let q := ChanLab.Fin.Xidx.Q .a
    ChanLab.Fin.Xidx.fullBranch (ChanLab.Fin.Xidx.mix (1/2) (1/2) p q) = some .expansionUp ∧
    ChanLab.Fin.Xidx.fullBranch p = some .separatedUp ∧ ChanLab.Fin.Xidx.fullBranch q = some .separatedUp := by
  obtain ⟨p,q,b,_⟩ := ChanLab.Fin.Xidx.branchFlip .a .full
  exact ⟨b,p,q⟩
end SectorTree.Worlds
