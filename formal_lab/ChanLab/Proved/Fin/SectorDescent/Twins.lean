module

public import ChanLab.Proved.Fin.SectorDescent

/-! 两个 111 拍市场的八片叶：核验已录来源回执及显式价档条件。
    具体制票器是否返回这张有序背景表，另由 ReadTree 逐项实算。 -/

@[expose] public section

namespace ChanLab.Fin.SectorDescent.Twins
open Chan.Defs.Base ChanLab.Base.QueryCertificate ChanLab.Base.SegmentCut
abbrev Tick := Fin 111
abbrev Quotes := Tape Tick
abbrev Stock := Fin 4

/-- 冻件 fixtures/531.txt 的逐拍点价。 -/
def reference : Vector Nat 111 := #v[
  81, 80, 134, 188, 242, 296, 260, 224, 188, 152, 206, 260, 314, 368, 323, 278, 233, 188, 218,
  248, 278, 308, 263, 218, 173, 128, 185, 242, 299, 356, 318, 280, 242, 204, 261, 318, 375, 432,
  378, 324, 270, 216, 252, 288, 324, 360, 306, 252, 198, 144, 237, 330, 423, 516, 454, 392, 330,
  268, 361, 454, 547, 640, 607, 574, 541, 508, 530, 552, 574, 596, 563, 530, 497, 464, 515, 566,
  617, 668, 634, 600, 566, 532, 583, 634, 685, 736, 682, 628, 574, 531, 556, 592, 628, 664, 610,
  556, 502, 448, 511, 574, 637, 700, 658, 616, 574, 532, 595, 658, 721, 784, 783]
def seed (i : Tick) : ℚ := reference[i]
def four (a b c d : ℚ) : Stock → ℚ := fun i => #v[a,b,c,d][i]

def at89 (a : Quotes) (q : ℚ) : Quotes := fun i => if i=89 then q else a i
def feed (a : Quotes) (q shift : Stock → ℚ) (n : Stock) : Quotes := fun i => at89 a (q n) i + shift n
def mixed (a : Quotes) := feed a (four 531 533 (2123/4) (2129/4)) (fun _ => 0)
def swapped (a : Quotes) := feed a (four 533 531 (2129/4) (2123/4)) (four 3 (-3) 2 (-2))
def prices (swap : Bool) : Stock → Quotes := if swap then swapped seed else mixed seed
def samples : Three Quotes := ⟨at89 seed 531,at89 seed 532,at89 seed 533⟩
def plan? := PassSpec.issue? ⟨.up⟩ oldPenRule .preferEarlier .main 0 89 81 samples

def prog := readyQ ⟨.up⟩ oldPenRule (List.finRange 111)
def source := oracle (pointBar samples.low)
def log := Prog.record source prog
def keys? := Prog.run source prog

set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
/-- 八片叶精确重放同一来源词，参考带确有成功返回的键列。 -/
theorem twinWords : keys?.isSome = true ∧ ∀ (swap : Bool) (n : Stock),
    Prog.verify (oracle (pointBar (prices swap n))) prog log = some keys? := by decide +kernel

/-- 科研件 evidence/guards.tsv 的有序原子；它不是制票器的定义。 -/
def observedGuards : List (Atom Tick) := [
  .lt 1 0, .lt 0 25, .lt 25 2, .lt 2 49, .lt 49 9,
  .lt 9 24, .lt 24 26, .lt 26 8, .lt 8 48, .lt 48 33,
  .lt 33 10, .lt 10 41, .lt 41 18, .lt 18 16, .lt 16 50,
  .lt 50 4, .lt 4 42, .lt 42 6, .lt 6 34, .lt 34 22,
  .lt 22 57, .lt 57 40, .lt 40 20, .lt 20 5, .lt 5 28,
  .lt 28 46, .lt 46 21, .lt 21 12, .lt 12 30, .lt 30 14,
  .lt 14 44, .lt 44 56, .lt 56 29, .lt 29 45, .lt 45 58,
  .lt 58 13, .lt 13 36, .lt 36 38, .lt 38 52, .lt 52 37,
  .lt 37 97, .lt 97 54, .lt 54 73, .lt 73 72, .lt 72 96,
  .lt 96 65, .lt 65 98, .lt 98 74, .lt 74 53, .lt 53 66,
  .lt 66 89, .lt 81 64, .lt 64 60, .lt 60 90, .lt 90 70,
  .lt 70 80, .lt 80 68, .lt 68 82, .lt 82 106, .lt 106 69,
  .lt 69 62, .lt 62 94, .lt 94 76, .lt 76 92, .lt 92 78,
  .lt 78 100, .lt 100 61, .lt 61 102, .lt 102 93, .lt 93 77,
  .lt 77 86, .lt 86 84, .lt 84 101, .lt 101 108, .lt 108 85,
  .lt 85 110, .lt 110 109, .eq 17 8, .eq 32 4, .eq 88 68,
  .eq 104 68, .eq 105 81, .lt 66 81, .lt 89 64]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem twinGuards : ∀ (swap : Bool) (n : Stock),
    observedGuards.all (Atom.test (prices swap n)) = true := by decide +kernel

/-- 一次性核实际 plan 的有序表，随后八片叶不需各自再提交签名或中间节点前提。 -/
theorem enrolled {s : PassSpec 111} (h : plan? = some s) (bound : s.cert.guards = observedGuards)
    (swap : Bool) (n : Stock) : s.Accept (prices swap n) := by
  obtain ⟨hp,hr,hl,hk⟩ := PassSpec.issue_source _ _ _ _ _ _ _ samples h
  constructor
  · rw [hp,hr,hl]
    exact (twinWords.2 swap n).trans (congrArg some hk)
  · rw [bound]; exact twinGuards swap n

end ChanLab.Fin.SectorDescent.Twins
