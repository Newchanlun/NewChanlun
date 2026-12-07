import Fm15AStmts
open Chan.Defs.Alt Chan.Proofs.CutChainBasics

namespace FM15Witness
macro "marks!" xs:term : term => `(⟨$xs, by decide, by decide, by decide⟩)

def a : CutChain 5 := marks! [1,2,4,5]
def b : CutChain 5 := marks! [1,4,5]
def c : CutChain 5 := marks! [1,5]
def t : NestedCuts 5 := ⟨[a,b,c], by decide⟩
def localRow : CutChain 6 := marks! [1,3]
def localTower : NestedCuts 6 := ⟨[localRow], by decide⟩
example : (MultiAddress localTower 0)[0]? = some none ∧
    (MultiAddress localTower 1)[0]? = some (some 0) ∧
    (MultiAddress localTower 3)[0]? = some none ∧
    (MultiAddress localTower 5)[0]? = some none := by decide

example : blocksOf a = [(1,2),(2,4),(4,5)] ∧
    (blocksOf a)[1]? = some (2,4) ∧ 2 ≤ 3 ∧ 3 < 4 := by decide
example : a.marks.head? = some 1 ∧ a.marks.getLast? = some 5 := by decide
example : t.rows[0]? = some a ∧ t.rows[2]? = some c ∧
    (2,4) ∈ blocksOf a ∧ (1,5) ∈ blocksOf c ∧ 0 ≤ 2 := by decide
example : Laminar (allBlocks t) := by decide
example : MultiAddress t 0 = [none,none,none] ∧
    MultiAddress t 1 = [some 0,some 0,some 0] ∧
    MultiAddress t 3 = [some 1,some 0,some 0] ∧
    MultiAddress t 4 = [some 2,some 1,some 0] ∧
    (MultiAddress t 1)[3]? = none ∧ (1 : Fin 5) ≤ 4 := by decide

def units : CutChain 9 := marks! (List.range 10)
def thirds : CutChain 9 := marks! [0,3,6,9]
def top : CutChain 9 := marks! [0,9]
def two : NestedCuts 9 := ⟨[units,thirds], by decide⟩
def three : NestedCuts 9 := ⟨[units,thirds,top], by decide⟩

local instance {n} (ct : NestedCuts n) : Decidable (ThreeFold ct) := by
  unfold ThreeFold
  infer_instance

example : ThreeFold two ∧ ThreeFold three ∧ three.rows[1]? = some thirds ∧
    three.rows[2]? = some top ∧ blocksOf top ≠ [] ∧
    3 * (blocksOf top).length = (blocksOf thirds).length ∧
    (blocksOf top).length * 3^2 = 9 := by decide

def unitRow : CutChain 1 := marks! [0,1]
def short : NestedCuts 1 := ⟨[unitRow], by decide⟩
example : ThreeFold short ∧ short.rows[0]? = some unitRow ∧
    blocksOf unitRow ≠ [] ∧ ¬ ((blocksOf unitRow).length ≤ 1 / 3^(0+1)) ∧
    ¬ (3^(0+1) ≤ 1) := by decide

def repeatedRow : NestedCuts 1 := ⟨[unitRow,unitRow], by decide⟩
example : ¬ ThreeFold repeatedRow ∧ Laminar (allBlocks repeatedRow) := by decide

def aa : CutChain 27 := marks! [0,3,6,9,12,15,18,21,24,27]
def bb : CutChain 27 := marks! [0,9,18,27]
def cc : CutChain 27 := marks! [0,27]
def deep : NestedCuts 27 := ⟨[aa,bb,cc], by decide⟩
example : ThreeFold deep ∧
    (∀ first ∈ deep.rows.take 1, ∀ b ∈ blocksOf first, b.1 + 3 ≤ b.2) ∧
    deep.rows[2]? = some cc ∧ blocksOf cc ≠ [] ∧
    (blocksOf cc).length = 27 / 3^(2+1) ∧ 3^(2+1) = 27 := by decide

end FM15Witness
