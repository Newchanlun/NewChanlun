module

public import Chan.Defs.Level.Canonical
public import Chan.Proofs.Fm10bExpandBranch

/-! # FM-80：上级段表上的旧扩展扫描器 -/

@[expose] public section

namespace Chan.Audit.Separation.Fm80UpperScan

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.Fm10bExpandBranch

def outerPrices : List Int := [0, 1, 0, 3, 2, 0, 1, 3, 2, 3, 2]

def edges : List (Int × Int) := outerPrices.zip outerPrices.tail

def dirOf (p : Int × Int) : Dir := if p.1 < p.2 then .up else .down

def evenBlock (i : Nat) (p : Int × Int) : Bool :=
  edges[i+1]?.any (fun q => decide (dirOf p = dirOf q))

/-- 用底层段表复现既有反例各价格区间的十倍缩放。相邻同起笔方向处取四段块，
首段和后续三段之间留缺口，使含前导段的四段块按三段成核档合法。 -/
def block (p : Int × Int) (even : Bool) : List (Dir × Int × Int) :=
  let lo := 10 * min p.1 p.2
  let hi := 10 * max p.1 p.2
  match dirOf p, even with
  | .up, false => [(.up, lo, hi), (.down, lo, hi), (.up, lo, hi)]
  | .down, false => [(.down, lo, hi), (.up, lo, hi), (.down, lo, hi)]
  | .up, true => [(.up, lo, lo+1), (.down, lo+2, hi), (.up, lo+2, hi), (.down, lo+2, hi)]
  | .down, true => [(.down, hi-1, hi), (.up, lo, hi-2), (.down, lo, hi-2), (.up, lo, hi-2)]

def blocks := edges.zipIdx.map fun (p, i) => block p (evenBlock i p)

def lower : AltSeq Int :=
  ⟨blocks.flatten.zipIdx.map (fun ((d, lo, hi), i) => mkSegI d lo hi i), by decide⟩

def rule : BlockRule.{0} := carryNineRule { CarryNineParams.default with timing := .seeded }

def cutsFrom : Nat → List Nat → List Nat
  | n, [] => [n]
  | n, k :: ks => n :: cutsFrom (n + k) ks

def row : CutChain lower.items.length := ⟨cutsFrom 0 (blocks.map List.length),
  by decide, by decide, by decide⟩

def tower : LevelTower rule .firstSegment lower := ⟨⟨[row], by decide⟩, by decide, by decide⟩

def upper? : Option (List (Seg Int)) := tower.stages?.map fun p => p.2.items

/-- 附录第 3 项：在指定上层段表上，S0 用扩展分支在两个准许位置之外命中；
主干正式第三类事件在同一位置为假，现行块尾扫描也没有命中。 -/
theorem oldScannerOutsideCandidates :
    ValidDecomp tower = true ∧
    (upper?.bind fun xs =>
      (scanHitS0? xs 0 false).map fun hit =>
        (hit.k, hit.z.stop, hit.branch, hit.z.thirdAt hit.side xs hit.k)) =
      some (6, 3, .viaExpand, false) ∧
    (upper?.map fun xs => firstBreakOrExpand? xs 0 false) = some none := by
  decide +kernel

end Chan.Audit.Separation.Fm80UpperScan
