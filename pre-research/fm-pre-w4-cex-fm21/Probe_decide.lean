import Chan.Proofs.CanonicalTowerHistory
import Chan.Proofs.CutChainBasics

namespace Chan.Proofs.LevelTowerBasics

open Chan.Defs.Alt Chan.Defs.Level
open Chan.Proofs.CanonicalTower Chan.Proofs.CutChainBasics

universe u
variable {P : Type u} [LinearOrder P]

/-- 实现出的正深度层，其相邻块起笔交替，当且仅当该层每个非末块覆盖奇数个底层段。 -/
theorem realized_stage_alternates_iff_odd_nonlast
    {r : BlockRule.{u}} {base : AltSeq P} (t : LevelTower r .firstSegment base)
    {levels : List (Stage P × List Nat)} {top upper : Stage P}
    {k : Nat} {row : List Nat}
    (hreal : t.stages? = some (levels, top))
    (hstage : (levels.map Prod.fst ++ [top])[k+1]? = some upper)
    (hrow : t.cuts[k]? = some row) :
    upper.items.IsChain (fun a b => a.dir ≠ b.dir) ↔
      ∀ block ∈ (row.zip row.tail).dropLast, (block.2 - block.1) % 2 = 1 := by
  decide

/-- 合法塔在三段下界下满足各行之间的三倍覆盖，且首行每块至少跨三个底层段。 -/
theorem valid_tower_threefold_and_base_width
    {r : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LevelTower r dir base) (hvalid : ValidDecomp t = true) (hmin : MinThree r) :
    ThreeFold t.partition ∧
      ∀ first ∈ t.partition.rows.take 1, ∀ b ∈ blocksOf first, b.1 + 3 ≤ b.2 := by
  decide

/-- 对任意已实现层的块，在原始坐标中直接粗化其底层切片，得到与逐层粗化完全相同的段。 -/
theorem stage_segment_eq_direct_coarsen
    {r : BlockRule.{u}} {base : AltSeq P} (t : LevelTower r .firstSegment base)
    {levels : List (Stage P × List Nat)} {top st : Stage P}
    (hreal : t.stages? = some (levels, top))
    (hst : st ∈ levels.map Prod.fst ++ [top])
    {i l h : Nat} {s : Seg P}
    (hseg : st.items[i]? = some s) (hleft : st.raw[i]? = some l)
    (hright : st.raw[i+1]? = some h) :
    BlockRule.coarsen base.items l h .firstSegment = some s := by
  decide

/-- 比较绝对深度 k+j 与重起深度 j 的评分；运行切点只依赖这个条件。 -/
def DepthShiftRank (r restart : BlockRule.{u}) (k : Nat) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (j : Nat) (xs : List (Seg A)) (past : List Nat)
    (i stop : Nat), restart.rank j xs past i stop = r.rank (k+j) xs past i stop

/-- 重起规则在局部深度 j 的评分和确认，与原规则在绝对深度 k+j 一致。 -/
def DepthShiftAgreement (r restart : BlockRule.{u}) (k : Nat) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (j : Nat) (xs : List (Seg A)) (past : List Nat)
    (i stop : Nat),
    restart.rank j xs past i stop = r.rank (k+j) xs past i stop ∧
    restart.confirmed j xs past i stop = r.confirmed (k+j) xs past i stop

/-- 在已实现的第 k 层用匹配的规则从深度零重起，保留原始坐标，其唯一运行切点表正是原规范塔的后缀。 -/
theorem local_canonical_restart_cuts_iff
    {r restart : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LevelTower r dir base) (hc : IsLocalCanonical t = true)
    {k : Nat} {lower : List (Stage P × List Nat)} {st : Stage P}
    (hprefix : realize dir (Stage.bottom base) (t.cuts.take k) = some (lower,st))
    (hk : k ≤ t.cuts.length) (hshift : DepthShiftRank r restart k)
    (rows : List (List Nat)) :
    Run restart dir 0 st rows ↔ rows = t.cuts.drop k := by
  decide

end Chan.Proofs.LevelTowerBasics
