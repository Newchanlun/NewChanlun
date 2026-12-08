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
  sorry

/-- 合法塔在三段下界下满足各行之间的三倍覆盖，且首行每块至少跨三个底层段。 -/
theorem valid_tower_threefold_and_base_width
    {r : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LevelTower r dir base) (hvalid : ValidDecomp t = true) (hmin : MinThree r) :
    ThreeFold t.partition ∧
      ∀ first ∈ t.partition.rows.take 1, ∀ b ∈ blocksOf first, b.1 + 3 ≤ b.2 := by
  sorry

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
  sorry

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
  sorry


/-- 已实现层的块按原始坐标衔接，无须先构造分解账本。 -/
theorem realized_stage_seam
    {r : BlockRule.{u}} {base : AltSeq P} (t : LevelTower r .firstSegment base)
    {levels : List (Stage P × List Nat)} {top upper : Stage P} {k i : Nat}
    (hr : t.stages? = some (levels, top))
    (hs : (levels.map Prod.fst ++ [top])[k+1]? = some upper)
    (hi : i+1 < upper.items.length) :
    t.closingDir? (k+1) i = (upper.items[i+1]?).map (fun s => s.dir.flip) := by
  sorry

/-- 在当前快照的第 k 个切点行读取原始切点 j 是否存在；该行不存在时返回假。 -/
def cutPresent {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    {baseOf : List P → AltSeq P} (snap : (h : List P) → LevelTower r dir (baseOf h))
    (k j : Nat) (h : List P) : Bool :=
  ((snap h).cuts[k]?).any (fun row => row.contains j)

/-- 对同一座塔快照中的同一原始切点，若高层已出现且在所有有限延拓中保持存在，低层也如此。这里的确认是切点存在读数的稳定性，不是 BlockRule.confirmed 的评分接口标志。 -/
theorem confirmed_present_cut_descends {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    {baseOf : List P → AltSeq P} (snap : (h : List P) → LevelTower r dir (baseOf h))
    {lo hi j : Nat} (hle : lo ≤ hi) (h : List P)
    (hpos : cutPresent snap hi j h = true)
    (hstable : Chan.Defs.Path.Confirmed (cutPresent snap hi j) h) :
    cutPresent snap lo j h = true ∧ Chan.Defs.Path.Confirmed (cutPresent snap lo j) h := by
  sorry

/-- 锁定父块后，任一下层中恰有一个包含于父块且与之共享右边界的块。 -/
theorem parent_has_unique_rightmost_descendant {n : Nat} (part : NestedCuts n)
    {i k : Nat} {low high : CutChain n} (hlt : i < k)
    (hl : part.rows[i]? = some low) (hh : part.rows[k]? = some high)
    {b : Nat × Nat} (hb : b ∈ blocksOf high) :
    ∃! c : Nat × Nat, c ∈ blocksOf low ∧ b.1 ≤ c.1 ∧ c.2 = b.2 := by
  sorry

/-- 在固定的锚零塔语义中，空塔规范当且仅当同一输入没有非空合法塔。 -/
theorem empty_canonical_iff_all_valid_empty
    (r : BlockRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P) :
    IsLocalCanonical (emptyTower r dir base) = true ↔
      ∀ t : LevelTower r dir base, ValidDecomp t = true → t.cuts = [] := by
  sorry

end Chan.Proofs.LevelTowerBasics
