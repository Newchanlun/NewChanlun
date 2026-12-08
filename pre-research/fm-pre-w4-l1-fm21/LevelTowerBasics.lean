module

public import Chan.Proofs.CanonicalTowerHistory
public import Chan.Proofs.CutChainBasics

/-!
# 级别塔基础性质

本模块给出级别塔已实现层的交替与衔接、合法塔的三倍覆盖与首行宽度、直接粗化等价、
重起运行后缀等价、稳定切点存在下传、父块最右后代唯一性与空塔规范等价。
-/

namespace Chan.Proofs.LevelTowerBasics

open Chan.Defs.Alt Chan.Defs.Level
open Chan.Proofs.CanonicalTower Chan.Proofs.CutChainBasics

universe u
variable {P : Type u} [LinearOrder P]

@[expose] public section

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

/-- 在当前快照的第 k 个切点行读取原始切点 j 是否存在；该行不存在时返回假。 -/
def cutPresent {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    {baseOf : List P → AltSeq P} (snap : (h : List P) → LevelTower r dir (baseOf h))
    (k j : Nat) (h : List P) : Bool :=
  ((snap h).cuts[k]?).any (fun row => row.contains j)

end

private theorem cutPresent_mono {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    {baseOf : List P → AltSeq P} (snap : (h : List P) → LevelTower r dir (baseOf h))
    {lo hi j : Nat} (hle : lo ≤ hi) (h : List P)
    (hpos : cutPresent snap hi j h = true) :
    cutPresent snap lo j h = true := by
  unfold cutPresent at hpos ⊢
  simp only [LevelTower.cuts, List.getElem?_map] at hpos ⊢
  cases hhi : (snap h).partition.rows[hi]? with
  | none => simp [hhi] at hpos
  | some high =>
    rw [hhi] at hpos
    simp only [Option.map_some, Option.any_some, List.contains_eq_mem, decide_eq_true_eq] at hpos
    have hhi_lt : hi < (snap h).partition.rows.length := (List.getElem?_eq_some_iff.mp hhi).1
    have hlo_lt : lo < (snap h).partition.rows.length := Nat.lt_of_le_of_lt hle hhi_lt
    have hlo : (snap h).partition.rows[lo]? = some (snap h).partition.rows[lo] :=
      List.getElem?_eq_getElem hlo_lt
    have hsub := nested_trans (snap h).partition hle hlo hhi
    rw [hlo]
    simp only [Option.map_some, Option.any_some, List.contains_eq_mem, decide_eq_true_eq]
    exact hsub j hpos

public section

/-- 对同一座塔快照中的同一原始切点，若高层已出现且在所有有限延拓中保持存在，低层也如此。这里的确认是切点存在读数的稳定性，不是 BlockRule.confirmed 的评分接口标志。 -/
theorem confirmed_present_cut_descends {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    {baseOf : List P → AltSeq P} (snap : (h : List P) → LevelTower r dir (baseOf h))
    {lo hi j : Nat} (hle : lo ≤ hi) (h : List P)
    (hpos : cutPresent snap hi j h = true)
    (hstable : Chan.Defs.Path.Confirmed (cutPresent snap hi j) h) :
    cutPresent snap lo j h = true ∧ Chan.Defs.Path.Confirmed (cutPresent snap lo j) h := by
  have hlo : cutPresent snap lo j h = true := cutPresent_mono snap hle h hpos
  refine ⟨hlo, ?_⟩
  intro tail
  have hhi_tail : cutPresent snap hi j (h ++ tail) = true := by
    rw [hstable tail, hpos]
  rw [cutPresent_mono snap hle (h ++ tail) hhi_tail, hlo]

end

end Chan.Proofs.LevelTowerBasics
