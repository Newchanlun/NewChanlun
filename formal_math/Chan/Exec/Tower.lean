module

public import Chan.Proofs.CanonicalTowerBase

/-!
# 规范塔的可执行切点表（#2756）

直接对照主干 `Walk` 与 `Run`。行走燃料由严格右移保证充足；层深燃料由合法块
至少三段保证充足。无此规则前提时只给诊断结果，不从可解码性推出规范性。
-/

@[expose] public section

namespace Chan.Exec

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower

universe u
variable {P : Type u} [LinearOrder P]

/-- 沿唯一占优块尾前进；`past` 为逆序切点历史。 -/
def ruleWalk (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) : Nat → List Nat → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, past, i =>
    match winners r k xs past i with
    | [j] => j :: ruleWalk r k xs fuel (i :: past) j
    | _ => []

/-- 局部行从零起步，用所在阶段的边界表回到底层段坐标。 -/
def execTowerFrom (r : BlockRule.{u}) (dir : CoarseDirPolicy) :
    Nat → Nat → Stage P → List (List Nat)
  | 0, _, _ => []
  | fuel + 1, k, s =>
    match ruleWalk r k s.items (s.items.length + 1) [] 0 with
    | [] => []
    | j :: js =>
      let raw := (0 :: j :: js).map (fun i => s.raw[i]?.getD 0)
      match s.ascend dir raw with
      | none => []
      | some (_, up) => raw :: execTowerFrom r dir fuel (k + 1) up

/-- 每行均为底层段边界，不是原 K 线的下标。 -/
def execTower (r : BlockRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P) : List (List Nat) :=
  execTowerFrom r dir (base.items.length + 1) 0 (Stage.bottom base)

private theorem walkEq (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P))
    {past : List Nat} {i : Nat} {tail : List Nat} (w : Walk r k xs past i tail)
    (fuel : Nat) (enough : xs.length - i < fuel) :
    ruleWalk r k xs fuel past i = tail := by
  induction w generalizing fuel with
  | stop he => cases fuel <;> simp [ruleWalk, winners, he]
  | @step p i j js hw _ ih =>
    obtain ⟨_, hm⟩ := winner_mem r k xs hw
    obtain ⟨hij, hjlen, _⟩ := mem_ends r k xs hm
    cases fuel with
    | zero => omega
    | succ f =>
      rw [ruleWalk, hw]
      exact congrArg (j :: ·) (ih f (by omega))

private theorem towerRun {r : BlockRule.{u}} {dir : CoarseDirPolicy} {n : Nat}
    (hd : DeterministicRule r) (hm : MinThree r) (fuel k : Nat)
    (s : Stage P) (g : Good n s) (enough : s.items.length < fuel) :
    Run r dir k s (execTowerFrom r dir fuel k s) := by
  induction fuel generalizing k s with
  | zero => omega
  | succ f ih =>
    obtain ⟨tail, w⟩ := walk_exists r k s.items hd [] 0
    rw [execTowerFrom, walkEq r k s.items w (s.items.length + 1) (by omega)]
    cases tail with
    | nil =>
      cases w with
      | stop he => exact .top he
    | cons j js =>
      obtain ⟨row, up, _, _, asc, good, _, len⟩ := lift_row r k dir g w
      have sz := walk_size r k s.items w (hm k s.items) (Nat.zero_le _)
      have smaller : up.items.length < s.items.length := by
        rw [len]; simp at sz ⊢; omega
      have raw := (ascend_info s row.marks (0 :: j :: js) up asc).2
      simp only [← raw, asc]
      exact .next asc (blocks_of_walk r k s.items w) (ih (k + 1) up good (by omega))

/-- 任一同基底、同规则、同方向的局部规范塔，其切点恰是执行结果。 -/
theorem towerCuts {r : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
    (hd : DeterministicRule r) (hm : MinThree r) (t : LevelTower r dir base)
    (can : IsLocalCanonical t = true) : execTower r dir base = t.cuts := by
  have g : Good base.items.length (Stage.bottom base) := by
    constructor <;> simp [Stage.bottom, List.pairwise_lt_range]; omega
  exact run_unique r (towerRun hd hm _ 0 _ g (by simp [Stage.bottom]))
    (run_of_localCanonical t can)

/-- 对任意底层交替段列，执行器给出一座合法且局部规范的塔的全部切点。 -/
theorem execTower_eq_localCanonical (r : BlockRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P)
    (hd : DeterministicRule r) (hm : MinThree r) :
    ∃ t : LocalCanonicalDecomp r dir base, t.val.cuts = execTower r dir base := by
  obtain ⟨t, _⟩ := localCanonical_exists_unique (base := base) (dir := dir) hd (hm (A := P))
  exact ⟨t, (towerCuts hd hm t.val t.property.2).symm⟩

/-- 只从通过检查的非空、严格递增且有界的边界表恢复切点链。 -/
def chain? (n : Nat) (marks : List Nat) : Option (CutChain n) :=
  if h : marks ≠ [] ∧ marks.IsChain (· < ·) ∧ ∀ i ∈ marks, i ≤ n then
    some ⟨marks, h.1, h.2.1, h.2.2⟩
  else none

theorem chainRound {n : Nat} (r : CutChain n) : chain? n r.marks = some r := by
  unfold chain?
  rw [dite_eq_left ⟨r.nonempty, r.increasing, r.bounded⟩]

theorem rowsRound {n : Nat} (rows : List (CutChain n)) :
    (rows.map CutChain.marks).mapM (chain? n) = some rows := by
  induction rows with
  | nil => rfl
  | cons r l ih => simp only [List.map_cons, List.mapM_cons, chainRound, ih]; rfl

/-- 解码要求嵌套、零锚且可实现；合法和局部规范另由规则合同保证。 -/
def tryTower (r : BlockRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P)
    (cuts : List (List Nat)) : Option (LevelTower r dir base) := do
  let rows ← cuts.mapM (chain? base.items.length)
  if n : ∀ p ∈ rows.zip rows.tail, ∀ j ∈ p.2.marks, j ∈ p.1.marks then
    if a : ∀ row ∈ rows, row.anchoredZero then
      if e : (realize dir (Stage.bottom base) (rows.map CutChain.marks)).isSome = true then
        some ⟨⟨rows, n⟩, a, e⟩
      else none
    else none
  else none

theorem towerRound (r : BlockRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P)
    (t : LevelTower r dir base) : tryTower r dir base t.cuts = some t := by
  rcases t with ⟨⟨rows, n⟩, a, h⟩
  simp only [tryTower, LevelTower.cuts, rowsRound, bind, Option.bind]
  rw [dite_eq_left n, dite_eq_left a, dite_eq_left h]

end Chan.Exec
