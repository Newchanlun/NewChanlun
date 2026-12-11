import Chan.Proofs.CenterBasics
namespace Chan.Exec

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center

universe u

section CenterExec

variable {P : Type u} [LinearOrder P]

/-- 中枢累加器：起点、成核首段方向、固定核、Z 段凸包与覆盖段数。逐段延伸时只更新凸包与段数，不保存覆盖段本身。 -/
structure CenterAcc (P : Type u) [LinearOrder P] where
  start : Nat
  dir : Dir
  core : Bar P
  zHull : Bar P
  len : Nat
  inside : zHull.contains core

/-- 吸收一段：计入段数；与成核首段同向时并入 Z 段凸包（与 `zSegs` 的筛选一致）。 -/
def CenterAcc.absorb (acc : CenterAcc P) (s : Seg P) : CenterAcc P :=
  if s.dir = acc.dir then
    ⟨acc.start, acc.dir, acc.core,
      ⟨min acc.zHull.lo s.range.lo, max acc.zHull.hi s.range.hi,
        le_trans (min_le_left _ _) (le_trans acc.zHull.ordered (le_max_left _ _))⟩,
      acc.len + 1,
      ⟨le_trans (min_le_left _ _) acc.inside.1, le_trans acc.inside.2 (le_max_left _ _)⟩⟩
  else ⟨acc.start, acc.dir, acc.core, acc.zHull, acc.len + 1, acc.inside⟩

/-- 从中枢对象建累加器（同输入版本的入口）。 -/
def CenterAcc.ofCenter (z : Center P) : CenterAcc P :=
  z.cover.foldl CenterAcc.absorb ⟨z.start, z.a.dir, z.core, z.core, 0, ⟨le_refl _, le_refl _⟩⟩

/-- 从段列位置 `i` 起三段成核。 -/
def CenterAcc.seed? (xs : List (Seg P)) (i : Nat) : Option (CenterAcc P) :=
  match xs[i]?, xs[i+1]?, xs[i+2]? with
  | some a, some b, some c =>
    if k : (seedBounds a b c).1 ≤ (seedBounds a b c).2 then
      some ([a, b, c].foldl CenterAcc.absorb
        ⟨i, a.dir, ⟨_, _, k⟩, ⟨_, _, k⟩, 0, ⟨le_refl _, le_refl _⟩⟩)
    else none
  | _, _, _ => none

/-- 延伸一段：须与固定核相交。 -/
def CenterAcc.extend? (acc : CenterAcc P) (s : Seg P) : Option (CenterAcc P) :=
  if overlaps acc.core s.range then some (acc.absorb s) else none

/-- 覆盖范围的右开边界。 -/
def CenterAcc.stop (acc : CenterAcc P) : Nat := acc.start + acc.len

/-- 执行读数：核与 Z 段凸包。 -/
def CenterAcc.zZone (acc : CenterAcc P) : CoreHull P := ⟨acc.core, acc.zHull, acc.inside⟩

/-- 按窗口 `[i, j)` 逐段累加；越界或不足三段不成。 -/
def CenterAcc.ofWindow? (xs : List (Seg P)) (i j : Nat) : Option (CenterAcc P) :=
  if xs.length < j ∨ j < i + 3 then none
  else (xs.extract (i + 3) j).foldl (fun acc? s => acc?.bind (·.extend? s)) (CenterAcc.seed? xs i)

/-- 执行版纯几何定位：只读起点、终点、核，在两个候选位置上判定。 -/
def CenterAcc.shapeAt (acc : CenterAcc P) (d : Dir) (xs : List (Seg P)) (k : Nat) : Bool :=
  match xs[k]?, xs[k+1]? with
  | some leave, some back =>
    match d with
    | .up => (k + 1 == acc.stop || (k == acc.stop && decide (strictAbove leave.range acc.core.hi))) &&
        decide (acc.core.hi < leave.range.hi ∧ back.dir = .down ∧ strictAbove back.range acc.core.hi)
    | .down => (k + 1 == acc.stop || (k == acc.stop && decide (strictBelow leave.range acc.core.lo))) &&
        decide (leave.range.lo < acc.core.lo ∧ back.dir = .up ∧ strictBelow back.range acc.core.lo)
  | _, _ => false

/-- 执行版第三类事件，按时序门参数化：门为 `start + gate ≤ k`，再取两个候选位置中最早成立者。
`gate = 3` 对应主干 `Center.thirdAt`；FM-25b（#2758）若取候选 2a（`thirdAtEarly`，门为 `start + 2`），
执行版只换门参数。 -/
def CenterAcc.thirdAtGate (gate : Nat) (acc : CenterAcc P) (d : Dir) (xs : List (Seg P)) (k : Nat) : Bool :=
  decide (acc.start + gate ≤ k) &&
    (if acc.shapeAt d xs (acc.stop - 1) then k == acc.stop - 1
     else k == acc.stop && acc.shapeAt d xs acc.stop)

/-- 主干门槛（`gate = 3`）。 -/
def CenterAcc.thirdAt (acc : CenterAcc P) (d : Dir) (xs : List (Seg P)) (k : Nat) : Bool :=
  acc.thirdAtGate 3 d xs k

/-- 同输入的执行版 `zZone`。 -/
def execZZone (z : Center P) : CoreHull P := (CenterAcc.ofCenter z).zZone

/-- 同输入的执行版第三类事件（按门参数化）：先核覆盖段与段列一致，再走累加器。 -/
def execThirdAtGate (gate : Nat) (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat) : Bool :=
  decide (xs.extract z.start z.stop = z.cover) && (CenterAcc.ofCenter z).thirdAtGate gate d xs k

/-- 同输入的执行版 `thirdAt`。 -/
def execThirdAt (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat) : Bool := execThirdAtGate 3 z d xs k

/-- [U] 同输入同输出（`zZone`）：对任意中枢，执行读数等于 `Chan.Defs.Center.zZone`。 -/
theorem execZZone_eq (z : Center P) : execZZone z = z.zZone := by
  have key : ∀ (l : List (Seg P)) (acc : CenterAcc P),
      (l.foldl CenterAcc.absorb acc).zZone =
        (l.filter (fun s => decide (s.dir = acc.dir))).foldl (fun y s => ⟨y.core,
          ⟨min y.hull.lo s.range.lo, max y.hull.hi s.range.hi,
            le_trans (min_le_left _ _) (le_trans y.hull.ordered (le_max_left _ _))⟩,
          le_trans (min_le_left _ _) y.inside.1, le_trans y.inside.2 (le_max_left _ _)⟩) acc.zZone := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons s l ih =>
      intro acc
      have hdir : (acc.absorb s).dir = acc.dir := by
        unfold CenterAcc.absorb; split <;> rfl
      by_cases hs : s.dir = acc.dir
      · rw [List.foldl_cons, ih, hdir, List.filter_cons_of_pos (by simpa using hs), List.foldl_cons]
        congr 1
        simp [CenterAcc.absorb, hs, CenterAcc.zZone]
      · rw [List.foldl_cons, ih, hdir, List.filter_cons_of_neg (by simpa using hs)]
        congr 1
        simp [CenterAcc.absorb, hs, CenterAcc.zZone]
  unfold execZZone CenterAcc.ofCenter
  rw [key]
  rfl

end CenterExec
end Chan.Exec
