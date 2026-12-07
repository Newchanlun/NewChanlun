import Chan.Defs.Signal.Points
import Chan.Proofs.DirectionReadersDefs
import Chan.Audit.Literal.DynamicsAndAudit
open Chan.Defs Chan.Defs.Signal Chan.Defs.Alt
universe u
/-- 没有该层一类点时，现行这一路二类函数必然无结果。 -/
example {P : Type} [LinearOrder P] (d : Decomposition P) (j : StrengthJudge P)
    (side : Dir) (cut : Nat) (h : firstPoint d j side (cut-2) = false) :
    secondStrength? d j side cut = none := by simp [secondStrength?, h]
/-- 保持规则、段表、切点、价格和整个账本原封不动，直接构造的正深度分解可取任意收笔读取器。 -/
example {P : Type u} [LinearOrder P] (d : Decomposition P) (h : d.depth ≠ 0)
    (r : Nat → Option Dir) :
    ∃ e : Decomposition P, e.rule = d.rule ∧ e.depth = d.depth ∧ e.steps = d.steps ∧
      e.marks = d.marks ∧ e.closingDir? = r := by
  exact ⟨{ d with closingDir? := r, closingAtBase := fun h0 => False.elim (h h0) },
    rfl,rfl,rfl,rfl,rfl⟩

set_option pp.universes true in
#check @Chan.Defs.Signal.secondStrength?
set_option pp.universes true in
#check @Chan.Defs.Signal.firstPoint
set_option pp.universes true in
#check @Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq

/-- 裸记录和“零改写则无最深层”的注释并不等价。 -/
example : ∃ r : Chan.Defs.Path.RevisionCount, r.rewritten = 0 ∧ r.deepest.isSome = true :=
  ⟨⟨0, some 1⟩, rfl, rfl⟩

open Chan.Defs.Level in
/-- 未使用有法则的入口，调用者可以给不合规的偏好。 -/
example {P : Type u} [LinearOrder P] {r : BlockRule} {dir : CoarseDirPolicy}
    {base : AltSeq P} (t : LevelTower r dir base) :
    ¬ IsGlobalCanonical (fun _ _ => True) t := by
  intro h
  exact h.2 t h.1 trivial

/-- 自由观测标签即可造出该项字面分离，无需任何行情。 -/
example : Chan.Audit.Literal.b16_exAnteAndExPostSeparated :=
  ⟨⟨true, false, false⟩, rfl, rfl, rfl⟩
