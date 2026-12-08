from pathlib import Path
p=Path(__file__).with_name('Fm21Stmts.lean')
s=p.read_text()
mark='end Chan.Proofs.LevelTowerBasics'
s=s.replace(mark, '''/-- 重起规则在局部深度 j 的评分和确认，与原规则在绝对深度 k+j 一致。 -/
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
    (hk : k ≤ t.cuts.length) (hshift : DepthShiftAgreement r restart k)
    (rows : List (List Nat)) :
    Run restart dir 0 st rows ↔ rows = t.cuts.drop k := by
  sorry

''' + mark)
p.write_text(s)
