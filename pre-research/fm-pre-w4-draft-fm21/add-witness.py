from pathlib import Path
p=Path(__file__).with_name('Fm21Witnesses.lean')
s=p.read_text()
mark='end ChanTest.LevelTowerWitnesses'
s=s.replace(mark, '''def shiftedBaseTower : LevelTower (sameLevelRule 0 noCapRule) policy alternating9 :=
  History.mkOneRowTower (sameLevelRule 0 noCapRule) policy alternating9
    ⟨[0,3,6,9], by decide, by decide, by decide +kernel⟩ (by decide) (by decide +kernel)

private def restartFirstEnds {r : BlockRule.{0}} {b : AltSeq Nat}
    (t : LevelTower r policy b) (k : Nat) : Option (List (Nat × Nat)) :=
  t.stages?.map (fun (_,top) => r.ends k top.items [] 0)

/-- SameLevel 0 的塔顶在绝对深度 1 停止；固定同一规则重置深度 0 后却会继续成块。 -/
theorem samelevel_unshifted_restart_changes_cuts :
    IsLocalCanonical shiftedBaseTower = true ∧ shiftedBaseTower.cuts = [[0,3,6,9]] ∧
    restartFirstEnds shiftedBaseTower 1 = some [] ∧
    restartFirstEnds shiftedBaseTower 0 = some [(3,0)] :=
  by decide +kernel

''' + mark)
p.write_text(s)
