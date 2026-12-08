module

public import Chan.Defs.Base.Instance
public import Chan.Defs.Level.Canonical
public import Chan.Defs.Level.CarryNine

/-! # FM-80：固定分解下的成核与扩展途径 -/

@[expose] public section

namespace Chan.Audit.Math.Fm80FixedExpansion

open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order

def feed (ps : List Int) : AltSeq Int :=
  ((klineOverlapBase (P := Int) ⟨.up⟩).build (ps.map fun p => ⟨p, p, le_rfl⟩)).seq

def upCore {r : BlockRule.{0}} {s : AltSeq Int} (t : LevelTower r .firstSegment s) : Bool :=
  t.stages?.any fun (_, top) => (firstSeedFrom top.items 0).isSome

/-- 在原始段表的一个窗口中，沿前枢的首个正式离开位置找后续首核，再查 Z 段波动扩展；
这里不施加块语言的九段封顶。 -/
def waveWindow (xs : List (Seg Int)) (l r : Nat) : Bool :=
  let ys := xs.take r
  (firstSeedFrom ys l).any fun i =>
    (List.range (r - i)).any fun e =>
      (Center.window? ys i (i + 3 + e)).any fun z =>
        ((z.departureIndex? .up ys <|> z.departureIndex? .down ys).bind
          (fun k => firstSeedFrom ys (k + 1))).any fun j =>
            (Center.window? ys j r).any (expandsWith z)

def waveExpansion (xs : List (Seg Int)) : Bool :=
  (List.range xs.length).any fun l =>
    (List.range (xs.length + 1)).any (waveWindow xs l)

def nineFeed := feed [0, 1, 0, 1, 0, 1, 0, 1, 0, 1]
def sevenFeed := feed [0, 3, 2, 3, 0, 1, 0, 1]

def sevenZPair? : Option (Center Int × Center Int) := do
  let a ← Center.window? sevenFeed.items 0 4
  let b ← Center.window? sevenFeed.items 4 7
  return (a, b)

def seeded : BlockRule.{0} := carryNineRule { CarryNineParams.default with timing := .seeded }
def ordinary : BlockRule.{0} := carryNineRule CarryNineParams.default

def nineTower : LevelTower seeded .firstSegment nineFeed :=
  ⟨⟨[⟨[0, 3, 6, 9], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩

def sevenTower : LevelTower ordinary .firstSegment sevenFeed :=
  ⟨⟨[⟨[0, 7], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩

/-- 附录第 4 项：固定九段三分时上层成核，原段表没有离开后两枢扩展；
固定七段整块时原段表命中两枢扩展，实际粗化只得一个上层段，不能成核。
第二条的扩展不作为第一条的必要条件；两条均不另外重分。 -/
theorem fixedWindowsSeparate :
    ValidDecomp nineTower = true ∧ upCore nineTower = true ∧
    waveExpansion nineFeed.items = false ∧
    ValidDecomp sevenTower = true ∧ upCore sevenTower = false ∧
    waveWindow sevenFeed.items 0 7 = true ∧ waveExpansion sevenFeed.items = true ∧
    earlyTimingPullback sevenFeed.items 0 7 = true ∧
    (sevenZPair?.map fun (a, b) => decide (overlaps a.zZone.hull b.zZone.hull)) = some true := by
  decide +kernel

/-- 附录第 4 项：在上面明确的两侧读法下，固定分解的普遍双条件由九段见证否证。 -/
theorem refuteFixedCutEquivalence :
    ¬ ∀ (r : BlockRule.{0}) (s : AltSeq Int) (t : LevelTower r .firstSegment s),
      ValidDecomp t = true → (upCore t = true ↔ waveExpansion s.items = true) := by
  intro h
  have hbad := (h seeded nineFeed nineTower (by decide +kernel)).mp (by decide +kernel)
  exact (by decide +kernel : waveExpansion nineFeed.items ≠ true) hbad

end Chan.Audit.Math.Fm80FixedExpansion
