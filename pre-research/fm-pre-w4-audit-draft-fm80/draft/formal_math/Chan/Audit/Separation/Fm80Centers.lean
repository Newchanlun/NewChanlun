module

public import Chan.Defs.Base.Instance
public import Chan.Defs.Level.Canonical
public import Chan.Defs.Level.CarryNine

/-! # FM-80：中枢外缘与上级 Z 段筛选 -/

@[expose] public section

namespace Chan.Audit.Separation.Fm80Centers

open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order

def base (ps : List Int) : AltSeq Int :=
  ((klineOverlapBase (P := Int) ⟨.up⟩).build (ps.map fun p => ⟨p, p, le_rfl⟩)).seq

def zones := (base [0, 10, 2, 8, -10, -6, -8, -6]).items

def zonePair? := do
  let z ← Center.window? zones 0 4
  let next ← Center.window? zones 4 7
  return (z, next)

/-- 附录第 1 项：所给两枢按全包络分类是向下扩展，按 Z 段包络是向下趋势延续。
这两个读数没有决定其他两枢采用哪一种外缘。 -/
theorem fullHullVsZ :
    zonePair?.map (fun (z, next) => (relPos z.zone next.zone, relPos z.zZone next.zZone)) =
      some (.expansionDown, .separatedDown) := by
  decide +kernel


def gapSeg (d : Dir) (lo hi : Int) (i : Nat) (h : lo ≤ hi := by decide) : Seg Int :=
  let r : Bar Int := ⟨lo, hi, h⟩
  match d with
  | .up => Seg.ofBounds d r ⟨i, i, le_rfl⟩ lo hi ⟨le_rfl, h⟩ ⟨h, le_rfl⟩
  | .down => Seg.ofBounds d r ⟨i, i, le_rfl⟩ hi lo ⟨h, le_rfl⟩ ⟨le_rfl, h⟩

def gapBase : AltSeq Int :=
  ⟨[gapSeg .up 10 20 0, gapSeg .down 10 20 1, gapSeg .up 10 20 2, gapSeg .down 0 20 3,
    gapSeg .up 0 5 4, gapSeg .down 0 5 5, gapSeg .up 0 5 6, gapSeg .down 0 20 7,
    gapSeg .up 10 15 8, gapSeg .down 10 15 9, gapSeg .up 10 15 10, gapSeg .down 30 35 11],
   by decide⟩

def gapRow : CutChain gapBase.items.length := ⟨[0, 4, 8, 11], by decide, by decide, by decide⟩

def gapTower : LevelTower (carryNineRule.{0} CarryNineParams.default) .firstSegment gapBase :=
  ⟨⟨[gapRow], by decide⟩, by decide, by decide⟩

def upperGapCenter? := do
  let (_, upper) ← gapTower.stages?
  Center.window? upper.items 0 3

/-- 附录第 2 项：指定合法塔的上层三段都向上，因此方向法取三段；从成核首段
起每隔一段的奇偶法只取首尾两段。底层段表允许成块边界跳空。 -/
theorem directionVsParity :
    ValidDecomp gapTower = true ∧
    upperGapCenter?.map (fun z => z.cover.map Seg.dir) = some [.up, .up, .up] ∧
    upperGapCenter?.map (fun z => (
      z.zSegs.map (fun s => s.source.first),
      z.cover.zipIdx.filterMap (fun (s, i) => if i % 2 == 0 then some s.source.first else none))) =
      some ([0, 4, 8], [0, 8]) := by
  decide +kernel

end Chan.Audit.Separation.Fm80Centers
