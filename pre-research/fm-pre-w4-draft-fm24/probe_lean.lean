import Chan.Defs.Level.TrendType
import Chan.Defs.Level.CarryNine
import Chan.Defs.Alt.Zigzag
import Chan.Audit.Math.LiteralRefutations

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level

#check @Chan.Audit.Math.LiteralRefutations.refute_b23_unconditionalHigherCenterWithoutLivenessLiteral
#print axioms Chan.Audit.Math.LiteralRefutations.refute_b23_unconditionalHigherCenterWithoutLivenessLiteral

def mkSeg (d : Dir) (lo hi : Nat) (h : lo ≤ hi) (i : Nat) : Seg Nat :=
  let en := match d with | .up => lo | .down => hi
  let ex := match d with | .up => hi | .down => lo
  Seg.ofBounds d ⟨lo, hi, h⟩ ⟨i, i + 1, Nat.le_succ i⟩ en ex
    (by cases d <;> simp [en, h])
    (by cases d <;> simp [ex, h])

def polyNat (ps : List Nat) : List (Seg Nat) :=
  (ps.zip ps.tail).zipIdx.map fun ((a, b), i) =>
    Seg.ofBounds (if a < b then .up else .down)
      ⟨min a b, max a b, le_trans (min_le_left a b) (le_max_left a b)⟩
      ⟨i, i + 1, Nat.le_succ i⟩ a b
      ⟨min_le_left a b, le_max_left a b⟩
      ⟨min_le_right a b, le_max_right a b⟩

-- 1) 6 段全向下却判 uptrend
def downSeedUp6 : List (Seg Nat) :=
  [ mkSeg .down 0 1 (by decide) 0, mkSeg .down 0 1 (by decide) 1, mkSeg .down 0 1 (by decide) 2,
    mkSeg .down 2 3 (by decide) 3, mkSeg .down 2 3 (by decide) 4, mkSeg .down 2 3 (by decide) 5 ]

-- 2) 6 段外缘恰相触判 none
def touchHull6 : List (Seg Nat) :=
  [ mkSeg .up 0 2 (by decide) 0, mkSeg .down 0 2 (by decide) 1, mkSeg .up 0 2 (by decide) 2,
    mkSeg .down 2 4 (by decide) 3, mkSeg .up 2 4 (by decide) 4, mkSeg .down 2 4 (by decide) 5 ]

-- 3) 6 段核不交而教义外缘相交判 none
def coreDisjointHullOverlap6 : List (Seg Nat) :=
  [ mkSeg .up 0 3 (by decide) 0, mkSeg .down 0 1 (by decide) 1, mkSeg .up 0 1 (by decide) 2,
    mkSeg .down 2 4 (by decide) 3, mkSeg .up 3 4 (by decide) 4, mkSeg .down 3 4 (by decide) 5 ]

-- 4) 7 段 Zigzag 上涨 [3, 0, 2, 1, 6, 4, 5, 4]
def zigzagUp7 : List (Seg Nat) := polyNat [3, 0, 2, 1, 6, 4, 5, 4]

-- 5) 6 段 Zigzag TrendFormingProspect [10, 6, 9, 7, 15, 11, 18]
def prospect6 : List (Seg Nat) := polyNat [10, 6, 9, 7, 15, 11, 18]

#eval do
  let z1 := (Center.window? downSeedUp6 0 3).get (by decide)
  let z2 := (Center.window? downSeedUp6 3 6).get (by decide)
  IO.println s!"downSeedUp6 gapUp={decide (gapUp z1.zZone.hull z2.zZone.hull)}"
  let t1 := (Center.window? touchHull6 0 3).get (by decide)
  let t2 := (Center.window? touchHull6 3 6).get (by decide)
  IO.println s!"touchHull6 z1.hi={t1.zZone.hull.hi} z2.lo={t2.zZone.hull.lo} gapUp={decide (gapUp t1.zZone.hull t2.zZone.hull)}"
  let e1 := (Center.window? coreDisjointHullOverlap6 0 3).get (by decide)
  let e2 := (Center.window? coreDisjointHullOverlap6 3 6).get (by decide)
  IO.println s!"coreDisjointHullOverlap6 isExpUp={relPos e1.zZone e2.zZone == RelPos.expansionUp} expands={expandsWith e1 e2}"
  let p1 := (Center.window? prospect6 0 4).get (by decide)
  IO.println s!"prospect6 at5={TrendFormingProspect prospect6 [p1] .up 5} at6={TrendFormingProspect prospect6 [p1] .up 6}"
