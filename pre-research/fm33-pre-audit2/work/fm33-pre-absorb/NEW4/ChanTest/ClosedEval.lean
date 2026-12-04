import ChanTest.ClosedFixtures

namespace FM33.Eval
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
-- 每个笔数单列：折线、分界、构造失败、T1/T2 差异、T3/T4 适用与失败、T6 检查与失败。
structure Counts where
  lines : Nat := 0
  splits : Nat := 0
  badPens : Nat := 0
  t1 : Nat := 0
  t2 : Nat := 0
  eligible3 : Nat := 0
  t3 : Nat := 0
  eligible4 : Nat := 0
  t4 : Nat := 0
  checks6 : Nat := 0
  t6 : Nat := 0
  deriving Repr, Inhabited

def testLine (xs : List Int) (c : Counts) : Counts := Id.run do
  let ps := pens xs
  let mut c := {c with lines := c.lines+1, badPens := c.badPens + (!loyal xs ps).toNat}
  for (f,i) in ps.zipIdx do
    let d := f.dir.flip; let tip := f.start.pivot.extreme; let base := f.stop.pivot.extreme
    let ys := ps.drop (i+1)
    let a := mainIdx d tip base 0 ys; let b := fracIdx d tip base 0 ys
    let x := scanMain d tip base ys; let y := scanFractal d tip base ys
    let h := ys.all (fun p => p.dir = d || p.start.pivot.extreme ≠ tip)
    let h4 := h && (ys.take (a.getD ys.length)).all (fun p => p.dir = d || !advances d base p.stop.pivot.extreme)
    let actual := observeBreak d .noGap tip base (i+1) [elem f i] [] false false ys
    let pure := observeBreakFractal d .noGap tip base (i+1) [elem f i] [] false false ys
    let a3 := h && a.isSome
    c := {c with
      splits := c.splits+1, t1 := c.t1 + (decide (actual ≠ x)).toNat,
      t2 := c.t2 + (decide (pure ≠ y)).toNat, eligible3 := c.eligible3 + a3.toNat,
      t3 := c.t3 + (a3 && !(b.any (· ≤ a.getD 0))).toNat, eligible4 := c.eligible4+h4.toNat,
      t4 := c.t4 + (h4 && (decide (x ≠ y) || decide (a ≠ b))).toNat}
  for cfg in configs do
    let full := closed cfg ps
    for k in [:ps.length+1] do
      let ok := (closed cfg (ps.take k)).isPrefixOf full
      c := {c with checks6 := c.checks6+1, t6 := c.t6 + (!ok).toNat}
  return c

def polys (n : Nat) : List (List Int) :=
  match n with
  | 0 => [0,1,2,3,4].map ([·])
  | n+1 => (polys n).flatMap fun ys =>
    ([0,1,2,3,4] : List Int).filterMap fun x =>
      if x ≠ ys[0]! ∧ (ys.length = 1 ∨ ((x < ys[0]!) ≠ (ys[0]! < ys[1]!)))
      then some (x::ys) else none

end FM33.Eval
open FM33.Eval in
def main : IO Unit := do
  for n in [4:9] do
    let c := (polys n).foldl (fun s xs => testLine xs s) {}
    IO.println s!"{n} {repr c}"
    if c.badPens + c.t1 + c.t2 + c.t3 + c.t4 + c.t6 != 0 then
      throw (IO.userError "该笔数出现不一致，见上一行计数")

