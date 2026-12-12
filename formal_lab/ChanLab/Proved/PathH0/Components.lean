module

public import ChanLab.Proved.PathH0.Rank

/-! 用相邻的连续顶点块计算闭下水平集之间的零维包含秩。 -/

@[expose] public section

namespace ChanLab.PathH0.Gap

variable {P : Type} [LinearOrder P] (g : Gap P)

/-- 删除上侧屏障后路径图的连续顶点块。空块不含下侧点，对计数无贡献。 -/
def chunks : List P → List P × List (List P)
  | [] => ([],[])
  | x :: xs =>
    let next := chunks xs
    if g.high x then ([], next.1 :: next.2) else (x :: next.1, next.2)

def occupied (s : Bool) (xs : List P) :=
  let t := g.chunks xs
  (s || t.1.any g.low).toNat + t.2.countP (fun w => w.any g.low)

theorem scan (xs : List P) (s : Bool) :
    g.occupied s xs = s.toNat + (Word.squeeze (some s) (g.letters xs)).count true := by
  induction xs generalizing s with
  | nil => simp [occupied,chunks,Word.squeeze,letters]
  | cons x xs ih =>
    by_cases h : g.high x
    · have a : g.occupied s (x::xs) = s.toNat + g.occupied false xs := by
        simp [occupied,chunks,h,List.countP_cons,Bool.toNat,Nat.add_comm]
      rw [a, ih]
      cases s <;> simp [letters,mark,h,Word.squeeze]
    · have a : g.occupied s (x::xs) = g.occupied (s || g.low x) xs := by
        simp [occupied,chunks,h,Bool.or_assoc]
      rw [a, ih]
      cases s <;> cases hl : g.low x <;> simp [letters,mark,h,hl,Word.squeeze,Nat.add_comm]

/-- 在上水平删除后的各连通块内只问有没有下侧顶点。 -/
theorem components (xs : List P) :
    g.occupied false xs = Word.runs (g.letters xs) := by
  rw [scan, Word.runs]
  cases g.letters xs with
  | nil => rfl
  | cons x v => cases x <;> simp [Word.squeeze]

/-- 读闭下水平集包含关系时，保留不超过 l 的低侧点，删去严格高于 h 的点。允许 l = h。 -/
def inclusion {l h : P} (le : l ≤ h) : Gap P where
  low x := decide (x ≤ l)
  high x := decide (h < x)
  down := by simp only [decide_eq_true_eq]; exact fun hxy hy => hxy.trans hy
  up := by simp only [decide_eq_true_eq]; exact fun hxy hx => hx.trans_le hxy
  apart := by simp only [decide_eq_true_eq]; exact fun hx e => e.not_ge (hx.trans le)

/-- 闭下水平 l 到 h 的分量读数。有限条在死亡高度不计，本质条另列。 -/
theorem h0 (x : P) (xs : List P) {l h : P} (le : l ≤ h) :
    let t := Tree.build x xs
    (inclusion le).occupied false (x::xs) =
      t.bars.countP (fun p => decide (p.1 ≤ l) && decide (h < p.2)) +
        (decide (t.lo ≤ l)).toNat := by
  rw [components]
  have ht := (inclusion le).rank _ (Tree.spans x xs).1
  rw [(Tree.spans x xs).2] at ht
  exact ht

end ChanLab.PathH0.Gap
