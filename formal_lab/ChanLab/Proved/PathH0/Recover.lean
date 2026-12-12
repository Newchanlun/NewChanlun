module

public import ChanLab.Proved.PathH0.Rank
public import Mathlib.Data.List.Perm.Basic

/-! 由跨隙计数恢复正长条多重集，并消去有效分解中的平局选择。 -/

@[expose] public section

namespace ChanLab.PathH0

variable {P : Type} [LinearOrder P]

/-- 两侧的等号独立控制。上侧开时，死亡恰等于上沿的条已不在；上侧闭时尚计。 -/
def gap {l h : P} (lt : l < h) (lowClosed highClosed : Bool) : Gap P where
  low x := if lowClosed then decide (x ≤ l) else decide (x < l)
  high x := if highClosed then decide (h ≤ x) else decide (h < x)
  down := by
    intro x y xy
    cases lowClosed <;> simp only [Bool.false_eq_true,ite_true,ite_false,decide_eq_true_eq]
    · exact fun hy => xy.trans_lt hy
    · exact fun hy => xy.trans hy
  up := by
    intro x y xy
    cases highClosed <;> simp only [Bool.false_eq_true,ite_true,ite_false,decide_eq_true_eq]
    · exact fun hx => hx.trans_le xy
    · exact fun hx => hx.trans xy
  apart := by
    intro x
    cases lowClosed <;> cases highClosed <;> simp only [Bool.false_eq_true,ite_true,ite_false,decide_eq_true_eq]
    · exact fun a b => lt.not_ge (b.le.trans a.le)
    · exact fun a b => lt.not_ge (b.trans a.le)
    · exact fun a b => lt.not_ge (b.le.trans a)
    · exact fun a b => lt.not_ge (b.trans a)

theorem Tree.positive (t : Tree P) (p : P × P) (hp : p ∈ t.bars) : p.1 < p.2 := by
  induction t with
  | pt => simp [bars] at hp
  | link l r hl hr =>
    simp only [bars,List.mem_append] at hp
    rcases hp with (h|h)|h
    · split at h
      · simp only [List.mem_singleton] at h; subst p; assumption
      · contradiction
    · exact hl h
    · exact hr h

/-- 四个相邻的秩读数恢复 (l,h) 的重数。路径无需稠密，价档无需互异。 -/
theorem corners {l h : P} (lt : l < h) (s : List (P × P)) :
    s.countP (gap lt true true).pass + s.countP (gap lt false false).pass =
    s.countP (gap lt true false).pass + s.countP (gap lt false true).pass + s.count (l,h) := by
  induction s with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨x,y⟩ := p
    simp only [List.countP_cons,List.count_cons,beq_iff_eq,Prod.mk.injEq]
    have e :
        (if (gap lt true true).pass (x,y) then 1 else 0) +
          (if (gap lt false false).pass (x,y) then 1 else 0) =
        (if (gap lt true false).pass (x,y) then 1 else 0) +
          (if (gap lt false true).pass (x,y) then 1 else 0) +
            (if x = l ∧ y = h then 1 else 0) := by
      simp only [Gap.pass, gap, Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true,
        decide_eq_true_eq]
      grind
    omega

/-- 由全部带隙的定向穿越次数唯一确定所有正长条。反向一般不能恢复穿越字。 -/
theorem identify {u v : List (P × P)}
    (hu : ∀ p ∈ u, p.1 < p.2) (hv : ∀ p ∈ v, p.1 < p.2)
    (same : ∀ g : Gap P, u.countP g.pass = v.countP g.pass) : u.Perm v := by
  apply List.perm_iff_count.mpr
  rintro ⟨b,d⟩
  by_cases h : b < d
  · have e := corners h u
    simp only [same] at e
    exact Nat.add_left_cancel (e.symm.trans (corners h v))
  · rw [List.count_eq_zero_of_not_mem (fun k => h (hu (b,d) k)),
        List.count_eq_zero_of_not_mem (fun k => h (hv (b,d) k))]

/-- 平局可以改变切树和输出顺序，但不改变每个出生死亡对的重数。 -/
theorem independent {l r : Tree P} (a : l.Valid) (b : r.Valid) (e : l.path = r.path) :
    l.bars.Perm r.bars := by
  apply identify l.positive r.positive
  intro g
  rw [← (g.crossings l a).1, ← (g.crossings r b).1, e]

/-- 低侧固定取闭。closed 决定高侧是否含等号，死亡端点随之改变。 -/
theorem oriented (x : P) (xs : List P) {l h : P} (lt : l < h) (closed : Bool) :
    let g := gap lt true closed
    let w := g.word (x::xs)
    let n := (Tree.build x xs).bars.countP
      (fun z => decide (z.1 ≤ l) && (if closed then decide (h ≤ z.2) else decide (h < z.2)))
    Word.lhl w = n ∧
      min (Word.pairs true w) (Word.pairs false w) = n + Word.correction w := by
  have r := (gap lt true closed).crossings _ (Tree.spans x xs).1
  rw [(Tree.spans x xs).2] at r
  exact r

end ChanLab.PathH0
