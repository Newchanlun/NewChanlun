module
public import JoinLaw
@[expose] public section
namespace CutBridge
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Dynamics

private def run {α : Type} (r : α → α → Bool) (xs : List α) :=
  (xs.zip xs.tail).all fun p => r p.1 p.2
private theorem run_cons {α : Type} (r : α → α → Bool) (a b : α) (xs : List α) :
    run r (a::b::xs) = (r a b && run r (b::xs)) := rfl

private theorem across {α : Type} (r : α → α → Bool) (a b : α) (l h : List α) :
    run r ((l++[a])++b::h) = (run r (l++[a]) && r a b && run r (b::h)) := by
  induction l with
  | nil => simp [run,List.zip]
  | cons u l ih =>
    cases l with
    | nil => simp [run, List.zip, Bool.and_assoc]
    | cons x xs =>
      simp only [List.cons_append,run_cons] at ih ⊢
      simp_all [Bool.and_assoc]

private def downB (a b : Center ℚ) := decide (down a b)
private theorem downClass {xs : List (Seg ℚ)} (b : Finished xs) (hn : 2 ≤ b.centers.length) :
    classifyTrend b = some .downtrend ↔ run downB b.centers = true := by
  cases h : b.centers with
  | nil => simp [h] at hn
  | cons a cs =>
    cases cs with
    | nil => simp [h] at hn
    | cons x tail =>
      let upB := fun (u v : Center ℚ) => decide (gapUp u.zZone.hull v.zZone.hull)
      unfold classifyTrend
      rw [h]
      change (if run upB (a::x::tail) then some TrendKind.uptrend else if
        run downB (a::x::tail) then some TrendKind.downtrend else none) = some TrendKind.downtrend ↔ _
      by_cases hu : run upB (a::x::tail) = true
      · have g : gapUp a.zZone.hull x.zZone.hull := by
          have g := (Bool.and_eq_true_iff.mp (show (upB a x && run upB (x::tail)) = true by exact hu)).1
          exact of_decide_eq_true g
        have hd : ¬ down a x := by
          change ¬ x.zZone.hull.hi < a.zZone.hull.lo
          exact not_lt.mpr (a.zZone.hull.ordered.trans ((le_of_lt g).trans x.zZone.hull.ordered))
        simp [hu,run_cons,downB,hd]
      · cases hd : run downB (a::x::tail) <;> simp [hu]

/-- 两个已分类下跌块内部各可有任意多个中枢。跨缝只需比较左块末枢与右块首枢。 -/
theorem classAtSeam {xs ys : List (Seg ℚ)} (p q : Finished xs) (b : Finished ys)
    (v w : Center ℚ) (l h : List (Center ℚ))
    (hu : p.centers = l ++ [v]) (hw : q.centers = w :: h) (hb : b.centers = p.centers ++ q.centers)
    (lp : 2 ≤ p.centers.length) (lq : 2 ≤ q.centers.length)
    (hp : classifyTrend p = some .downtrend) (hq : classifyTrend q = some .downtrend) :
    classifyTrend b = some .downtrend ↔ down v w := by
  have lb : 2 ≤ b.centers.length := by rw [hb,List.length_append]; omega
  have h1 := (downClass p lp).1 hp
  have h2 := (downClass q lq).1 hq
  rw [downClass b lb,hb,hu,hw,across]
  rw [hu] at h1
  rw [hw] at h2
  simp [h1,h2,downB]

/-- 删除两相邻下跌块的公共内界，不改段、全局枢表、枢次序及收笔；按原块尾观察。
对同历史的任意正式 divJudge 配方/档，保留一买恰等于原点成立且跨缝外缘严格下移。 -/
theorem joinBuyAnyLength (s j : Decomposition ℚ) (k : Nat)
    (p q : Finished s.steps) (b : Finished j.steps) (v w : Center ℚ) (l h : List (Center ℚ))
    (hS : s.ledger.completed = [p,q]) (hJ : j.ledger.completed = [b])
    (hp : p.centers = l++[v]) (hq : q.centers = w::h) (hb : b.centers = p.centers++q.centers)
    (lp : 2 ≤ p.centers.length) (lq : 2 ≤ q.centers.length)
    (tp : classifyTrend p = some .downtrend) (tq : classifyTrend q = some .downtrend)
    (hend : p.stop = q.first) (hqk : q.stop = k) (hbk : b.stop = k)
    (hs : s.steps = j.steps) (hcs : s.ledger.centers = j.ledger.centers)
    (hds : s.closingDir? = j.closingDir?) (hos : s.origin = k) (hoj : j.origin = k)
    (r : ForceRecipe) (m : ForceCompareMode) (ps : List ℚ) :
    isFirstBuy j (divJudge r m ps) k =
    (isFirstBuy s (divJudge r m ps) k && decide (down v w)) := by
  have hpk : p.stop ≠ k := by have := q.bounded.1; omega
  have os := Chan.Proofs.SignalBasics.phaseAt_origin s
  have oj := Chan.Proofs.SignalBasics.phaseAt_origin j
  rw [hos] at os
  rw [hoj] at oj
  have hpr := pricesAgree s j hs (k-1)
  have hjudge := judgeAgree s j hs hcs hds r m ps
  have ht := classAtSeam p q b v w l h hp hq hb lp lq tp tq
  by_cases cross : down v w
  · have tc := ht.2 cross
    have length : 2 ≤ q.centers.reverse.length := by simpa using lq
    cases hr : q.centers.reverse with
    | nil => simp [hr] at length
    | cons z rest =>
      cases rest with
      | nil => simp [hr] at length
      | cons prev zs =>
        simp [isFirstBuy,firstPoint,hos,hoj,os,oj,hS,hJ,hpk,hqk,hbk,tq,tc,
          hb,List.reverse_append,hr,hs,hpr,hds,hjudge,cross]
        cases j.closingDir? (k-1) <;> cases j.prices? (k-1) <;> rfl
  · have tc : classifyTrend b ≠ some .downtrend := fun x => cross (ht.1 x)
    simp [isFirstBuy,firstPoint,hJ,tc,cross]
end CutBridge
