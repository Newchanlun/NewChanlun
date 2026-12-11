module
public import Ledger
import Mathlib.Tactic
namespace ConfirmedTick
open Chan.Defs Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Center Chan.Defs.Dynamics
open FinClockFrame (rule)
@[expose] public section

theorem lastPair {α : Type} {r : α → α → Prop} {xs tail : List α} {p q : α}
    (chain : xs.IsChain r) (ends : xs.reverse=q::p::tail) : r p q := by
  have rev : xs.reverse.IsChain (fun a b => r b a) := List.isChain_reverse.mpr chain
  rw [ends] at rev
  exact (List.isChain_cons_cons.mp rev).1

theorem separatedChain {xs : List (Center ℚ)} {d : Dir}
    (yes : DivGeometry.trendSide d xs=true) : xs.IsChain (Separated d) := by
  apply (zipChain ..).mpr
  have pairs := List.all_eq_true.mp (Bool.and_eq_true_iff.mp yes).2
  intro pair hp
  obtain ⟨a,b⟩ := pair
  specialize pairs (a,b) hp
  cases d <;> simpa [Separated] using pairs

theorem observedEnds {r k h} (f : DivFrame r k h) {i : Nat} {s : Seg ℚ}
    (cell : f.stage.steps[i]?=some s) :
    h[s.source.first]?=some s.entry ∧ h[s.source.last]?=some s.exit := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp cell
  let j : Fin f.stage.steps.length := ⟨i,hi⟩
  have e := (f.observed j).2.2
  rw [(f.stage.ledger.price j).bound.1,(f.stage.ledger.price j).bound.2] at e
  exact e

theorem noEarlier {r k h} (f : DivFrame r k h) {p q : Center ℚ} {c : Span}
    {d : Dir} (block : BlocksPair f.stage.steps p q) (sep : Separated d p q) {w : ForceWindow}
    (got : DivGeometry.trendWindowOfDecomp? f.stage p q c=some w) :
    DivGeometry.progresses h w.earlier d ≠ true := by
  by_cases gap : p.stop<q.start
  · cases eb : f.stage.steps[p.stop]? with
    | none => simp [DivGeometry.trendWindowOfDecomp?,gap,eb] at got
    | some b =>
      cases el : f.stage.steps[q.start-1]? with
      | none => simp [DivGeometry.trendWindowOfDecomp?,gap,eb,el] at got
      | some l =>
        by_cases ordered : b.source.first≤l.source.last
        · by_cases before : l.source.last≤c.first
          · simp [DivGeometry.trendWindowOfDecomp?,gap,eb,el,DivGeometry.span?,ordered,
              DivGeometry.window?,before] at got
            subst w
            simpa [DivGeometry.progresses,(observedEnds f eb).1,(observedEnds f el).2] using
              block d b l eb el gap sep
          · simp [DivGeometry.trendWindowOfDecomp?,gap,eb,el,DivGeometry.span?,ordered,
              DivGeometry.window?,before] at got
        · simp [DivGeometry.trendWindowOfDecomp?,gap,eb,el,DivGeometry.span?,ordered] at got
  · simp [DivGeometry.trendWindowOfDecomp?,gap] at got

/-- 对所有构成的逐拍帧和起点，两方向的正式趋势窗都不可能通过连接段推进门。 -/
theorem noWindow {h : List ℚ} {f : DivFrame rule 0 h} (ok : frame? h=some f)
    (since : Nat) (side : Dir) : DivGeometry.trendWindow? f since side=none := by
  let zs := DivGeometry.sameScope f.stage since h.length
  by_cases sep : DivGeometry.trendSide side zs=true
  · cases ends : zs.reverse with
    | nil => simp [DivGeometry.trendWindow?,←show zs=DivGeometry.sameScope f.stage since h.length from rfl,sep,ends]
    | cons q t =>
      cases t with
      | nil => simp [DivGeometry.trendWindow?,←show zs=DivGeometry.sameScope f.stage since h.length from rfl,sep,ends]
      | cons p tail =>
        have pair := lastPair (scopeChain ok since) ends
        have spaced := lastPair (separatedChain sep) ends
        cases op : f.opened with
        | none => simp [DivGeometry.trendWindow?,←show zs=DivGeometry.sameScope f.stage since h.length from rfl,sep,ends,op]
        | some j =>
          cases sc : DivGeometry.span? ((f.stage.steps[q.stop]?.map (·.source.first)).getD j) (h.length-1) with
          | none => simp [DivGeometry.trendWindow?,←show zs=DivGeometry.sameScope f.stage since h.length from rfl,sep,ends,op,sc]
          | some c =>
            cases got : DivGeometry.trendWindowOfDecomp? f.stage p q c with
            | none => simp [DivGeometry.trendWindow?,←show zs=DivGeometry.sameScope f.stage since h.length from rfl,sep,ends,op,sc,got]
            | some w =>
              have fail := noEarlier f pair spaced got
              cases last : h.getLast? <;>
                simp [DivGeometry.trendWindow?,←show zs=DivGeometry.sameScope f.stage since h.length from rfl,sep,ends,op,sc,got,last,fail]
  · simp [DivGeometry.trendWindow?,←show zs=DivGeometry.sameScope f.stage since h.length from rfl,sep]

theorem neverTrend (h : List ℚ) (since : Nat) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode) :
    TrendDiv rule analysis 0 since h side spec mode=false := by
  unfold TrendDiv; change (frame? h).any _=false
  cases ok : frame? h with
  | none => rfl
  | some f => change (DivGeometry.trendWindow? f since side).any _=false; rw [noWindow ok]; rfl

theorem noExpiryFlip (near far : List ℚ) (since : Nat) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode) :
    TrendDiv rule analysis 0 since near side spec mode =
      TrendDiv rule analysis 0 since far side spec mode := by rw [neverTrend,neverTrend]

theorem onlineIsConsol (h : List ℚ) (since : Nat) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode) :
    DivOnline rule analysis 0 since h side spec mode =
      ConsolDiv rule analysis 0 since h side spec mode := by simp [DivOnline,neverTrend]

end
end ConfirmedTick
