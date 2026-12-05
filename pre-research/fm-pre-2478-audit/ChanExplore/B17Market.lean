import ChanExplore.B17Cross
import Chan.Defs.Dynamics.Divergence
import Chan.Defs.Level.SameLevel
import Chan.Defs.Level.NoCap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace ChanExplore.B17
open Chan.Defs Chan.Defs.Alt Chan.Defs.Limits Chan.Defs.Order Chan.Defs.Signal
open Chan.Defs.Level Chan.Defs.Dynamics Chan.Hypotheses

abbrev rule : BlockRule.{0} := sameLevelRule 0 noCapRule
def obs : List ℚ := [5,2,4,1,7,2,5,3,8]
def edge (i : ℕ) (a b : ℚ) : Seg ℚ :=
  ⟨if a ≤ b then .up else .down, ⟨min a b, max a b, (min_le_left ..).trans (le_max_left ..)⟩,
   ⟨i, i+1, Nat.le_succ i⟩⟩
def book (tail : List (Seg ℚ)) : List (Seg ℚ) :=
  edge 0 5 2 :: edge 1 2 4 :: edge 2 4 1 :: edge 3 1 7 :: edge 4 7 2 ::
    edge 5 2 5 :: edge 6 5 3 :: tail
def oldZ : Center ℚ :=
  ⟨0, edge 0 5 2, edge 1 2 4, edge 2 4 1, [], by decide, by simp⟩
def newZ : Center ℚ :=
  ⟨4, edge 4 7 2, edge 5 2 5, edge 6 5 3, [], by decide, by simp⟩
def anchor : Bar ℚ := ⟨3,5,by decide⟩
def endpoints (s : Seg ℚ) : Endpoints s :=
  match h : s.dir with
  | .up => ⟨s.range.lo, s.range.hi, ⟨le_rfl,s.range.ordered⟩, ⟨s.range.ordered,le_rfl⟩, by simp [h, s.range.ordered]⟩
  | .down => ⟨s.range.hi, s.range.lo, ⟨s.range.ordered,le_rfl⟩, ⟨le_rfl,s.range.ordered⟩, by simp [h, s.range.ordered]⟩

def firstBlock (tail : List (Seg ℚ)) : Finished (book tail) where
  first := 0
  stop := 3
  bounded := by simp [book]
  centers := [oldZ]
  inside := by intro z hz; obtain rfl := List.mem_singleton.mp hz; exact ⟨by decide, by decide, rfl⟩
  ordered := by simp
  accounted := by
    intro i _ _ h _
    have hi : i = 0 := by omega
    rw [hi]
    decide

/-- 历史块覆盖前三段。第四段进新枢，接下来三段成核；活动离开段尚未写入完成段表。 -/
def stage (tail : List (Seg ℚ)) : Decomposition ℚ where
  depth := 0
  rule := rule
  steps := book tail
  marks := [0,3]
  ledger := {
    validMarks := by simp [book]
    price := fun i => endpoints _
    legal := by
      intro p hp
      simp at hp
      subst p
      change ((sameLevelRule 0 noCapRule).rank 0 (book tail) [] 0 3).isSome = true
      have hn : ¬ 3 > (book tail).length := by simp [book]
      simp [sameLevelRule, Center.window?, hn]
      rfl
    completed := [firstBlock tail]
    aligned := rfl
    centers := [oldZ,newZ]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl
      · exact ⟨by simp [Center.stop,Center.cover,oldZ,book], rfl⟩
      · exact ⟨by simp [Center.stop,Center.cover,newZ,book], rfl⟩
    respectsCuts := by
      intro z hz j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz hj
      rcases hz with rfl|rfl <;> rcases hj with rfl|rfl <;> decide
    accounts := by intro b hb; obtain rfl := List.mem_singleton.mp hb; rfl
    origin := 3
    originBounded := by simp [book] }
  closingDir? := fun i => (book tail)[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl

def raw (h : List ℚ) (i : ℕ) := edge i (h[i]?.getD 0) (h[i+1]?.getD 0)
/-- 段完成比其终点滞后一个时钟。读数只访问已到达的相邻价格。 -/
def observedFrom (h : List ℚ) (j : ℕ) :=
  (List.range (h.length-2-j)).map (fun k => raw h (j+k))

def plain (k : ℕ) (xs : List (Seg ℚ)) : Decomposition ℚ where
  depth := k
  rule := rule
  steps := xs
  marks := [0]
  ledger := ⟨by simp, fun _ => endpoints _, by simp, [], rfl, [], by simp, by simp,
    by simp, by simp, 0, Nat.zero_le _⟩
  closingDir? := fun i => xs[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl

def reader : StageReader ℚ rule := fun k h =>
  if hk : k = 0 ∧ h.take 9 = obs then
    ⟨stage (observedFrom h 7), rfl, hk.1.symm⟩
  else ⟨plain k (observedFrom h 0), rfl, rfl⟩

theorem mem_observed (h : List ℚ) (i : ℕ) (hi : 7 ≤ i) (ht : i+2 < h.length) :
    raw h i ∈ (reader 0 h).val.steps := by
  have hm (j : ℕ) (hj : j ≤ i) : raw h i ∈ observedFrom h j := by
    apply List.mem_map.mpr
    exact ⟨i-j, List.mem_range.mpr (by omega), by congr 1; omega⟩
  unfold reader
  split
  · change raw h i ∈ book (observedFrom h 7)
    simp only [book,List.mem_cons]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hm 7 hi)))))))
  · exact hm 0 (Nat.zero_le _)

def eventFrame : DivFrame rule 0 obs where
  stage := stage []
  atRule := rfl
  atDepth := rfl
  observed := by intro i; change Fin 7 at i; fin_cases i <;> decide
  chronological := by decide
  opened := some 7
  boundary := by intro j hj; obtain rfl := Option.some.inj hj; exact ⟨by decide, Or.inl rfl⟩

/-- 在线查询只需要事件时钟的认证帧。别的前缀不报告背驰；活性由独立的总读数器 reader 证明。 -/
def analyse : DivAnalysis rule := fun k h =>
  if e : k = 0 ∧ h = obs then some (e.1 ▸ e.2 ▸ eventFrame) else none
def spec : ForceSpec :=
  ⟨⟨⟨3,4,by decide⟩,⟨7,8,by decide⟩,some (⟨4,7,by decide⟩,anchor),by decide⟩,
   ⟨fun _ p => p⟩, .endpointDiff,.interiorOnly⟩
def signal : Test := fun h d side =>
  d.steps = (reader 0 h).val.steps ∧ DivOnline rule analyse 0 3 h side spec .strict = true

theorem event_online : ConsolDivEntry rule analyse 0 3 obs .up spec .strict = true := by decide +kernel
theorem event_recent : (stage []).recent 0 (stage []).steps.length = some newZ ∧ newZ.core = anchor := by decide

end ChanExplore.B17
