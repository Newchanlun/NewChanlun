module
public import TechRaw
public import TechPairs
import Mathlib.Tactic
namespace FinTechnical
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics ChanLab.Signal ChanLab.Tower
open FinClockFrame (rule endOK)
@[expose] public section

def marks (xs : List S) := 0 :: confirmedRow rule 0 xs
def stage? (xs : List S) : Option (Decomposition ℚ) :=
  match certifyStage .maxExt rule 0 0 xs (marks xs) with
  | none => none
  | some l => some ⟨0,rule,xs,marks xs,l,fun i => xs[i]?.map Seg.dir,fun _ _ => rfl⟩

theorem tags {xs : List S} {d : Decomposition ℚ} (ok : stage? xs=some d) :
    d.rule=rule ∧ d.depth=0 := by
  unfold stage? at ok; split at ok
  · contradiction
  · cases Option.some.inj ok; exact ⟨rfl,rfl⟩

/-- 已见原 K 的同时点读法。下一条实际未终止技术段只提供原始起点，无此段即没有开放起点。 -/
def opened (h : List ℚ) : Option Nat :=
  ((traceOf (barsOf h))[doneCount (barsOf h)]?).map (fun s => s.toSeg.source.first)

def frame? (h : List ℚ) : Option (DivFrame rule 0 h) := do
  match he : stage? (steps (barsOf h)) with
  | none => none
  | some d =>
    if obs : ∀ (i : Fin d.steps.length), let s := d.steps[i.val]
        s.source.last < h.length ∧ DivGeometry.bounds? h s.source=some (s.range.lo,s.range.hi) ∧
        h[s.source.first]?=some (d.ledger.price i).entry ∧ h[s.source.last]?=some (d.ledger.price i).exit then
      if ch : d.steps.Pairwise (fun a b => a.source.last ≤ b.source.first) then
        match op : opened h with
        | none => some ⟨d,(tags he).1,(tags he).2,obs,ch,none,by simp⟩
        | some j =>
          if hb : j<h.length ∧ endOK d.steps.getLast? j then
            some ⟨d,(tags he).1,(tags he).2,obs,ch,some j,by intro k hk; cases Option.some.inj hk; exact hb⟩
          else none
      else none
    else none

theorem stageOfFrame {h : List ℚ} {f : DivFrame rule 0 h} (ok : frame? h=some f) :
    stage? (steps (barsOf h))=some f.stage := by
  unfold frame? at ok
  split at ok
  · contradiction
  · rename_i d he
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok
    · cases Option.some.inj ok; exact he
    · split at ok <;> try contradiction
      cases Option.some.inj ok; exact he

def analysis : DivAnalysis rule
  | 0,h => frame? h
  | _+1,_ => none

/-- 只用段表的来源与正式认证，不对开放尾取值作任何假定。 -/
theorem scope {h : List ℚ} {raw : List (Bar ℚ)} {f : DivFrame rule 0 h} (clock : raw.length=h.length)
    (st : stage? (steps raw)=some f.stage) (since : Nat) :
    (DivGeometry.sameScope f.stage since h.length).IsChain (ConfirmedTick.BlocksPair f.stage.steps) := by
  let xs := steps raw
  let ms := marks xs
  cases hl : certifyStage .maxExt rule 0 0 xs ms with
  | none => change stage? xs=some f.stage at st; unfold stage? at st; rw [hl] at st; contradiction
  | some l =>
    have eq : f.stage=⟨0,rule,xs,ms,l,fun i => xs[i]?.map Seg.dir,fun _ _ => rfl⟩ := by
      change stage? xs=some f.stage at st; unfold stage? at st; rw [hl] at st; exact (Option.some.inj st).symm
    rw [eq]; unfold DivGeometry.sameScope; dsimp only; split
    · simp
    · rename_i clear
      let last := ms.getLast l.validMarks.1
      have lastOK : last≤since := by
        by_contra! after
        have mem := List.getLast_mem l.validMarks.1
        have bound := l.validMarks.2.2 last mem
        have idx : last-1<xs.length := by omega
        have seen := rawSeen raw xs[last-1] (List.getElem_mem idx)
        rw [clock] at seen
        apply clear; exact List.any_eq_true.mpr ⟨last,mem,by simp [after,List.getElem?_eq_getElem idx,seen]⟩
      rw [FrozenReach.decomposition hl,List.filter_append,FrozenReach.postCut l since lastOK,List.nil_append]
      apply ConfirmedTick.suffixChain _ _ (realGreedy (rawShape _) last)
      apply (greedyCenters_spec .maxExt xs last xs.length le_rfl).2.1.imp
      intro a b ab m
      simp only [decide_eq_true_eq] at m ⊢
      exact m.trans ((show a.start≤a.stop by simp [Center.stop]).trans ab)

theorem noWindowOfStage {h : List ℚ} {raw : List (Bar ℚ)} {f : DivFrame rule 0 h} (clock : raw.length=h.length) (st : stage? (steps raw)=some f.stage)
    (since : Nat) (side : Dir) : DivGeometry.trendWindow? f since side=none := by
  let zs := DivGeometry.sameScope f.stage since h.length
  by_cases sep : DivGeometry.trendSide side zs=true
  · cases ends : zs.reverse with
    | nil => simp [DivGeometry.trendWindow?,←show zs=DivGeometry.sameScope f.stage since h.length from rfl,sep,ends]
    | cons q t =>
      cases t with
      | nil => simp [DivGeometry.trendWindow?,←show zs=DivGeometry.sameScope f.stage since h.length from rfl,sep,ends]
      | cons p tail =>
        have pair := ConfirmedTick.lastPair (scope clock st since) ends
        have spaced := ConfirmedTick.lastPair (ConfirmedTick.separatedChain sep) ends
        cases op : f.opened with
        | none => simp [DivGeometry.trendWindow?,←show zs=DivGeometry.sameScope f.stage since h.length from rfl,sep,ends,op]
        | some j =>
          cases sc : DivGeometry.span? ((f.stage.steps[q.stop]?.map (·.source.first)).getD j) (h.length-1) with
          | none => simp [DivGeometry.trendWindow?,←show zs=DivGeometry.sameScope f.stage since h.length from rfl,sep,ends,op,sc]
          | some c =>
            cases got : DivGeometry.trendWindowOfDecomp? f.stage p q c with
            | none => simp [DivGeometry.trendWindow?,←show zs=DivGeometry.sameScope f.stage since h.length from rfl,sep,ends,op,sc,got]
            | some w =>
              have fail := ConfirmedTick.noEarlier f pair spaced got
              cases last : h.getLast? <;>
                simp [DivGeometry.trendWindow?,←show zs=DivGeometry.sameScope f.stage since h.length from rfl,sep,ends,op,sc,got,last,fail]
  · simp [DivGeometry.trendWindow?,←show zs=DivGeometry.sameScope f.stage since h.length from rfl,sep]

theorem neverTrend (h : List ℚ) (since : Nat) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode) :
    TrendDiv rule analysis 0 since h side spec mode=false := by
  unfold TrendDiv; change (frame? h).any _=false
  cases ok : frame? h with
  | none => rfl
  | some f => change (DivGeometry.trendWindow? f since side).any _=false; rw [noWindowOfStage (by simp [barsOf,ConfirmedTick.dots]) (stageOfFrame ok)]; rfl

theorem noExpiryFlip (near far : List ℚ) (since : Nat) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode) :
    TrendDiv rule analysis 0 since near side spec mode =
      TrendDiv rule analysis 0 since far side spec mode := by rw [neverTrend,neverTrend]

end
end FinTechnical
