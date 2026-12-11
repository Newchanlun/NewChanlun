module
public import Chan.Defs.Level.SameLevelSearchLead
public import Chan.Defs.Level.SameLevel
public import Chan.Defs.Signal.Points
public import Chan.Proofs.CenterBasics

@[expose] public section
namespace Target038
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower Chan.Proofs.CenterBasics
universe u
variable {P : Type u} [LinearOrder P]

inductive Policy | anchor | lead deriving Repr, DecidableEq
def rule : Policy → Nat → BlockRule.{u} → BlockRule.{u}
  | .anchor, t, sub => sameLevelRule t sub
  | .lead, t, sub => sameLevelSearchLeadRule t sub

private theorem seedAtStart {xs : List (Seg P)} {z : Center P}
    (bound : z.stop ≤ xs.length) (cover : xs.extract z.start z.stop = z.cover) :
    (Center.window? xs z.start (z.start+3)).isSome = true := by
  have hlen : z.start+3 ≤ z.stop := by simp [Center.stop,Center.cover]
  have htake := congrArg (List.take 3) cover
  have hh : xs.extract z.start (z.start+3) = [z.a,z.b,z.c] := by
    simpa [List.extract,List.take_take, Nat.min_eq_left (show 3 ≤ z.stop - z.start by omega),Center.cover] using htake
  have within : ¬ z.start+3 > xs.length := by omega
  simp [Center.window?,within,hh,z.seed]

private theorem rankAt (p : Policy) (t : Nat) (sub : BlockRule.{u}) (d : Decomposition P)
    (hr : d.rule = rule p t sub) (hd : d.depth = t)
    (b : Finished d.steps) (hb : b ∈ d.ledger.completed) :
    ∃ s, b.first ≤ s ∧ b.stop = s+3 ∧
      (Center.window? d.steps s (s+3)).isSome = true ∧
      ∀ m, b.first ≤ m → m < s → (Center.window? d.steps m (m+3)).isSome = false := by
  have mem : (b.first,b.stop) ∈ d.marks.zip d.marks.tail := by rw [← d.ledger.aligned]; exact List.mem_map_of_mem hb
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp mem
  have leg := d.ledger.legal (((d.marks.zip d.marks.tail).zipIdx)[i]'(by rw [List.length_zipIdx]; exact hi))
    (List.getElem_mem _)
  simp only [List.getElem_zipIdx,he,hr,hd] at leg
  cases p with
  | anchor =>
    simp [rule,sameLevelRule] at leg
    obtain ⟨len,win⟩ := leg
    exact ⟨b.first,le_rfl,len,len ▸ win,fun _ _ _ => by omega⟩
  | lead =>
    simp only [rule,sameLevelSearchLeadRule,Nat.lt_irrefl,↓reduceIte,beq_self_eq_true] at leg
    cases hs : firstSeedFrom d.steps b.first with
    | none => simp [hs] at leg
    | some s =>
      have len : b.stop = s+3 := by simpa [hs] using leg
      obtain ⟨hl,hw,hm⟩ := Chan.Proofs.InterfaceLaws.firstSeedFrom_info hs
      exact ⟨s,hl,len,hw,hm⟩

/-- 在规则自己的目标层，允许的每个完成块的认证枢表只能是首核自身。
前导可长，但不能给块内添第二枢、延伸末枢或留下出核段。 -/
theorem forcedBook (p : Policy) (t : Nat) (sub : BlockRule.{u}) (d : Decomposition P)
    (hr : d.rule = rule p t sub) (hd : d.depth = t)
    (b : Finished d.steps) (hb : b ∈ d.ledger.completed) :
    ∃ z, b.centers = [z] ∧ z.start+3 = b.stop ∧ z.stop = b.stop ∧
      Center.window? d.steps z.start b.stop = some z ∧ classifyTrend b = some .consolidation := by
  obtain ⟨s,hs,he,hw,minimal⟩ := rankAt p t sub d hr hd b hb
  have hseed := (canSeedCenter_iff_window3 d.steps s).2 hw
  have incl (z : Center P) (hz : z ∈ b.centers) : z.start = s ∧ z.stop = b.stop := by
    obtain ⟨ins,stop,ex⟩ := b.inside z hz
    have h3 := seedAtStart (stop.trans b.bounded.2) ex
    have start : s ≤ z.start := by
      by_contra! h
      rw [minimal z.start ins h] at h3
      contradiction
    have span : z.start+3 ≤ z.stop := by simp [Center.stop,Center.cover]
    omega
  have nonempty := b.accounted s (List.mem_range.mpr (by omega)) hs (by omega) hseed
  cases hc : b.centers with
  | nil => simp [hc] at nonempty
  | cons z more =>
    have hz : z ∈ b.centers := hc ▸ List.mem_cons_self ..
    obtain ⟨zs,ze⟩ := incl z hz
    cases more with
    | cons y ys =>
      have ⟨ys',_⟩ := incl y (by simp [hc])
      have ord := (List.pairwise_cons.mp (hc ▸ b.ordered)).1 y (by simp)
      omega
    | nil =>
      refine ⟨z,rfl,by omega,ze,?_,by simp [classifyTrend,hc]⟩
      have ex := (b.inside z hz).2.2
      rw [ze] at ex
      unfold Center.window?
      simp only [not_lt.mpr b.bounded.2,↓reduceIte,ex,Center.cover,z.seed,↓reduceDIte]
      rw [dite_eq_left z.extension]

theorem targetNoFirst (p : Policy) (t : Nat) (sub : BlockRule.{u}) (d : Decomposition P)
    (hr : d.rule = rule p t sub) (hd : d.depth = t) (J : StrengthJudge P) (side : Dir) (c : Nat) :
    firstPoint d J side c = false := by
  unfold firstPoint
  apply Bool.and_eq_false_iff.mpr; right
  apply List.any_eq_false.mpr
  intro b hb
  obtain ⟨_,_,_,_,_,hc⟩ := forcedBook p t sub d hr hd b hb
  cases side <;> simp [hc]
end Target038
