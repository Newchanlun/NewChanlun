import ChanExplore.Position
namespace FM33.Stable
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {P : Type _} [LinearOrder P]

theorem cand_length (cfg : SegRuleConfig) (i : Nat) (d : Dir) (xs : List (Pen P))
    (n : Nat) (s : Segment P) (hn : n ≤ xs.length) (hit : cand cfg i d xs n = some s) :
    3+s.more.length = n := by
  unfold cand at hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  have h := congrArg List.length (seg_facts _ _ _ _ hit).1
  simp [Nat.min_eq_left hn] at h
  omega
#print axioms cand_length

/-- 只查原闭段之前的可构造候选；无须先算延长后的轨迹。 -/
def smaller (cfg : SegRuleConfig) (i : Nat) (ys : List (Pen P)) (s : Segment P) : Prop :=
  ∃ p tail, ys = p::tail ∧ ∃ j, width j < 3+s.more.length ∧ (cand cfg i p.dir ys (width j)).isSome

theorem step_race (cfg : SegRuleConfig) (i : Nat) {xs ys : List (Pen P)} (hp : xs <+: ys)
    (s : Segment P) (hs : s.endedBy.isSome) (old : nextSegment cfg i xs = some s) :
    nextSegment cfg i ys = some s ↔ ¬ smaller cfg i ys s := by
  obtain ⟨z,rfl⟩ := hp
  cases xs with
  | nil => contradiction
  | cons p ps =>
    obtain ⟨j,hj,hf,_⟩ := (range_winner _ _ _).mp (find_of_next _ _ _ _ _ hs old)
    have hlen : width j ≤ (p::ps).length := by dsimp [width] at *; omega
    have wid := cand_length _ _ _ _ _ _ hlen hf
    have keep := cand_append _ _ _ _ z _ hlen _ hf
    simp only [List.cons_append] at keep ⊢
    constructor
    · intro eq
      obtain ⟨l,hl,hf',hn⟩ := (range_winner _ _ _).mp (find_of_next _ _ _ _ _ hs eq)
      have hlen' : width l ≤ (p::(ps++z)).length := by dsimp [width] at *; omega
      have wid' := cand_length _ _ _ _ _ _ hlen' hf'
      rintro ⟨q,tail,h,a,ha,hc⟩
      cases h
      have := hn a (by dsimp [width] at *; omega)
      simp_all
    · intro no
      have scan := (range_winner (fun j => cand cfg i p.dir (p::(ps++z)) (width j))
        (((p::(ps++z)).length-1)/2) s).mpr (by
        refine ⟨j,by simp at hj ⊢; omega,keep,?_⟩
        intro a ha
        cases h : cand cfg i p.dir (p::(ps++z)) (width a) with
        | none => rfl
        | some r =>
          exact False.elim (no ⟨p,_,rfl,a,by dsimp [width] at *; omega,by simp [h]⟩))
      rw [next_display,scan]; rfl
#print axioms step_race

/-- 只沿旧输入可达的已确认起点查询；新输入仅提供候选，不向它询问赢家。 -/
def racesAlong (cfg : SegRuleConfig) (i : Nat) (xs ys : List (Pen P)) : Nat → Prop
  | 0 => False
  | fuel+1 => match nextSegment cfg i xs with
    | none => False
    | some s => s.endedBy.isSome = true ∧ (smaller cfg i ys s ∨
      racesAlong cfg (i+(3+s.more.length)) (xs.drop (3+s.more.length)) (ys.drop (3+s.more.length)) fuel)

theorem walk_race (cfg : SegRuleConfig) (i f g : Nat) {xs ys : List (Pen P)}
    (hp : xs <+: ys) (hfg : f ≤ g) :
    (confirmed (walkWith (nextSegment cfg) i xs f) <+:
      confirmed (walkWith (nextSegment cfg) i ys g)) ↔ ¬ racesAlong cfg i xs ys f := by
  induction f generalizing i xs ys g with
  | zero => simp [confirmed,walkWith,racesAlong]
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      cases hx : nextSegment cfg i xs with
      | none => simp [confirmed,walkWith,racesAlong,hx]
      | some s =>
        by_cases hs : s.endedBy.isSome = true
        · have iff := step_race cfg i hp s hs hx
          by_cases hy : nextSegment cfg i ys = some s
          · have no := iff.mp hy
            simpa [confirmed,walkWith,racesAlong,hx,hy,hs,no] using
              ih (i+(3+s.more.length)) g (hp.drop (3+s.more.length)) (by omega)
          · have yes : smaller cfg i ys s := by by_contra hn; exact hy (iff.mpr hn)
            cases he : nextSegment cfg i ys with
            | none => simp [confirmed,walkWith,racesAlong,hx,he,hs,yes]
            | some r =>
              have ne : s ≠ r := by rintro rfl; contradiction
              cases hr : r.endedBy.isSome <;> simp [confirmed,walkWith,racesAlong,hx,he,hs,hr,yes,ne]
        · simp [confirmed,walkWith,racesAlong,hx,hs]
#print axioms walk_race

theorem S3 (cfg : SegRuleConfig) (pens : List (Pen P)) (k : Nat) :
    (¬ confirmed (segmentTrace cfg (pens.take k) 0) <+: confirmed (segmentTrace cfg pens 0)) ↔
      racesAlong cfg 0 (pens.take k) pens (pens.take k).length := by
  have hp := List.take_prefix k pens
  simpa [segmentTrace,original_walk] using not_congr (walk_race cfg 0 _ _ hp hp.length_le)
#print axioms S3
end FM33.Stable
