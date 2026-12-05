import ChanExplore.NoCapUpperCandidates
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Proofs.Fm10bExpandBranch ChanExplore.NoCapUpper
namespace Independent2477
variable {P : Type _} [LinearOrder P]
-- 这两条辅助引理取自受审候选文件 135 至 174 行。后面的起扫策略恒等为审计新增。
private theorem cand_window_props {xs : List (Seg P)} {i j : Nat} {z : Center P}
    (hw : Center.window? xs i j = some z) :
    z.start = i ∧ z.stop = j ∧ j ≤ xs.length ∧ xs.extract i j = z.cover := by
  unfold Center.window? at hw
  by_cases hgt : j > xs.length
  · simp [hgt] at hw
  · simp only [hgt, ↓reduceIte] at hw
    cases hex : xs.extract i j with
    | nil => simp [hex] at hw
    | cons a l1 =>
      cases l1 with
      | nil => simp [hex] at hw
      | cons b l2 =>
        cases l2 with
        | nil => simp [hex] at hw
        | cons c tail =>
          simp only [hex] at hw
          split at hw
          · split at hw
            · simp at hw; subst hw
              have hlen : (a :: b :: c :: tail).length = j - i := by
                rw [← hex]; simp [List.extract_eq_take_drop]; omega
              have hstop : i + (tail.length + 1 + 1 + 1) = j := by simp at hlen; omega
              exact ⟨rfl, by unfold Center.stop Center.cover; simpa using hstop, by omega, rfl⟩
            · cases hw
          · cases hw

private theorem cand_cover_overlaps {z : Center P} {s : Seg P} (hm : s ∈ z.cover) :
    overlaps z.core s.range := by
  simp only [Center.cover, List.mem_cons] at hm
  rcases hm with heq | heq | heq | hm
  · rw [heq]; unfold overlaps Center.core Center.seedBounds
    rw [max_eq_left (le_trans (le_max_left _ _) (le_max_left _ _)),
        min_eq_left (le_trans (min_le_left _ _) (min_le_left _ _))]; exact z.seed
  · rw [heq]; unfold overlaps Center.core Center.seedBounds
    rw [max_eq_left (le_trans (le_max_right _ _) (le_max_left _ _)),
        min_eq_left (le_trans (min_le_left _ _) (min_le_right _ _))]; exact z.seed
  · rw [heq]; unfold overlaps Center.core Center.seedBounds
    rw [max_eq_left (le_max_right _ _), min_eq_left (min_le_right _ _)]; exact z.seed
  · exact z.extension s hm

private def cross (z : Center P) (l : Seg P) (d : Dir) : Prop :=
  match d with | .up => z.core.hi < l.range.hi | .down => l.range.lo < z.core.lo
private def gap (z : Center P) (l : Seg P) (d : Dir) : Prop :=
  match d with | .up => z.leavesUp l | .down => z.leavesDown l

private theorem third_laws {xs : List (Seg P)} {z : Center P} {k : Nat} {d : Dir} {l b : Seg P}
    (hl : xs[k]? = some l) (hb : xs[k+1]? = some b) (ht : z.thirdAt d xs k = true) :
    k ≤ z.stop ∧ cross z l d := by
  obtain ⟨_,hf⟩ := Bool.and_eq_true_iff.mp ht
  have hf' : z.firstShapeIndex? d xs = some k := beq_iff_eq.mp hf
  have shape := List.find?_some hf'
  have mem := List.mem_of_find?_eq_some hf'
  change k ∈ [z.stop-1,z.stop] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  refine ⟨by omega, ?_⟩
  cases d <;> simp [Center.thirdShapeAt, hl, hb, Center.thirdBuyEvent, Center.thirdSellEvent] at shape <;>
    exact shape.2.2.1

private theorem step_eq {xs : List (Seg P)} {z : Center P} {i j k : Nat} {nxt : Seg P}
    (hw : Center.window? xs i j = some z) (hn : xs[z.stop]? = some nxt)
    (hne : ¬z.extendsWith nxt) (hk : z.stop-1 ≤ k) (allow side : Bool) :
    scanStepCand .fromStop allow side xs z k = scanStepCand .fromCutEnd allow side xs z k := by
  cases hl : xs[k]? with
  | none => simp [scanStepCand,hl]
  | some l =>
    cases hb : xs[k+1]? with
    | none => simp [scanStepCand,hl,hb]
    | some b =>
      simp only [scanStepCand,hl,hb,bind,Option.bind]
      have hthird := @third_laws _ _ _ z k b.dir.flip l b hl hb
      obtain ⟨hi,hj,hlen,hcov⟩ := cand_window_props hw
      have lower : z.start+3 ≤ z.stop := by simp [Center.stop,Center.cover]
      by_cases h1 : k+1 = z.stop
      · have hget : (xs.extract i j)[k-i]? = some l := by
          rw [List.extract_eq_take_drop,List.getElem?_take_of_lt (by omega),List.getElem?_drop]
          have hs : i+(k-i)=k := by omega
          rwa [hs]
        have hm := List.mem_of_getElem? hget
        rw [hcov] at hm
        have hov := cand_cover_overlaps hm
        have hu := le_trans (le_max_right _ _) (le_trans hov (min_le_left _ _))
        have hd := le_trans (le_max_left _ _) (le_trans hov (min_le_right _ _))
        have hu' : ¬ z.leavesUp l := not_lt_of_ge hu
        have hd' : ¬ z.leavesDown l := not_lt_of_ge hd
        cases d : b.dir.flip <;> simp [expSearchStart,hu',hd',h1]
      · by_cases h2 : k = z.stop
        · rw [h2,hn] at hl
          cases hl
          have disj : z.leavesUp nxt ∨ z.leavesDown nxt := by
            by_contra bad
            have bad := not_or.mp bad
            apply hne
            exact max_le (le_min z.core.ordered (le_of_not_gt bad.2))
              (le_min (le_of_not_gt bad.1) nxt.range.ordered)
          cases d : b.dir.flip with
          | up =>
            by_cases hg : z.leavesUp nxt
            · simp [expSearchStart,hg,h2]
            · have hd := disj.resolve_left hg
              have nc : ¬ z.core.hi < nxt.range.hi := not_lt_of_ge ((le_of_lt hd).trans z.core.ordered)
              have ht : z.thirdAt .up xs k = false := by
                cases hh : z.thirdAt .up xs k with
                | false => rfl
                | true => exact (nc ((d ▸ hthird) hh).2).elim
              simp [ht,nc]
          | down =>
            by_cases hg : z.leavesDown nxt
            · simp [expSearchStart,hg,h2]
            · have hu := disj.resolve_right hg
              have nc : ¬ nxt.range.lo < z.core.lo := not_lt_of_ge (z.core.ordered.trans (le_of_lt hu))
              have ht : z.thirdAt .down xs k = false := by
                cases hh : z.thirdAt .down xs k with
                | false => rfl
                | true => exact (nc ((d ▸ hthird) hh).2).elim
              simp [ht,nc]
        · have high : ¬k ≤ z.stop := by omega
          have ht : z.thirdAt b.dir.flip xs k = false := by
            cases hh : z.thirdAt b.dir.flip xs k with
            | false => rfl
            | true => exact (high (hthird hh).1).elim
          simp [ht,gateB,high]

private theorem find_congr {α β : Type _} (xs : List α) {f g : α → Option β}
    (h : ∀ x ∈ xs, f x = g x) : xs.findSome? f = xs.findSome? g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.findSome?_cons,h x (by simp)]
    cases g x <;> simp [ih (fun a ha => h a (by simp [ha]))]

theorem start_eq (cp : ClosurePolicy) (side : Bool) (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    scanHitCand? .fromStop cp side xs seed req = scanHitCand? .fromCutEnd cp side xs seed req := by
  unfold scanHitCand?
  cases hw : Center.window? xs seed (seed + extRun xs seed) with
  | none => rfl
  | some z =>
    cases hn : xs[z.stop]? with
    | none => simp [hn]
    | some nxt =>
      by_cases hne : z.extendsWith nxt
      · simp only [bind,Option.bind,hn,decide_eq_true hne,↓reduceIte]
      · simp only [bind,Option.bind,hn,decide_eq_false hne,Bool.false_eq_true,↓reduceIte]
        have go (a : Bool) := find_congr ((List.range (xs.length-(z.stop-1))).map (z.stop-1+·))
          (f := scanStepCand .fromStop a side xs z) (g := scanStepCand .fromCutEnd a side xs z) (by
            intro k hk
            obtain ⟨v,_,e⟩ := List.mem_map.mp hk
            exact step_eq hw hn hne (by omega) a side)
        cases cp <;> simp only [go]

theorem start_online_eq (cp : ClosurePolicy) (side : Bool) (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    onlineScanHitCand? .fromStop cp side xs seed req = onlineScanHitCand? .fromCutEnd cp side xs seed req := by
  simp only [onlineScanHitCand?,start_eq]
#print axioms start_eq
#print axioms start_online_eq
end Independent2477
