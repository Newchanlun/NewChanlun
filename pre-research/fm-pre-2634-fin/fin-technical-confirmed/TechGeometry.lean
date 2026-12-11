module
public import Window
import Mathlib.Tactic
set_option linter.unusedSimpArgs false
namespace FinTechnical
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Dynamics
open Chan.Defs.Signal
open Chan.Proofs.CenterBasics ChanLab.Signal ConfirmedTick
@[expose] public section
abbrev S := Seg ℚ
def Forward (s : S) := if s.dir=.up then s.entry<s.exit else s.exit<s.entry
def Link (s t : S) := s.dir ≠ t.dir ∧ s.exit=t.entry
structure Shape (xs : List S) : Prop where
  moves : ∀ s ∈ xs, Forward s
  links : xs.IsChain Link

theorem seedAtPrice {a b c : S} {v : ℚ}
    (ha : a.range.lo ≤ v ∧ v ≤ a.range.hi)
    (hb : b.range.lo ≤ v ∧ v ≤ b.range.hi)
    (hc : c.range.lo ≤ v ∧ v ≤ c.range.hi) :
    (seedBounds a b c).1 ≤ (seedBounds a b c).2 :=
  (max_le (max_le ha.1 hb.1) hc.1).trans (le_min (le_min ha.2 hb.2) hc.2)

theorem four {a b c d : S} (ab : Link a b) (bc : Link b c) (cd : Link c d)
    (mb : Forward b) (mc : Forward c) :
    (seedBounds a b c).1 ≤ (seedBounds a b c).2 ∨
    (seedBounds b c d).1 ≤ (seedBounds b c d).2 := by
  obtain ⟨_,h0⟩ := ab
  obtain ⟨diff,h1⟩ := bc
  obtain ⟨_,h2⟩ := cd
  have hA := a.exitInside
  have hB := b.entryInside
  have hBe := b.exitInside
  have hC := c.entryInside
  have hCe := c.exitInside
  have hD := d.entryInside
  by_cases hit : c.range.lo ≤ b.entry ∧ b.entry ≤ c.range.hi
  · exact Or.inl (seedAtPrice (h0 ▸ hA) hB hit)
  · refine Or.inr (seedAtPrice (v:=c.exit) ?_ hCe (by rw [h2]; exact hD))
    cases db : b.dir <;> cases dc : c.dir <;> simp [Forward,db,dc] at mb mc diff
    all_goals
      by_cases lo : c.range.lo ≤ b.entry
      · have hh : c.range.hi < b.entry := lt_of_not_ge (fun hh => hit ⟨lo,hh⟩)
        constructor <;> linarith [hC.1,hC.2,hCe.1,hCe.2,hBe.1,hBe.2,hB.1,hB.2]
      · constructor <;> linarith [hC.1,hC.2,hCe.1,hCe.2,hBe.1,hBe.2,hB.1,hB.2]

theorem linkAt {xs : List S} (sh : Shape xs) (i : Nat) {a b : S}
    (ha : xs[i]?=some a) (hb : xs[i+1]?=some b) : Link a b := by
  obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact List.isChain_iff_getElem.mp sh.links i hi

theorem shortLead {xs : List S} (sh : Shape xs) {i j : Nat}
    (seed : firstSeedIn xs i xs.length = some j) : j ≤ i + 1 := by
  obtain ⟨_,room,_,early⟩ := firstSeedIn_some_info seed
  by_contra! far
  have e (k : Nat) (hk : k≤3) := List.getElem?_eq_getElem (l:=xs) (i:=i+k) (by omega)
  have e0 := List.getElem?_eq_getElem (l:=xs) (i:=i) (by omega)
  have e1 := e 1 (by decide); have e2 := e 2 (by decide); have e3 := e 3 (by decide)
  have alt := four (linkAt sh i e0 e1) (linkAt sh (i+1) e1 e2) (linkAt sh (i+2) e2 e3)
    (sh.moves _ (List.mem_of_getElem? e1)) (sh.moves _ (List.mem_of_getElem? e2))
  rcases alt with h|h
  · have no := early i le_rfl (by omega); simp [CanSeedCenter,e0,e1,e2,h] at no
  · have no := early (i+1) (by omega) far; simp [CanSeedCenter,e1,e2,e3,h] at no

theorem earlier {p q : Center ℚ} {v x b : S} (side : Dir)
    (vCov : v ∈ p.cover) (xCov : x ∈ p.cover)
    (vx : Link v x) (xb : Link x b) (ba : Link b q.a) (ab : Link q.a q.b)
    (mx : Forward x) (mb : Forward b) (ma : Forward q.a)
    (sep : Separated side p q) (prog : ahead side b.exit b.entry=true) :
    (seedBounds b q.a q.b).1 ≤ (seedBounds b q.a q.b).2 := by
  have both : (p.zZone.hull.contains x.range) ∨ (p.zZone.hull.contains v.range) := by
    by_cases h : x.dir=p.a.dir
    · exact Or.inl (zZone_hull_contains_zSegs _ _ (by simp [Center.zSegs,xCov,h]))
    · have hd : v.dir=p.a.dir := by
        have ne := vx.1; cases ev : v.dir <;> cases ex : x.dir <;> cases ep : p.a.dir <;> simp_all
      exact Or.inr (zZone_hull_contains_zSegs _ _ (by simp [Center.zSegs,vCov,hd]))
  have qa := zZone_hull_contains_zSegs q q.a (by simp [Center.zSegs,Center.cover])
  have ev := v.exitInside; have ex := x.exitInside
  have ee := x.entryInside; have be := b.entryInside; have bx := b.exitInside
  have qe := q.a.exitInside
  have j0 := vx.2; have j1 := xb.2; have j2 := ba.2
  apply seedAtPrice (v:=q.a.exit) _ qe (ab.2 ▸ q.b.entryInside)
  have xd := xb.1; have ad := ba.1
  cases side <;> cases db : b.dir <;> cases dx : x.dir <;> cases da : q.a.dir <;>
    simp_all only [Separated,gapUp,gapDown,Forward,ahead,ite_true,ite_false,reduceCtorEq,
      ↓reduceIte,decide_eq_true_eq,ne_eq,not_false_eq_true,not_true_eq_false]
  all_goals first | linarith | rcases both with H|H <;> constructor <;>
    linarith [H.1,H.2,qa.1,qa.2,ev.1,ev.2,ex.1,ex.2,ee.1,ee.2,be.1,be.2,bx.1,bx.2,qe.1,qe.2]
end
end FinTechnical
