import ChanLab.Proved.Tower.StructuralStopLoss
import ChanLab.Proved.Tower.RuleComparison
import Chan.Proofs.CarryNineBasics
import Chan.Proofs.CenterBasics
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.CanonicalTowerExistence

namespace AfterBreak
open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level
open Chan.Proofs.CanonicalTower Chan.Proofs.CenterBasics Chan.Proofs.CarryNineBasics
open Chan.Proofs.InterfaceLaws ChanLab.Tower
abbrev rule := carryNineRule CarryNineParams.default
variable {P : Type} [LinearOrder P]

/-- s 是当前未发块的首核，b 是第一片不与其相交的下标。 -/
structure Broken (xs : List (Seg P)) (i s b : Nat) (z : Center P) : Prop where
  seed : firstSeedFrom xs i = some s
  win : Center.window? xs s b = some z
  gap : ∃ v, xs[b]? = some v ∧ ¬ z.extendsWith v
  early : b < s+9

theorem no_rejoin {xs ys : List (Seg P)} {i s b : Nat} {z : Center P}
    (h : Broken xs i s b z) (pre : xs <+: ys) {m : Nat} (hm : b < m) :
    Center.window? ys s m = none := by
  obtain ⟨v,hv,ng⟩ := h.gap
  have lt := (List.getElem?_eq_some_iff.mp hv).1
  exact window?_none_of_not_extendsWith ((window?_prefix pre lt.le).trans h.win)
    ((getElem?_of_prefix pre lt).symm.trans hv) ng hm

/-- 这不是原生七个前窗的扫描：旧窗、起点 b 唯一，后面只考查 b 以后的第一个核。 -/
def Eligible (xs : List (Seg P)) (i s b : Nat) (z : CoreHull P) (m : Nat) : Prop :=
  s+4 ≤ b ∧ ∃ n next, firstSeedFrom xs b = some n ∧ Center.window? xs n m = some next ∧
    m ≤ n+9 ∧ (relPos z next.zZone = .expansionUp ∨ relPos z next.zZone = .expansionDown) ∧
    blockExtWithin 9 (xs.extract i m) = true

theorem eligible_iff (zz : Zigzag P) {i s b m : Nat} {z : Center P}
    (h : Broken zz.toAltSeq.items i s b z) (past : List Nat) :
    Eligible zz.toAltSeq.items i s b z.zZone m ↔
      carryClass CarryNineParams.default zz.toAltSeq.items past i m = some 1 := by
  let xs := zz.toAltSeq.items
  obtain ⟨v,hv,ng⟩ := h.gap
  constructor
  · rintro ⟨ge,n,next,hs,hw,hl,ex,budget⟩
    have hex : expandsWith z next = true := by rcases ex with eq | eq <;> simp [expandsWith,eq]
    have hbn := (firstSeedFrom_info hs).1
    obtain ⟨_,_,hmin,hlen,_⟩ := window?_info hw
    exact carryClass_eq_one_of_pullback h.seed h.early h.win hv ng (by omega) hlen
      (earlyTimingPullback_true_of_post_center_zigzag ge h.early h.win hv ng hs hw hl hex) budget
  · intro hc
    have h9 := no_rejoin h (List.prefix_refl _) h.early
    obtain ⟨s',hs',alts⟩ := carryNine_upgrade_cases _ hc
    rw [carrySeed?_default,h.seed] at hs'
    cases hs'
    rcases alts with ⟨_,hw,_⟩ | ⟨pb,budget⟩
    · rw [h9] at hw; contradiction
    obtain ⟨_,old,next,d,k,n,wo,_,td,fs,wn,ln,ex⟩ :=
      earlyTimingPullback_implies_third_and_zZone_expansion pb
    have hd := (departureIndex?_eq_some_iff old d _ k).mpr td
    have eq : old.stop = b := by
      rcases lt_trichotomy old.stop b with lt|eq|gt
      · have no := departureIndex?_none_of_longer_window wo h.win lt d (t := xs.length)
        change old.departureIndex? d (xs.take xs.length) = none at no
        simp only [List.take_length] at no
        rw [hd] at no; contradiction
      · exact eq
      · rw [no_rejoin h (List.prefix_refl _) gt] at wo; contradiction
    have dep := zigzag_departureIndex?_eq_stop_sub_one zz wo hd
    have st := (window?_info wo).1
    have hk : k+1 = b := by omega
    rw [eq,h.win] at wo
    cases wo
    rw [hk] at fs
    have hn := (window?_info wn).1
    have hm := (window?_info wn).2.1
    change next.start + next.cover.length = m at hm
    exact ⟨by omega,n,next,fs,wn,by omega,ex,budget⟩

private theorem score2_wins {xs : List (Seg P)} {i m : Nat} {past : List Nat}
    (hs : carryScore CarryNineParams.default xs past i m = some 2) :
    winners rule 0 xs past i = [m] := by
  obtain ⟨lo,hi⟩ := carryNine_contracts CarryNineParams.default 0 xs past i m (by simp [carryNineRule,hs])
  have pref : rule.preferred 0 xs past i m = true := by
    unfold BlockRule.preferred
    simp only [rule,carryNineRule,hs,lo,hi,and_self,decide_true,Bool.true_and]
    apply List.all_eq_true.mpr
    intro e he
    exact decide_eq_true (carryScore_le_two (mem_ends _ 0 xs he).2.2)
  have mem := ranked_mem rule lo hi (k := 0) (p := past) hs
  have hw : m ∈ winners rule 0 xs past i :=
    List.mem_map.mpr ⟨(m,2),List.mem_filter.mpr ⟨mem,pref⟩,rfl⟩
  obtain ⟨w,eq⟩ := List.length_eq_one_iff.mp (show (winners rule 0 xs past i).length = 1 by
    simpa [winners] using carry_det 0 xs past i (List.ne_nil_of_mem mem))
  rw [eq,List.mem_singleton] at hw
  simpa [hw] using eq

theorem first_receipt (zz : Zigzag P) {i s b m : Nat} {z : Center P}
    (h : Broken zz.toAltSeq.items i s b z) (past : List Nat) :
    (confirmedWalk rule 0 zz.toAltSeq.items past i).head? = some m ↔
      Eligible zz.toAltSeq.items i s b z.zZone m ∧
      ∀ t < m, ¬ Eligible zz.toAltSeq.items i s b z.zZone t := by
  let xs := zz.toAltSeq.items
  have ec := fun t => eligible_iff (m := t) zz h past
  constructor
  · intro first
    rcases confirmedWalk_cases rule 0 xs past i with nil | ⟨j,_,ok,cons⟩
    · rw [nil] at first; contradiction
    rw [cons] at first
    have jm := Option.some.inj first
    subst j
    have cap : atCarryCap CarryNineParams.default xs i m = false := by
      unfold atCarryCap
      rw [carrySeed?_default,h.seed]
      by_cases eq : m = s+9
      · subst m
        simpa using no_rejoin h (List.prefix_refl _) h.early
      · simp [eq]
    change (carryScore CarryNineParams.default xs past i m == some 2 || _ && atCarryCap _ xs i m && _) = true at ok
    simp only [cap,Bool.and_false,Bool.false_and,Bool.or_false,beq_iff_eq] at ok
    rcases carryScore_default_cases ok with a | ⟨hc,ht | ⟨_,prior⟩⟩
    · omega
    · contradiction
    · exact ⟨(ec _).mpr hc,fun t lt et => prior t lt ((ec _).mp et)⟩
  · rintro ⟨hit,prior⟩
    obtain ⟨t,le,hc,hs,_⟩ := exists_min_upgrade_score_two ((ec _).mp hit)
    have eq : t = m := le_antisymm le (not_lt.mp (fun lt => prior t lt ((ec t).mpr hc)))
    subst t
    change carryScore CarryNineParams.default xs past i m = some 2 at hs
    have yes : rule.confirmed 0 xs past i m = true := by simp [rule,carryNineRule,hs]
    change (confirmedWalk rule 0 xs past i).head? = some m
    rw [confirmedWalk]
    split
    · rename_i j hw
      rw [score2_wins hs] at hw
      have := List.cons.inj hw
      obtain ⟨rfl,_⟩ := this
      simp [yes]
    · rename_i bad
      exact (bad _ (score2_wins hs)).elim

theorem ordinary_not_published {xs : List (Seg P)} {i s b : Nat} {z : Center P}
    (h : Broken xs i s b z) (past : List Nat) :
    rule.rank 0 xs past i b = some 0 ∧ rule.confirmed 0 xs past i b = false := by
  obtain ⟨v,hv,hno⟩ := h.gap
  obtain ⟨ge,le⟩ := window?_le_len h.win
  have cls : carryClass CarryNineParams.default xs past i b = some 0 := by
    rw [carryClass_default_at_seed h.seed]
    simp [le,ge,earlyTimingPullback_false_at_window h.win,h.win,hv,hno,not_le_of_gt h.early]
  have rank : carryScore CarryNineParams.default xs past i b = some 0 := by simp [carryScore,cls]
  have nb : b ≠ s+9 := ne_of_lt h.early
  simp [rule,carryNineRule,rank,atCarryCap,carrySeed?_default,h.seed,nb]

end AfterBreak
