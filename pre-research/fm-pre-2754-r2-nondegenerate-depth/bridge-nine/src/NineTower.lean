module
public import NineGroups
public import ChanLab.Proved.Tower.Prefix
@[expose] public section
namespace Nine
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Path Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws Chan.Proofs.CleanSplit Chan.Proofs.CenterBasics
open Scratch.WF1M9Rev
open ChanLab.Tower
universe u
variable {P : Type u} [LinearOrder P]

abbrev B (p : PastPolicy) : BlockRule.{u} := trendTypeRuleWith ⟨.openEnd,p⟩ bingRule1

theorem groupWins {p : PastPolicy} {xs : List (Seg P)} {k i e : Nat} {q : List Nat} {w : Bool}
    (g : Group (xs:=xs) ⟨.openEnd,p⟩ k i e w q) (lt : i<e) (le : e≤xs.length) :
    winners (B p) k xs q i = [e] ∧ (B p).confirmed k xs q i e = w := by
  have h := g.1
  refine ⟨(onlyEnd _ _ lt le (sc:=0) ?_).2,?_⟩
  · intro j
    simp [B,trendTypeRuleWith,h,eq_comm]
  · simp [B,trendTypeRuleWith,h]

theorem groupShort {xs : List (Seg P)} {k : Nat} (len : xs.length < 3)
    (p : TrendTypeParams) : (trendTypeRuleWith p bingRule1).ends k xs [] 0 = [] := by
  have emp : bingRule1.ends k xs [] 0 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨j,sc⟩ hm
    have hh := mem_ends _ _ _ hm
    have hmin := sameLevel_minThree 1 _ (sameLevel_zero_minThree nullRule) k xs [] 0 j sc hh.2.2
    omega
  have s0 := walkNil _ _ _ _ _ emp
  have w0 : subRun p bingRule1 k xs [] 0 = some ([],true) := by
    cases pc : p.past <;> simp [subRun,pc,s0,afterStart]
  have g0 : ttGroup? p bingRule1 k xs [] 0 = none := by rw [ttGroup?,w0]; rfl
  exact endsNoRank _ _ _ _ _ (fun _ => by simp [trendTypeRuleWith,g0])

theorem carryShort {xs : List (Seg P)} (len : xs.length < 3) (k : Nat) : C.ends k xs [] 0 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨j,sc⟩ hm
  have hh := mem_ends _ _ _ hm
  have hmin := carry_minThree k xs [] 0 j sc hh.2.2
  omega

theorem ascend3 (z : AltSeq P) (d : CoarseDirPolicy) {a b c : Seg P}
    (hl : z.items.length=9)
    (h1 : BlockRule.coarsen z.items 0 3 d = some a)
    (h2 : BlockRule.coarsen z.items 3 6 d = some b)
    (h3 : BlockRule.coarsen z.items 6 9 d = some c) :
    (Stage.bottom z).ascend d [0,3,6,9] = some ([0,3,6,9],⟨[a,b,c],[0,3,6,9]⟩) := by
  simp only [Stage.ascend,Stage.bottom,hl]
  change (List.mapM (fun (p : Nat × Nat) => BlockRule.coarsen z.items p.1 p.2 d) [(0,3),(3,6),(6,9)]).bind
    (fun bs => some ([0,3,6,9],(⟨bs,[0,3,6,9]⟩ : Stage P))) = _
  simp [List.mapM_cons,h1,h2,h3]

theorem ascend2 (z : AltSeq P) (d : CoarseDirPolicy) {a b : Seg P}
    (hl : z.items.length=9)
    (h1 : BlockRule.coarsen z.items 0 3 d = some a) (h2 : BlockRule.coarsen z.items 3 6 d = some b) :
    (Stage.bottom z).ascend d [0,3,6] = some ([0,3,6],⟨[a,b],[0,3,6]⟩) := by
  simp only [Stage.ascend,Stage.bottom,hl]
  change (List.mapM (fun (p : Nat × Nat) => BlockRule.coarsen z.items p.1 p.2 d) [(0,3),(3,6)]).bind
    (fun bs => some ([0,3,6],(⟨bs,[0,3,6]⟩ : Stage P))) = _
  simp [List.mapM_cons,h1,h2]

theorem confYes {r : BlockRule.{u}} {k : Nat} {xs : List (Seg P)} {p : List Nat} {i j : Nat}
    (hw : winners r k xs p i = [j]) (hc : r.confirmed k xs p i j=true) :
    confirmedWalk r k xs p i = j :: confirmedWalk r k xs (i::p) j := by
  rw [confirmedWalk]; split
  · rename_i j' he; simp_all
  · rename_i he; exact False.elim (he j hw)
theorem confNo {r : BlockRule.{u}} {k : Nat} {xs : List (Seg P)} {p : List Nat} {i j : Nat}
    (hw : winners r k xs p i = [j]) (hc : r.confirmed k xs p i j=false) :
    confirmedWalk r k xs p i = [] := by
  rw [confirmedWalk]; split
  · rename_i j' he; simp_all
  · rfl
theorem confNil {r : BlockRule.{u}} {k : Nat} {xs : List (Seg P)} {p : List Nat} {i : Nat}
    (he : r.ends k xs p i = []) : confirmedWalk r k xs p i = [] := by
  rw [confirmedWalk]
  have h : winners r k xs p i = [] := by simp [winners,he]
  split
  · rename_i j e; simp_all
  · rfl
end Nine
