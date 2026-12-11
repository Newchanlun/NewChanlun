import ReversalResult
import CenterPrefix
import Chan.Proofs.CanonicalTowerBase
import Chan.Proofs.InterfaceLaws
namespace Forward
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower ChanLab.Signal ChanLab.Tower Reversal
set_option maxHeartbeats 0
set_option maxRecDepth 200000

local instance : DecidableEq (Stage ℚ) := fun ⟨x,r⟩ ⟨y,t⟩ =>
  if h : x = y ∧ r = t then isTrue (by rcases h with ⟨rfl,rfl⟩; rfl)
  else isFalse (by rintro ⟨⟩; exact h ⟨rfl,rfl⟩)
def up0 : Stage ℚ := ⟨d1.steps,row⟩
theorem asc0 : (Stage.bottom base).ascend dir (0 :: confirmedRow R 0 base.items) =
    some (0 :: confirmedRow R 0 base.items,up0) := by decide +kernel
theorem has0 : confirmedRow R 0 base.items ≠ [] := by decide +kernel
theorem has1 : confirmedRow R 1 up0.items = [8,16] := adjacent.2.2.2.2.2.2.1

/-- 新塔的实际第二个非顶层，与旧塔前 16 段、17 个原始边界及两个确认点逐项相同。 -/
theorem stageOne {b : AltSeq ℚ} (hp : base.items <+: b.items) :
    ∃ (w : LevelTower R dir b) (s : Stage ℚ) (marks : List Nat) (z : Stage ℚ × List Nat)
      (rest : List (Stage ℚ × List Nat)) (top : Stage ℚ),
      canonicalTower? R dir b = some w ∧ w.stages? = some (z :: (s,marks) :: rest,top) ∧
      d1.steps <+: s.items ∧ row <+: s.raw ∧
      marks = 0 :: walkRow R 1 s.items [] 0 ∧ [8,16] <+: confirmedRow R 1 s.items ∧
      [0,8,16] <+: marks := by
  obtain ⟨w,hw,hl,hcuts⟩ := canonicalTower?_isSome R dir carry_det carry_minThree b
  obtain ⟨u,s,ha,hs,pi,pr⟩ := confirmed_upper_prefix (dir:=dir) carryNine_default_interfaceLaws carry_det hp has0
  rw [asc0] at ha
  obtain rfl : up0 = u := congrArg Prod.snd (Option.some.inj ha)
  have hwp := confirmedRow_prefix_walkRow carryNine_default_interfaceLaws carry_det 0 hp
  have ne : walkRow R 0 b.items [] 0 ≠ [] := by
    intro he; rw [he] at hwp; exact has0 (List.prefix_nil.mp hwp)
  have first := canonicalCuts_head (dir:=dir) carry_det b ne
  have hh : (confirmedCuts R dir base)[1]? = some [0,71,141] := by rw [confirmations]; rfl
  obtain ⟨r1,h1,-⟩ := (confirmedCuts_stable carryNine_default_interfaceLaws carry_det hp 1 hh).1
  rw [←hcuts] at first h1
  obtain ⟨r0,rs,hrows⟩ := List.ne_nil_iff_exists_cons.mp (show w.cuts ≠ [] by intro h; simp [h] at first)
  rw [hrows] at first h1
  simp only [List.getElem?_cons_zero,Option.some.injEq] at first
  subst r0
  cases rs with
  | nil => simp at h1
  | cons r rs =>
    have hr := w.realized
    change (realize dir (Stage.bottom b) w.cuts).isSome = true at hr
    rw [hrows] at hr
    cases ha2 : s.ascend dir r with
    | none => simp [realize,hs,ha2] at hr
    | some v =>
      obtain ⟨marks,up⟩ := v
      cases htail : realize dir up rs with
      | none => simp [realize,hs,ha2,htail] at hr
      | some v =>
        obtain ⟨rest,top⟩ := v
        have hstage : w.stages? = some (((Stage.bottom b,0 :: walkRow R 0 b.items [] 0) ::
            (s,marks) :: rest),top) := by simp [LevelTower.stages?,hrows,realize,hs,ha2,htail]
        unfold IsLocalCanonical at hl
        rw [hstage] at hl
        have hdet : DeterministicBlocks R 1 s.items marks = true :=
          List.all_eq_true.mp (Bool.and_eq_true_iff.mp hl).1 ((s,marks),1) (by simp [List.zipIdx_cons])
        obtain ⟨tail,hm,hwalk⟩ := blocks_walk R 1 s.items hdet
        have hmarks := hm.trans (congrArg (0 :: ·) (walkRow_eq_of_walk R 1 s.items hwalk).symm)
        have hc := confirmedRow_mono carryNine_default_interfaceLaws carry_det 1 pi
        have hp' := confirmedRow_prefix_walkRow carryNine_default_interfaceLaws carry_det 1 pi
        rw [has1] at hc hp'
        exact ⟨w,s,marks,_,rest,top,hw,hstage,pi,pr,hmarks,hc,hmarks ▸ List.cons_prefix_cons.mpr ⟨rfl,hp'⟩⟩
end Forward
