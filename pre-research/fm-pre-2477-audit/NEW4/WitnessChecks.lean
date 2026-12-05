import ChanExplore.NoCapUpperWitnesses
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.Fm10bExpandBranch ChanExplore.NoCapUpper
namespace Independent2477

def top0 {r : BlockRule.{0}} {base : AltSeq Int} (t : LevelTower r .firstSegment base) : Bool :=
  match t.stages? with
  | none => false
  | some (levels, top) => levels.zipIdx.all (fun e =>
      DeterministicBlocks r e.2 e.1.1.items e.1.2) && (r.ends levels.length top.items [] 0).isEmpty
def direct {r : BlockRule.{0}} {base : AltSeq Int} (t : LevelTower r .firstSegment base) := do
  let ms ← t.cuts.head?
  (ms.zip ms.tail).mapM fun (i,j) => BlockRule.coarsen base.items i j .firstSegment
def detail (xs : List (Seg Int)) (h : ScanHit Int) :=
  (h.branch == .viaExpand, h.k, h.z.stop, h.cutEnd, h.hasExp, CanSeedCenter xs h.z.stop,
   firstSeedFrom xs (h.k+1), hasSameSideExpansionAfter xs h.z h.side h.k)
def info (ys : List (Seg Int)) := do
  let s ← firstSeedFrom ys 0
  return (s, pullbackDep? ys s, (scanHitB? ys s false).map (detail ys),
    (onlineScanHitB? ys s false).map fun (t,h) => (t, detail (ys.take t) h))
example : (polyI ps_SL0_b1_exp).length = 21 ∧
    Alternating (polyI ps_SL0_b1_exp) ∧ Joined (polyI ps_SL0_b1_exp) :=
  ⟨rfl, zigzag_alt_and_joined zig_SL0_b1_exp⟩
example : ValidDecomp tower_SL0_b1_exp = true ∧ IsLocalCanonical tower_SL0_b1_exp = true ∧ top0 tower_SL0_b1_exp = true := by decide +kernel
example : level1Of tower_SL0_b1_exp = direct tower_SL0_b1_exp := by rfl
#eval ("SL0_b1_exp", (direct tower_SL0_b1_exp).bind info)
example : (polyI ps_SL0_b2_b3_exp).length = 21 ∧
    Alternating (polyI ps_SL0_b2_b3_exp) ∧ Joined (polyI ps_SL0_b2_b3_exp) :=
  ⟨rfl, zigzag_alt_and_joined zig_SL0_b2_b3_exp⟩
example : ValidDecomp tower_SL0_b2_b3_exp = true ∧ IsLocalCanonical tower_SL0_b2_b3_exp = true ∧ top0 tower_SL0_b2_b3_exp = true := by decide +kernel
example : level1Of tower_SL0_b2_b3_exp = direct tower_SL0_b2_b3_exp := by rfl
#eval ("SL0_b2_b3_exp", (direct tower_SL0_b2_b3_exp).bind info)
example : (polyI ps_SL0_b2_some).length = 21 ∧
    Alternating (polyI ps_SL0_b2_some) ∧ Joined (polyI ps_SL0_b2_some) :=
  ⟨rfl, zigzag_alt_and_joined zig_SL0_b2_some⟩
example : ValidDecomp tower_SL0_b2_some = true ∧ IsLocalCanonical tower_SL0_b2_some = true ∧ top0 tower_SL0_b2_some = true := by decide +kernel
example : level1Of tower_SL0_b2_some = direct tower_SL0_b2_some := by rfl
#eval ("SL0_b2_some", (direct tower_SL0_b2_some).bind info)
example : (polyI ps_SL0_b1_third).length = 21 ∧
    Alternating (polyI ps_SL0_b1_third) ∧ Joined (polyI ps_SL0_b1_third) :=
  ⟨rfl, zigzag_alt_and_joined zig_SL0_b1_third⟩
example : ValidDecomp tower_SL0_b1_third = true ∧ IsLocalCanonical tower_SL0_b1_third = true ∧ top0 tower_SL0_b1_third = true := by decide +kernel
example : level1Of tower_SL0_b1_third = direct tower_SL0_b1_third := by rfl
#eval ("SL0_b1_third", (direct tower_SL0_b1_third).bind info)
example : (polyI ps_NC_b1_strict_exp).length = 44 ∧
    Alternating (polyI ps_NC_b1_strict_exp) ∧ Joined (polyI ps_NC_b1_strict_exp) :=
  ⟨rfl, zigzag_alt_and_joined zig_NC_b1_strict_exp⟩
example : ValidDecomp tower_NC_b1_strict_exp = true ∧ IsLocalCanonical tower_NC_b1_strict_exp = true ∧ top0 tower_NC_b1_strict_exp = true := by decide +kernel
example : level1Of tower_NC_b1_strict_exp = direct tower_NC_b1_strict_exp := by rfl
#eval ("NC_b1_strict_exp", (direct tower_NC_b1_strict_exp).bind info)
example : (polyI ps_NC_b1_any_b2).length = 39 ∧
    Alternating (polyI ps_NC_b1_any_b2) ∧ Joined (polyI ps_NC_b1_any_b2) :=
  ⟨rfl, zigzag_alt_and_joined zig_NC_b1_any_b2⟩
example : ValidDecomp tower_NC_b1_any_b2 = true ∧ IsLocalCanonical tower_NC_b1_any_b2 = true ∧ top0 tower_NC_b1_any_b2 = true := by decide +kernel
example : level1Of tower_NC_b1_any_b2 = direct tower_NC_b1_any_b2 := by rfl
#eval ("NC_b1_any_b2", (direct tower_NC_b1_any_b2).bind info)
example : (polyI ps_NC_b2_some).length = 50 ∧
    Alternating (polyI ps_NC_b2_some) ∧ Joined (polyI ps_NC_b2_some) :=
  ⟨rfl, zigzag_alt_and_joined zig_NC_b2_some⟩
example : ValidDecomp tower_NC_b2_some = true ∧ IsLocalCanonical tower_NC_b2_some = true ∧ top0 tower_NC_b2_some = true := by decide +kernel
example : level1Of tower_NC_b2_some = direct tower_NC_b2_some := by rfl
#eval ("NC_b2_some", (direct tower_NC_b2_some).bind info)
example : (polyI ps_NC_b1_strict_third).length = 63 ∧
    Alternating (polyI ps_NC_b1_strict_third) ∧ Joined (polyI ps_NC_b1_strict_third) :=
  ⟨rfl, zigzag_alt_and_joined zig_NC_b1_strict_third⟩
example : ValidDecomp tower_NC_b1_strict_third = true ∧ IsLocalCanonical tower_NC_b1_strict_third = true ∧ top0 tower_NC_b1_strict_third = true := by decide +kernel
example : level1Of tower_NC_b1_strict_third = direct tower_NC_b1_strict_third := by rfl
#eval ("NC_b1_strict_third", (direct tower_NC_b1_strict_third).bind info)
example : (polyI ps_NC_b3_third).length = 43 ∧
    Alternating (polyI ps_NC_b3_third) ∧ Joined (polyI ps_NC_b3_third) :=
  ⟨rfl, zigzag_alt_and_joined zig_NC_b3_third⟩
example : ValidDecomp tower_NC_b3_third = true ∧ IsLocalCanonical tower_NC_b3_third = true ∧ top0 tower_NC_b3_third = true := by decide +kernel
example : level1Of tower_NC_b3_third = direct tower_NC_b3_third := by rfl
#eval ("NC_b3_third", (direct tower_NC_b3_third).bind info)
example : (polyI ps_C9_b1_strict_exp).length = 49 ∧
    Alternating (polyI ps_C9_b1_strict_exp) ∧ Joined (polyI ps_C9_b1_strict_exp) :=
  ⟨rfl, zigzag_alt_and_joined zig_C9_b1_strict_exp⟩
example : ValidDecomp tower_C9_b1_strict_exp = true ∧ IsLocalCanonical tower_C9_b1_strict_exp = true ∧ top0 tower_C9_b1_strict_exp = true := by decide +kernel
example : level1Of tower_C9_b1_strict_exp = direct tower_C9_b1_strict_exp := by rfl
#eval ("C9_b1_strict_exp", (direct tower_C9_b1_strict_exp).bind info)
example : (polyI ps_C9_b3_exp).length = 46 ∧
    Alternating (polyI ps_C9_b3_exp) ∧ Joined (polyI ps_C9_b3_exp) :=
  ⟨rfl, zigzag_alt_and_joined zig_C9_b3_exp⟩
example : ValidDecomp tower_C9_b3_exp = true ∧ IsLocalCanonical tower_C9_b3_exp = true ∧ top0 tower_C9_b3_exp = true := by decide +kernel
example : level1Of tower_C9_b3_exp = direct tower_C9_b3_exp := by rfl
#eval ("C9_b3_exp", (direct tower_C9_b3_exp).bind info)
example : (polyI ps_C9_b2_some).length = 46 ∧
    Alternating (polyI ps_C9_b2_some) ∧ Joined (polyI ps_C9_b2_some) :=
  ⟨rfl, zigzag_alt_and_joined zig_C9_b2_some⟩
example : ValidDecomp tower_C9_b2_some = true ∧ IsLocalCanonical tower_C9_b2_some = true ∧ top0 tower_C9_b2_some = true := by decide +kernel
example : level1Of tower_C9_b2_some = direct tower_C9_b2_some := by rfl
#eval ("C9_b2_some", (direct tower_C9_b2_some).bind info)
example : (polyI ps_C9_b1_strict_third).length = 62 ∧
    Alternating (polyI ps_C9_b1_strict_third) ∧ Joined (polyI ps_C9_b1_strict_third) :=
  ⟨rfl, zigzag_alt_and_joined zig_C9_b1_strict_third⟩
example : ValidDecomp tower_C9_b1_strict_third = true ∧ IsLocalCanonical tower_C9_b1_strict_third = true ∧ top0 tower_C9_b1_strict_third = true := by decide +kernel
example : level1Of tower_C9_b1_strict_third = direct tower_C9_b1_strict_third := by rfl
#eval ("C9_b1_strict_third", (direct tower_C9_b1_strict_third).bind info)
example : (polyI ps_C9_b3_third).length = 44 ∧
    Alternating (polyI ps_C9_b3_third) ∧ Joined (polyI ps_C9_b3_third) :=
  ⟨rfl, zigzag_alt_and_joined zig_C9_b3_third⟩
example : ValidDecomp tower_C9_b3_third = true ∧ IsLocalCanonical tower_C9_b3_third = true ∧ top0 tower_C9_b3_third = true := by decide +kernel
example : level1Of tower_C9_b3_third = direct tower_C9_b3_third := by rfl
#eval ("C9_b3_third", (direct tower_C9_b3_third).bind info)
end Independent2477
