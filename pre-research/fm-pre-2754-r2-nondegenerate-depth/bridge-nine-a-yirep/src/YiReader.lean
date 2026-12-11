module
public import YiAlignment
public import YiGeometry
@[expose] public section
namespace Yi
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Order Chan.Defs.Path
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws Chan.Proofs.CleanSplit Chan.Proofs.CenterBasics
open Scratch.W5M9
universe u
variable {P : Type u} [LinearOrder P]

theorem leadConfirmed (sub : BlockRule.{u}) (xs : List (Seg P)) (f : Nat) (q : List Nat) (a : Nat) :
    ∀ v ∈ subBlocksAux (ruleBing sub) 0 xs f q a,
      (ruleBing sub).confirmed 0 xs v.2.2 v.1 v.2.1 = true := by
  induction f generalizing q a with
  | zero => simp [subBlocksAux]
  | succ f ih =>
    cases h : firstSeedFrom xs a with
    | none => simp [subBlocksAux,leadNextNone sub h]
    | some s =>
      have le := (firstSeedFrom_info h).1
      rw [subBlocksAux,leadNext sub h]
      simp only [show a<s+3 by omega,ite_true,List.mem_cons]
      intro v hv
      rcases hv with rfl|hv
      · simp [ruleBing,sameLevelSearchLeadRule,h]
      · exact ih _ _ _ hv

abbrev R (p : TrendTypeParams) (sub : BlockRule.{u}) := trendTypeRuleWith p (ruleBing sub)

/-- 两个相继的可搜索子块足以令当前三段成为已关闭且已确认的乙盘整；终结子块可带前导。 -/
theorem readAndAdvance (zz : Zigzag P) (p : TrendTypeParams) (hp : p.units = .rep)
    (sub : BlockRule.{u}) {i : Nat} (hi : i ∈ subRow (R p sub) 0 zz.val.items)
    (seed : CanSeedCenter zz.val.items i = true)
    (next : ∃ t, i+3 ≤ t ∧ CanSeedCenter zz.val.items t = true) :
    let xs := zz.val.items
    (i+3 ∈ subRow (R p sub) 0 xs) ∧
    (∀ c ∈ subRow (R p sub) 0 xs, i<c → i+3≤c) ∧
    trendTypeAt? p (ruleBing sub) 0 xs i = some (.consolidation,i+3,true) ∧
    (R p sub).confirmed 0 xs [] i (i+3) = true := by
  let xs := zz.val.items
  have hisub := rowSubset p hp (ruleBing sub) 0 xs hi
  have h1 := Nine.firstOfSeed seed
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp (firstSeedFrom_info h1).2.1
  obtain ⟨t,h2⟩ := existsFirst next
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (firstSeedFrom_info h2).2.1
  obtain ⟨rest,hrest⟩ := localPair zz sub h1 hz h2 hv (xs.length+1) [] 0 (by dsimp [xs]; omega) hisub
  have rd : trendTypeAt? p (ruleBing sub) 0 xs i = some (.consolidation,i+3,true) := by
    unfold trendTypeAt? unitStream
    rw [hp]; change chainHead? p.requireConn ((reps zz sub (xs.length+1) [] 0).dropWhile _) = _
    rw [hrest,chainHead?,nextNoJoin zz hz h2 hv]
  have subconf : (subBlocks (ruleBing sub) 0 xs).all (fun q => !(decide (q.1 ≤ i+3)) ||
      (ruleBing sub).confirmed 0 xs q.2.2 q.1 q.2.1) = true := by
    apply List.all_eq_true.mpr
    intro q hq; simp [leadConfirmed sub xs _ [] 0 q hq]
  have win (q : List Nat) : subNext? (R p sub) 0 xs q i = some (i+3) := by
    have rr (j : Nat) : (R p sub).rank 0 xs q i j = if j=i+3 then some 0 else none := by
      by_cases hj : j=i+3 <;> simp [R,trendTypeRuleWith,trendTypeEnd?,rd,hj]
    rw [Nine.next_eq,(Nine.onlyEnd _ _ (by omega) (window?_le_len hz).2 rr).2]; rfl
  have hh := Nine.followFrom (R p sub) 0 xs win (xs.length+1) [] 0 (by omega) hi
  refine ⟨hh.1,hh.2,rd,?_⟩
  change trendTypeConfirmed p (ruleBing sub) 0 xs i (i+3) = true
  simpa only [trendTypeConfirmed,rd,beq_self_eq_true,Bool.true_and] using subconf

/-- 正式 Finished 单枢对象与 A 的实际贪心账逐项相等。 -/
theorem bookAt (zz : Zigzag P) {i : Nat} (cs : CanSeedCenter zz.val.items i = true) :
    ∃ (z : Center P) (b : Finished zz.val.items),
      Center.window? zz.val.items i (i+3) = some z ∧ b.first=i ∧ b.stop=i+3 ∧
      b.centers=blockCenters zz.val.items i (i+3) ∧ b.centers=[z] ∧
      classifyTrend b=some .consolidation := by
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp ((canSeedCenter_iff_window3 _ _).1 cs)
  obtain ⟨b,hf,he,hb,hk⟩ := Nine.finishedThree hz
  exact ⟨z,b,hz,hf,he,hb.trans (leadBook zz (Nine.firstOfSeed cs) hz).symm,hb,hk⟩

theorem seeds (zz : Zigzag P) {i : Nat} (hg : NineGeneric zz.val.items i) :
    CanSeedCenter zz.val.items i = true := by
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp hg.nine).1
  exact Nine.seedOfLong hz

theorem coarsened {xs : List (Seg P)} {i : Nat} (hg : NineGeneric xs i) (dir : CoarseDirPolicy) :
    ∃ a b c : Seg P, BlockRule.coarsen xs i (i+3) dir = some a ∧
      BlockRule.coarsen xs (i+3) (i+6) dir = some b ∧
      BlockRule.coarsen xs (i+6) (i+9) dir = some c ∧ CanSeedCenter [a,b,c] 0 = true ∧
      ∃ w : Finished [a,b,c], w.first=0 ∧ w.stop=3 ∧ classifyTrend w=some .consolidation := by
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp hg.nine).1
  have hc : cleanNineAt xs i = true := by
    simp [cleanNineAt,hg.nine,Nine.seedOfLong hv,hg.seed3,hg.seed6]
  obtain ⟨a,b,c,ha,hb,hc,hh,hw⟩ := cleanNine_coarsen_upper_seeds xs (i:=i) le_rfl hc dir
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp hw
  obtain ⟨w,hf,he,_,hk⟩ := Nine.finishedThree (s:=0) hz
  exact ⟨a,b,c,ha,hb,hc,hh,w,hf,he,hk⟩
end Yi
