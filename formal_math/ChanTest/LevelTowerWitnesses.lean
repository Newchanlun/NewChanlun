module

public import Chan.Proofs.CanonicalTowerHistory
public import Chan.Proofs.CutChainBasics
public import Chan.Proofs.CleanSplitBase
public import Chan.Proofs.InterfaceLaws

public section

namespace ChanTest.LevelTowerWitnesses

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.CanonicalTower

abbrev policy := CoarseDirPolicy.firstSegment
abbrev exactTriples := sameLevelRule 1 (sameLevelRule 0 noCapRule)

def reportedBase : AltSeq Nat := ⟨prices [5,6,0,2,1], by decide +kernel⟩

/-- 票面的具体折线从 0 无候选、从 1 有候选；现式接受空塔，旧式拒绝这座塔。 -/
theorem reported_prices_top_checks :
    (sameLevelRule 0 noCapRule).ends 0 reportedBase.items [] 0 = [] ∧
    (sameLevelRule 0 noCapRule).ends 0 reportedBase.items [] 1 = [(4,0)] ∧
    IsLocalCanonical (emptyTower (sameLevelRule 0 noCapRule) policy reportedBase) = true ∧
    History.IsLegacyAllStartsCanonical (emptyTower (sameLevelRule 0 noCapRule) policy reportedBase) = false :=
  by decide +kernel

def confirmationOmitted : BlockRule.{0} where
  rank := exactTriples.rank
  confirmed k xs past i j := (k != 0) && exactTriples.confirmed k xs past i j

def alternating9 : AltSeq Nat :=
  ⟨prices ((List.range 10).map (· % 2)), by decide +kernel⟩
def alternating12 : AltSeq Nat :=
  ⟨prices ((List.range 13).map (· % 2)), by decide +kernel⟩

private def twoRows (r : BlockRule.{0}) (b : AltSeq Nat) (lo hi : CutChain b.items.length)
    (hn : ∀ p ∈ [lo,hi].zip [hi], ∀ j ∈ p.2.marks, j ∈ p.1.marks)
    (ha : ∀ row ∈ [lo,hi], row.anchoredZero)
    (hr : (realize policy (Stage.bottom b) [lo.marks,hi.marks]).isSome = true) :
    LevelTower r policy b := ⟨⟨[lo,hi],hn⟩,ha,hr⟩

def confirmationTower : LevelTower confirmationOmitted policy alternating9 :=
  twoRows confirmationOmitted alternating9
    ⟨[0,3,6,9], by decide, by decide, by decide +kernel⟩
    ⟨[0,9], by decide, by decide, by decide +kernel⟩
    (by decide) (by decide) (by decide +kernel)

@[expose] public def firstFlag (r : BlockRule.{0}) (t : LevelTower r policy alternating9)
    (k : Nat) : Option Bool := do
  let (levels,_) ← t.stages?
  let (s,cuts) ← levels[k]?
  let j ← cuts[1]?
  some (r.confirmed k s.items [] 0 j)

open Chan.Proofs.InterfaceLaws in
private theorem confirmation_omitted_interface : InterfaceLaws confirmationOmitted := by
  apply interfaceLaws_of_clauses
  · exact sameLevel_contracts 1 _ (sameLevel_contracts 0 _ nocap_contracts)
  · exact sameLevel_seeded 1 _ (sameLevel_seeded 0 _ nocap_seeded)
  · intro A B _ _ k xs f past i j
    obtain ⟨hr,hc⟩ := sameLevel_orderInvariant 1 _
      (sameLevel_orderInvariant 0 _ nocap_orderInvariant) k xs f past i j
    exact ⟨hr, by simp only [confirmationOmitted, hc]⟩
  · intro A _ k xs past i j
    obtain ⟨hr,hc⟩ := sameLevel_mirrorInvariant 1 _
      (sameLevel_mirrorInvariant 0 _ nocap_mirrorInvariant) k xs past i j
    exact ⟨hr, by simp only [confirmationOmitted, hc]⟩
  · intro A _ k xs ys past i j h pre
    change ((k != 0) && exactTriples.confirmed k xs past i j) = true at h
    obtain ⟨hk,hc⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨ha,hb,hr,hb',hc'⟩ := sameLevel_stable 1 _
      (sameLevel_stable 0 _ nocap_stable) k xs ys past i j hc pre
    exact ⟨ha,hb,hr,hb',by simp [confirmationOmitted, hk, hc']⟩

/-- 在两层局部规范塔上，上一级块可返回已确认，而其首个下级子块未确认。 -/
theorem confirmation_flag_not_inherited :
    InterfaceLaws confirmationOmitted ∧ IsLocalCanonical confirmationTower = true ∧
    firstFlag confirmationOmitted confirmationTower 0 = some false ∧
    firstFlag confirmationOmitted confirmationTower 1 = some true :=
  ⟨confirmation_omitted_interface, by decide +kernel⟩

def rightmostTower : LevelTower exactTriples policy alternating12 :=
  twoRows exactTriples alternating12
    ⟨[0,3,6,9,12], by decide, by decide, by decide +kernel⟩
    ⟨[0,9], by decide, by decide, by decide +kernel⟩
    (by decide) (by decide) (by decide +kernel)

def rowLastBlock (row : List Nat) : Option (Nat × Nat) := (row.zip row.tail).getLast?

/-- 各层各自取最右完成块，可以得到互不包含的两个块。 -/
theorem rightmost_completed_blocks_disjoint :
    IsLocalCanonical rightmostTower = true ∧
    rightmostTower.cuts.map rowLastBlock = [some (9,12), some (0,9)] :=
  by decide +kernel

def freeExtension : BlockRule.{0} where
  rank _ xs _ i j :=
    if i+3 ≤ j && j ≤ xs.length && CanSeedCenter xs i then some (j-i) else none
  confirmed _ _ _ _ _ := false

open Chan.Proofs.InterfaceLaws in
private theorem free_extension_interface : InterfaceLaws freeExtension := by
  apply interfaceLaws_of_clauses
  · intro A _ k xs past i j h
    have hr : i+3 ≤ j ∧ j ≤ xs.length ∧ CanSeedCenter xs i = true := by
      simpa [freeExtension, and_assoc] using h
    exact ⟨by omega,hr.2.1⟩
  · intro A _ k xs past i j h
    have hr : i+3 ≤ j ∧ j ≤ xs.length ∧ CanSeedCenter xs i = true := by
      simpa [freeExtension, and_assoc] using h
    exact ⟨hr.1, List.any_eq_true.mpr ⟨0,List.mem_range.mpr (by omega),by simpa using hr.2.2⟩⟩
  · intro A B _ _ k xs f past i j
    simp [freeExtension, Chan.Proofs.CleanSplit.canSeedCenter_mapEmb]
  · intro A _ k xs past i j
    simp [freeExtension, Chan.Proofs.CleanSplit.canSeedCenter_dual]
  · intro A _ k xs ys past i j h pre
    simp [freeExtension] at h

def groupedThree : LevelTower freeExtension policy alternating12 :=
  twoRows freeExtension alternating12
    ⟨[0,3,6,12], by decide, by decide, by decide +kernel⟩
    ⟨[0,12], by decide, by decide, by decide +kernel⟩
    (by decide) (by decide) (by decide +kernel)

def groupedFour : LevelTower freeExtension policy alternating12 :=
  twoRows freeExtension alternating12
    ⟨[0,4,8,12], by decide, by decide, by decide +kernel⟩
    ⟨[0,12], by decide, by decide, by decide +kernel⟩
    (by decide) (by decide) (by decide +kernel)

/-- 同一十二段可形成两棵满覆盖合法树；它们的底层切点不同，且规则在此不满足界 10。 -/
theorem distinct_full_legal_trees :
    InterfaceLaws freeExtension ∧ ValidDecomp groupedThree = true ∧ ValidDecomp groupedFour = true ∧
    groupedThree.cuts = [[0,3,6,12],[0,12]] ∧
    groupedFour.cuts = [[0,4,8,12],[0,12]] ∧
    groupedThree.cuts ≠ groupedFour.cuts ∧
    CarryBounded freeExtension 10 0 alternating12.items [] 0 = false :=
  ⟨free_extension_interface, by decide +kernel⟩

private def flat : Seg Nat :=
  Seg.ofBounds .up ⟨0,1,by decide⟩ ⟨0,1,by decide⟩ 0 1 (by decide) (by decide)

/-- 任给进位界，固定的自由延伸规则都在同值域的长段列上违反该界。 -/
theorem free_extension_no_uniform_bound (bound : Nat) : ¬ CarryBoundedProp freeExtension bound := by
  intro hb
  let xs := flat :: flat :: flat :: List.replicate (bound+1) flat
  have hl : xs.length = 3 + (bound+1) := by simp [xs]; omega
  have seed : CanSeedCenter xs 0 = true := rfl
  have hr : freeExtension.rank 0 xs [] 0 xs.length = some xs.length := by
    have h3 : 3 ≤ xs.length := by omega
    simp [freeExtension, h3, seed]
  have hm := ranked_mem freeExtension (by omega : 0 < xs.length) (Nat.le_refl _) hr
  have hall := List.all_eq_true.mp (hb 0 xs [] 0) (xs.length,xs.length) hm
  have hx : xs.extract 0 xs.length = xs := by simp
  have he := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hall).2 0
    (List.mem_range.mpr (by simpa [hx] using (show 0 < xs.length by omega)))
  have run : extRun xs 0 = xs.length := by
    change 3 + ((List.replicate (bound+1) flat).takeWhile
      (fun s => decide (Chan.Defs.Order.overlaps flat.range s.range))).length = xs.length
    rw [List.takeWhile_replicate, ite_eq_left (by decide)]
    simp [hl]
  simp [hx, run] at he
  omega

def soleSegment : AltSeq Nat := ⟨prices [0,1], by decide⟩

def singletonRule : BlockRule.{0} where
  rank _ xs _ i j := if j = i+1 ∧ j ≤ xs.length then some 0 else none
  confirmed _ _ _ _ _ := false

def soleRow : CutChain soleSegment.items.length :=
  ⟨[0,1], by decide, by decide, by decide⟩

private theorem ascend_one_repeats :
    (Stage.bottom soleSegment).ascend policy [0,1] =
      some ([0,1], Stage.bottom soleSegment) := rfl

private theorem geometry_repeats (n : Nat) :
    realize policy (Stage.bottom soleSegment) (List.replicate n [0,1]) =
      some (List.replicate n (Stage.bottom soleSegment,[0,1]),Stage.bottom soleSegment) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, realize, ascend_one_repeats, ih]

def repeatSingleton (n : Nat) : LevelTower singletonRule policy soleSegment := by
  refine ⟨⟨List.replicate n soleRow, ?_⟩, ?_, ?_⟩
  · intro p hp
    have ha : p.1 = soleRow := List.eq_of_mem_replicate (List.of_mem_zip hp).1
    have hb : p.2 = soleRow :=
      List.eq_of_mem_replicate (List.mem_of_mem_tail (List.of_mem_zip hp).2)
    simp [ha,hb]
  · intro row h
    simp [List.eq_of_mem_replicate h, soleRow, CutChain.anchoredZero]
  · simp [soleRow, geometry_repeats]

/-- 只用一个底层段即可反复上升：对任意高度，复用同一切点行能得到该高度的合法塔。 -/
theorem fixed_singleton_unbounded (n : Nat) :
    (repeatSingleton n).cuts.length = n ∧ ValidDecomp (repeatSingleton n) = true := by
  have hg : (repeatSingleton n).stages? =
      some (List.replicate n (Stage.bottom soleSegment,[0,1]),Stage.bottom soleSegment) := by
    simp [LevelTower.stages?, LevelTower.cuts, repeatSingleton, soleRow, geometry_repeats]
  constructor
  · simp [LevelTower.cuts, repeatSingleton]
  rw [ValidDecomp, hg]
  simp only [List.all_eq_true]
  intro e he
  have h := List.mk_mem_zipIdx_iff_getElem?.mp he
  have h' : e.1 = (Stage.bottom soleSegment,[0,1]) :=
    List.eq_of_mem_replicate (List.mem_of_getElem? h)
  simp [h', singletonRule, soleSegment, Stage.bottom, prices]

private theorem singleton_det : DeterministicRule singletonRule := by
  intro A _ k xs past i ends h
  apply det_at singletonRule k xs past i ?_ h
  intro j l hj hl
  obtain ⟨_,hj,_,_,_⟩ := pref_info singletonRule hj
  obtain ⟨_,hl,_,_,_⟩ := pref_info singletonRule hl
  have eqj : j = i+1 := by
    by_cases e : j = i+1
    · exact e
    · simp [singletonRule, e] at hj
  have eql : l = i+1 := by
    by_cases e : l = i+1
    · exact e
    · simp [singletonRule, e] at hl
  simp [eqj,eql]

private theorem no_singleton_run (rows : List (List Nat)) (k : Nat) :
    ¬ Run singletonRule policy k (Stage.bottom soleSegment) rows := by
  induction rows generalizing k with
  | nil =>
    intro h
    cases h with
    | top h =>
      have hn : singletonRule.ends 0 soleSegment.items [] 0 ≠ [] := by decide
      exact hn h
  | cons row rows ih =>
    intro h
    cases h with
    | next ha hd tail =>
      have hdet : DeterministicBlocks singletonRule k (Stage.bottom soleSegment).items [0,1] = true := by
        change DeterministicBlocks singletonRule 0 (Stage.bottom soleSegment).items [0,1] = true
        decide
      have lc := unique_local_row singletonRule k (Stage.bottom soleSegment).items hd hdet
      have erow : row = [0,1] := by
        simpa [lc, Stage.bottom, soleSegment, prices] using
          (ascend_info (Stage.bottom soleSegment) _ _ _ ha).2
      rw [erow, ascend_one_repeats] at ha
      cases ha
      exact ih _ tail

/-- 只要求规则级唯一占优时，单段规则不停粗化，在这个固定的有限基底上没有局部规范塔。 -/
theorem deterministic_without_local_existence :
    DeterministicRule singletonRule ∧ ¬ Nonempty (LocalCanonicalDecomp singletonRule policy soleSegment) := by
  refine ⟨singleton_det, ?_⟩
  intro h
  rcases h with ⟨t⟩
  exact no_singleton_run t.val.cuts 0 (run_of_localCanonical t.val t.property.2)

def shiftedBaseTower : LevelTower (sameLevelRule 0 noCapRule) policy alternating9 :=
  History.mkOneRowTower (sameLevelRule 0 noCapRule) policy alternating9
    ⟨[0,3,6,9], by decide, by decide, by decide +kernel⟩ (by decide) (by decide +kernel)

@[expose] public def restartFirstEnds {r : BlockRule.{0}} {b : AltSeq Nat}
    (t : LevelTower r policy b) (k : Nat) : Option (List (Nat × Nat)) :=
  t.stages?.map (fun (_,top) => r.ends k top.items [] 0)

/-- SameLevel 0 的塔顶在绝对深度 1 停止；固定同一规则重置深度 0 后却会继续成块。 -/
theorem samelevel_unshifted_restart_changes_cuts :
    IsLocalCanonical shiftedBaseTower = true ∧ shiftedBaseTower.cuts = [[0,3,6,9]] ∧
    restartFirstEnds shiftedBaseTower 1 = some [] ∧
    restartFirstEnds shiftedBaseTower 0 = some [(3,0)] :=
  by decide +kernel


def ps : List Nat := [617,616,621,612,623,621,624,607,621,614,619,608,622,612,636,621,641,629,645,643,662,658,659,639,644]
def b : AltSeq Nat := ⟨prices ps, by decide +kernel⟩
def r1 := [0,4,9,14,18,23]
def r2 := [0,18]
def lo : CutChain b.items.length := ⟨r1, by decide, by decide, by decide +kernel⟩
def hi : CutChain b.items.length := ⟨r2, by decide, by decide, by decide +kernel⟩
def tower : LevelTower noCapRule .firstSegment b :=
 ⟨⟨[lo,hi],by decide +kernel⟩,by decide +kernel,by decide +kernel⟩
/-- 手给一条 24 段共端折线并选用不设上限规则，指定两行的塔合法且局部规范。
第一层原始切点为 [0,4,9,14,18,23]；在该层重起，局部切点 [0,4] 对应原始切点 [0,18]，随后停止。 -/
theorem nocap_restart_keeps_suffix_on_joined24 : IsLocalCanonical tower = true ∧ ValidDecomp tower = true ∧
 tower.cuts.drop 1 = [[0,18]] ∧
 (((Stage.bottom b).ascend .firstSegment r1).any fun (_,s) =>
   DeterministicBlocks noCapRule 0 s.items [0,4] &&
   (((Stage.mk s.items (List.range (s.items.length+1))).ascend .firstSegment [0,4]).any
     fun (_,u) => (noCapRule.ends 1 u.items [] 0).isEmpty)) = true := by decide +kernel

open Chan.Proofs.InterfaceLaws

def delayed : BlockRule.{0} where
 rank := exactTriples.rank
 confirmed k xs p i j := (k != 0 || 10 ≤ xs.length) && exactTriples.confirmed k xs p i j

private theorem lawful : InterfaceLaws delayed := by
 apply interfaceLaws_of_clauses
 · exact sameLevel_contracts 1 _ (sameLevel_contracts 0 _ nocap_contracts)
 · exact sameLevel_seeded 1 _ (sameLevel_seeded 0 _ nocap_seeded)
 · intro A B _ _ k xs f p i j
   obtain ⟨hr,hc⟩ := sameLevel_orderInvariant 1 _ (sameLevel_orderInvariant 0 _ nocap_orderInvariant) k xs f p i j
   exact ⟨hr,by simp [delayed,hc]⟩
 · intro A _ k xs p i j
   obtain ⟨hr,hc⟩ := sameLevel_mirrorInvariant 1 _ (sameLevel_mirrorInvariant 0 _ nocap_mirrorInvariant) k xs p i j
   exact ⟨hr,by simp [delayed,hc]⟩
 · intro A _ k xs ys p i j h pre
   obtain ⟨hg,hc⟩ := Bool.and_eq_true_iff.mp h
   obtain ⟨ha,hb,hr,hb',hc'⟩ := sameLevel_stable 1 _ (sameLevel_stable 0 _ nocap_stable) k xs ys p i j hc pre
   refine ⟨ha,hb,hr,hb',?_⟩
   have len := pre.length_le
   have gate : (k != 0 || 10 ≤ ys.length) = true := by
     rcases Bool.or_eq_true_iff.mp hg with hk|hn
     · simp [hk]
     · have : 10 ≤ ys.length := Nat.le_trans (of_decide_eq_true hn) len
       simp [this]
   exact Bool.and_eq_true_iff.mpr ⟨gate,hc'⟩

def reads (n : Nat) : Bool × Bool × Bool := Id.run do
 let xs := prices ((List.range (n+1)).map (·%2))
 let st : Stage Nat := ⟨xs,List.range (n+1)⟩
 let lo := (List.range (n/3+1)).map (3*·)
 let rows := if n < 3 then [] else if n < 9 then [lo] else [lo,[0,9]]
 let some (lv,top) := realize policy st rows | return (false,false,false)
 let canonical := (lv.zipIdx.all fun ((s,c),k) => DeterministicBlocks delayed k s.items c) &&
     (delayed.ends lv.length top.items [] 0).isEmpty
 let low := lo.contains 9 && delayed.confirmed 0 xs [3,0] 6 9
 let high := (rows[1]?).any (fun row => row.contains 9) &&
    (lv[1]?).any (fun (s,_) => delayed.confirmed 1 s.items [] 0 3)
 return (canonical,low,high)
/-- 手给交替折线和延后底层确认的规则，逐一检查 0 至 10 段的局部规范读数。
同一原始切点 9 的接口标志在上层首次报真于第 9 段，在下层首次报真于第 10 段。 -/
theorem confirmed_flag_upper_before_lower :
 (List.range 11).map reads = List.replicate 9 (true,false,false) ++ [(true,false,true),(true,true,true)] := by decide +kernel

end ChanTest.LevelTowerWitnesses
