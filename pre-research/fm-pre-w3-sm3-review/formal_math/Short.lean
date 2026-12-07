module
public import ChanTest.RhythmTimelineWitnesses
public import Policy
@[expose] public section
namespace Short
open Chan.Defs Chan.Defs.Signal Chan.Defs.Level Chan.Defs.Alt Chan.Defs.Center
open ChanTest.RhythmWitnesses AuditPolicy
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
namespace W17
def xs := segs [32, 34, 32, 34, 26, 28, 26, 28, 21, 23, 21, 23, 28, 30, 28, 30, 35, 33]
def zs := [(0, 3), (4, 7), (8, 11), (12, 15)].filterMap fun (a,b) => Center.window? xs a b
def block (i a b : Nat) (h : (a < b ∧ b ≤ xs.length))
    (locality : ∀ z ∈ (zs.drop i).take 2, a ≤ z.start ∧ z.stop ≤ b ∧ xs.extract z.start z.stop = z.cover)
    (order : ((zs.drop i).take 2).Pairwise (fun x y => x.stop ≤ y.start))
    (cover : ∀ k ∈ List.range b, a ≤ k → k+3 ≤ b → CanSeedCenter xs k = true →
      ((zs.drop i).take 2).any (fun z => decide (k < z.stop ∧ z.start < k+3)) = true) :
    Finished xs := ⟨a,b,h,_,locality,order,cover⟩
def rule : BlockRule.{0} where
  rank _ _ _ i k := if [(0, 8), (8, 16)].contains (i,k) then some 0 else none
  confirmed _ _ _ _ _ := false
def path : Decomposition Nat :=
  ⟨0,rule,xs,[0, 8, 16],⟨by decide,fun i => DirectedEndpoints.fromSeg xs[i.val],by decide,
    [block 0 0 8 (by decide) (by decide) (by decide) (by decide),block 2 8 16 (by decide) (by decide) (by decide) (by decide)],by decide,zs,by decide,by decide,by decide,by decide,0,by decide⟩,fun i => xs[i]?.map Seg.dir,fun _ _ => rfl⟩
theorem split : rhythmTimeline? .latestActive path j 17 = some .top ∧
    readP .unionLatest path j 17 = some .top ∧ readP .unionOldCenter path j 17 = some .bottom := by decide +kernel
end W17
namespace W29
def xs := segs [32, 34, 32, 34, 26, 28, 26, 28, 21, 23, 21, 23, 28, 30, 28, 30, 35, 33, 35, 33, 28, 26, 28, 26, 21, 24, 22, 24, 20, 21]
def zs := [(0, 3), (4, 7), (8, 11), (12, 15), (16, 19), (20, 23), (24, 28)].filterMap fun (a,b) => Center.window? xs a b
def block (i a b : Nat) (h : (a < b ∧ b ≤ xs.length))
    (locality : ∀ z ∈ (zs.drop i).take 2, a ≤ z.start ∧ z.stop ≤ b ∧ xs.extract z.start z.stop = z.cover)
    (order : ((zs.drop i).take 2).Pairwise (fun x y => x.stop ≤ y.start))
    (cover : ∀ k ∈ List.range b, a ≤ k → k+3 ≤ b → CanSeedCenter xs k = true →
      ((zs.drop i).take 2).any (fun z => decide (k < z.stop ∧ z.start < k+3)) = true) :
    Finished xs := ⟨a,b,h,_,locality,order,cover⟩
def rule : BlockRule.{0} where
  rank _ _ _ i k := if [(0, 8), (8, 16), (16, 24)].contains (i,k) then some 0 else none
  confirmed _ _ _ _ _ := false
def path : Decomposition Nat :=
  ⟨0,rule,xs,[0, 8, 16, 24],⟨by decide,fun i => DirectedEndpoints.fromSeg xs[i.val],by decide,
    [block 0 0 8 (by decide) (by decide) (by decide) (by decide),block 2 8 16 (by decide) (by decide) (by decide) (by decide),block 4 16 24 (by decide) (by decide) (by decide) (by decide)],by decide,zs,by decide,by decide,by decide,by decide,0,by decide⟩,fun i => xs[i]?.map Seg.dir,fun _ _ => rfl⟩
theorem split : rhythmTimeline? .latestActive path j 29 = some .top ∧
    readP .unionLatest path j 29 = some .bottom ∧ readP .unionOldCenter path j 29 = some .top ∧
    rhythmAnchor? .latestActive path j 29 = some 16 ∧
    choose .unionLatest path j 29 = some (8,.up) ∧
    (path.reorigin? 24).any (fun e => constructionOutcome? e j .up 29 == some .failed) = true := by decide +kernel
end W29
end Short
