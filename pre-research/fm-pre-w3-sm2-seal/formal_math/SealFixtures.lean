
module
public import Chan.Defs.Signal.RhythmTimeline
public import ChanTest.RhythmWitnesses
@[expose] public section
namespace W
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Signal ChanTest.RhythmWitnesses
set_option maxRecDepth 16384

def block? (xs : List (Seg Nat)) (i j : Nat) (cs : List (Center Nat)) : Option (Finished xs) :=
  if h : (i < j ∧ j ≤ xs.length) ∧
      (∀ z ∈ cs, i ≤ z.start ∧ z.stop ≤ j ∧ xs.extract z.start z.stop = z.cover) ∧
      cs.Pairwise (fun a b => a.stop ≤ b.start) ∧
      (∀ k ∈ List.range j, i ≤ k → k+3 ≤ j → CanSeedCenter xs k = true →
        cs.any (fun z => decide (k < z.stop ∧ z.start < k+3)) = true) then
    some ⟨i,j,h.1,cs,h.2.1,h.2.2.1,h.2.2.2⟩
  else none

def rule (k : Nat) : BlockRule.{0} where
  rank _ _ _ i j := if (i == 0 && j == 8) || (i == 8 && j == 18+k) then some 0 else none
  confirmed _ _ _ _ _ := false

def two? (ps : List Nat) (depth : Nat) (k : Nat := 0) : Option (Decomposition Nat) :=
  let xs := segs ps
  match Center.window? xs 0 3, Center.window? xs 4 7,
      Center.window? xs (8+k) (12+k), Center.window? xs (14+k) (17+k) with
  | some a, some b, some c, some e =>
    match block? xs 0 8 [a,b], block? xs 8 (18+k) [c,e] with
    | some f, some g =>
      let ms : List Nat := [0,8,18+k]
      let fs : List (Finished xs) := [f,g]
      let zs : List (Center Nat) := [a,b,c,e]
      if h : (18+k ≤ xs.length) ∧
          fs.map (fun t => (t.first,t.stop)) = ms.zip ms.tail ∧
          zs.Pairwise (fun x y => x.stop ≤ y.start) ∧
          (∀ z ∈ zs, z.stop ≤ xs.length ∧ xs.extract z.start z.stop = z.cover) ∧
          (∀ z ∈ zs, ∀ i ∈ ms, i ≤ z.start ∨ z.stop ≤ i) ∧
          (∀ t ∈ fs, zs.filter (fun z => decide (t.first ≤ z.start ∧ z.stop ≤ t.stop)) = t.centers) then
        let ledger : StageLedger (rule k) depth xs ms := {
          validMarks := ⟨by simp [ms], by simp [ms, List.isChain_cons_cons] <;> omega, by
            intro i hi; simp [ms] at hi
            rcases hi with rfl | rfl | rfl <;> have := h.1 <;> omega⟩
          price i := DirectedEndpoints.fromSeg xs[i.val]
          legal := by
            intro p hp
            change p ∈ [((0,8),0), ((8,18+k),1)] at hp
            simp at hp; rcases hp with rfl | rfl <;> simp [rule]
          completed := fs
          aligned := h.2.1
          centers := zs
          chronological := h.2.2.1
          actual := h.2.2.2.1
          respectsCuts := h.2.2.2.2.1
          accounts := h.2.2.2.2.2
          origin := 0
          originBounded := Nat.zero_le _ }
        some ⟨depth,rule k,xs,ms,ledger,(fun i => xs[i]?.map Seg.dir),by intros; rfl⟩
      else none
    | _, _ => none
  | _, _, _, _ => none

def priceList (same touch dual : Bool) : List Nat :=
  let left := [32,34,32,34,26,28,26,28,21]
  let right := if same then [23,21,23,16,if touch then 21 else 19,12,14,12,14,8]
    else [24,22,24,22,28,if touch then 24 else 26,32,30,32,30,36]
  let ps := left ++ right
  if dual then ps.map (64-·) else ps

def code : Option Rhythm → Nat
  | none => 0 | some .bottom => 1 | some .middle => 2 | some .top => 3

def cuts (d : Decomposition Nat) := List.range (d.steps.length + 1)

def hits (d : Decomposition Nat) (j : StrengthJudge Nat) : List (Nat × Dir) := do
  let k ← cuts d
  let s ← [Dir.up,.down]
  if firstPointAt d j s k then return (k,s) else []

def oldAt (d : Decomposition Nat) (j : StrengthJudge Nat) (o : Nat) (s : Dir) (c : Nat) :=
  (Decomposition.reorigin? d o).bind fun e => constructionOutcome? e j s c

def rows (d : Decomposition Nat) (j : StrengthJudge Nat) :=
  (cuts d).map fun c => code (rhythmTimeline? d j c)

def bits := [false,true]
def ds : List (Decomposition Nat) := ([0,1] : List Nat).flatMap fun dep => bits.flatMap fun dual =>
  let singles := [(failPrices,8),(completePrices,9),(touchPrices,9)].filterMap fun (ps,k) =>
    hand? (if dual then ps.map (64-·) else ps) k dep
  let pairs := (bits.flatMap fun same => bits.map fun touch => (same,touch)).filterMap fun (s,t) =>
    two? (priceList s t dual) dep (if s then 0 else 1)
  singles ++ pairs

def stats (d : Decomposition Nat) (j : StrengthJudge Nat) : List Bool :=
  let hs := hits d j
  let pairs := hs.zip hs.tail
  [!hs.isEmpty, pairs.any (fun (a,b) => a.1 < b.1 && a.2 == b.2),
   pairs.any (fun (a,b) => a.1 < b.1 && a.2 != b.2),
   pairs.any (fun (a,b) => oldAt d j a.1 a.2 b.1 == some .forming),
   pairs.any (fun (a,b) => (cuts d).any fun k =>
     decide (a.1 < k ∧ k < b.1) &&
     [some ConstructionOutcome.completed,some .failed].contains (oldAt d j a.1 a.2 k))]

def counts (j : StrengthJudge Nat) :=
  (List.range 5).map fun i => ds.countP (fun d => (stats d j)[i]?.getD false)

def transitions (j : StrengthJudge Nat) :=
  ((ds.flatMap fun d => let rs := rows d j; rs.zip rs.tail).eraseDups).mergeSort

end W
