import TickCover
import Chan.Proofs.LevelTowerBasics
import Chan.Proofs.RealEndpoints
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.LevelTowerBasics Chan.Proofs.RealEndpoints
namespace RawCover
universe u
variable {P : Type u} [LinearOrder P]

def pack (a : Cell P) (ss : List (Seg P)) : Cell P :=
  (hullInterval a.1 (ss.map Seg.range), ss.foldl (fun s b => s.join b.source) a.2)

theorem compact {ts : List (Tick P)} (ss : List (Seg P)) (a : Cell P)
    (h : CellRow ts (a::ss.map shape)) : Exact ts (pack a ss) := by
  induction ss generalizing a with
  | nil => exact h.1 a List.mem_cons_self
  | cons b bs ih =>
    have hb := h.1 (shape b) (by simp)
    have join := h.2.rel
    change a.2.last = b.source.first at join
    have left : a.2.first ≤ b.source.first := a.2.ordered.trans join.le
    have right : a.2.last ≤ b.source.last := join.le.trans b.source.ordered
    have eb := exactMerge (h.1 a List.mem_cons_self) hb left right
      (fun _ _ l r => (lt_trans l r).ne join)
    apply ih (merge a (shape b))
    constructor
    · intro x hx; rcases List.mem_cons.mp hx with rfl|hm
      · exact eb
      · exact h.1 x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
    · rcases List.isChain_cons.mp h.2.tail with ⟨hf,ht⟩
      apply List.isChain_cons.mpr
      refine ⟨?_,ht⟩
      intro x hx
      exact (mergedLast (a:=a) (b:=shape b) right).trans (hf x hx)

theorem rowExtract {ts : List (Tick P)} {xs : List (Seg P)}
    (h : CellRow ts (xs.map shape)) (i j : Nat) :
    CellRow ts ((xs.extract i j).map shape) := by
  rw [List.extract_eq_take_drop,List.map_take,List.map_drop]
  exact ⟨fun x hx => h.1 x (List.mem_of_mem_drop (List.mem_of_mem_take hx)),(h.2.drop i).take _⟩

theorem coarsened {ts : List (Tick P)} {xs : List (Seg P)}
    (row : CellRow ts (xs.map shape)) {dir : CoarseDirPolicy} {i j} {s : Seg P}
    (h : BlockRule.coarsen xs i j dir = some s) : Exact ts (shape s) := by
  have sub := rowExtract row i j
  unfold BlockRule.coarsen at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i a tail he
  cases h
  rw [he] at sub
  exact compact tail (shape a) sub

theorem stageExact {r : BlockRule.{u}} {b : AltSeq P} {ts : List (Tick P)}
    (row : CellRow ts (b.items.map shape)) (t : LevelTower r .firstSegment b)
    {levels top} (hl : t.stages? = some (levels,top)) {stage}
    (hs : stage ∈ levels.map Prod.fst ++ [top]) {s : Seg P} (hm : s ∈ stage.items) :
    Exact ts (shape s) := by
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hm
  obtain ⟨len,_⟩ := tower_allStages_base_endpoints t hl stage hs
  apply coarsened row
  apply stage_segment_eq_direct_coarsen t hl hs
  · exact List.getElem?_eq_some_iff.mpr ⟨hi,he⟩
  · exact List.getElem?_eq_getElem (by omega)
  · exact List.getElem?_eq_getElem (by omega)

theorem extractedExact {r : BlockRule.{u}} {b : AltSeq P} {ts : List (Tick P)}
    (row : CellRow ts (b.items.map shape)) (t : LevelTower r .firstSegment b) (k : Nat)
    (cert) {d : Decomposition P} (hx : Decomposition.ofTowerStage? t k cert = some d)
    {s : Seg P} (hm : s ∈ d.steps) : Exact ts (shape s) := by
  unfold Decomposition.ofTowerStage? at hx
  split at hx <;> try contradiction
  rename_i levels top hs
  split at hx <;> try contradiction
  rename_i stage marks ht
  split at hx <;> try contradiction
  cases hx
  apply stageExact row t hs (stage:=stage) _ hm
  split at ht
  · cases ht; simp
  · obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp ht
    have member := List.mem_map_of_mem (f:=Prod.fst) (List.getElem_mem hi)
    rw [eq] at member
    exact List.mem_append_left _ member

def closedBase (ts : List (Tick P)) (ht : Increasing ts) : AltSeq P :=
  let all := (tickBase.build ⟨ts,ht⟩).seq
  ⟨all.items.dropLast, all.alternating.prefix (List.dropLast_prefix _)⟩
theorem sealed (ts : List (Tick P)) (ht : Increasing ts) :
    CellRow ts ((closedBase ts ht).items.map shape) := by
  have row := allTicks ts ht
  change CellRow ts (((tickBase.build ⟨ts,ht⟩).seq.items.dropLast).map shape)
  rw [List.map_dropLast]
  exact ⟨fun x hx => row.1 x (List.mem_of_mem_dropLast hx),row.2.prefix (List.dropLast_prefix _)⟩
end RawCover
