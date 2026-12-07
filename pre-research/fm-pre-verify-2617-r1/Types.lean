import Lean

import Chan.Proofs.AltBasics

import Chan.Proofs.PenStateMachine

import Chan.Proofs.RhythmBasics

import Chan.Proofs.RhythmBlindDraft

import Chan.Proofs.SmallModelSegs

import ChanTest.PenStateMachineWitnesses

import ChanTest.PenTransitionCounterexamples

import ChanTest.RhythmWitnesses

open Lean Meta Elab Command

def compareExpected (a b : Name) (body : Bool) : MetaM Unit := do
  let x ← getConstInfo a
  let y ← getConstInfo b
  unless x.levelParams.length == y.levelParams.length do throwError "宇宙参数数目不同 {a}"
  let us := x.levelParams.map Level.param
  unless ← isDefEq x.type (y.instantiateTypeLevelParams us) do throwError "类型不同 {a}"
  if body then
    unless ← isDefEq x.value! (y.instantiateValueLevelParams! us) do throwError "定义体不同 {a}"
  logInfo m!"相同 {a} {body}"

namespace Chan.Proofs.AltBasics

open Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Proofs.SymmetryBasics

universe u v w

variable {P : Type u} {Q : Type v} {R : Type w} [LinearOrder P] [LinearOrder Q] [LinearOrder R]

def verify_Seg_withSource (s : Seg P) (sp : Span) : Seg P :=
  ⟨s.dir, s.range, sp, s.entry, s.exit, s.entryInside, s.exitInside⟩

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.Seg.withSource `Chan.Proofs.AltBasics.verify_Seg_withSource true

theorem verify_dir_flip_ne (d : Dir) : d.flip ≠ d := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.dir_flip_ne `Chan.Proofs.AltBasics.verify_dir_flip_ne false

theorem verify_dir_ne_iff_eq_flip (a b : Dir) : a ≠ b ↔ a = b.flip := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.dir_ne_iff_eq_flip `Chan.Proofs.AltBasics.verify_dir_ne_iff_eq_flip false

theorem verify_span_join_comm (a b : Span) : a.join b = b.join a := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.span_join_comm `Chan.Proofs.AltBasics.verify_span_join_comm false

theorem verify_span_join_self (a : Span) : a.join a = a := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.span_join_self `Chan.Proofs.AltBasics.verify_span_join_self false

theorem verify_span_join_covers (a b : Span) :
    (a.join b).first ≤ a.first ∧ a.last ≤ (a.join b).last ∧
      (a.join b).first ≤ b.first ∧ b.last ≤ (a.join b).last := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.span_join_covers `Chan.Proofs.AltBasics.verify_span_join_covers false

theorem verify_dualSeg_dualSeg (s : Seg P) : Seg.mapEmb embUndual (dualSeg (dualSeg s)) = s := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.dualSeg_dualSeg `Chan.Proofs.AltBasics.verify_dualSeg_dualSeg false

theorem verify_dualSeg_priceDir? (s : Seg P) :
    (dualSeg s).priceDir? = s.priceDir?.map Dir.flip := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.dualSeg_priceDir? `Chan.Proofs.AltBasics.verify_dualSeg_priceDir? false

theorem verify_seg_mapEmb_priceDir? (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).priceDir? = s.priceDir? := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.seg_mapEmb_priceDir? `Chan.Proofs.AltBasics.verify_seg_mapEmb_priceDir? false

theorem verify_seg_mapEmb_id (s : Seg P) : Seg.mapEmb embId s = s := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.seg_mapEmb_id `Chan.Proofs.AltBasics.verify_seg_mapEmb_id false

theorem verify_seg_mapEmb_comp (g : OrderEmb Q R) (f : OrderEmb P Q) (s : Seg P) :
    Seg.mapEmb (embComp g f) s = Seg.mapEmb g (Seg.mapEmb f s) := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.seg_mapEmb_comp `Chan.Proofs.AltBasics.verify_seg_mapEmb_comp false

theorem verify_seg_mapEmb_dualSeg (f : OrderEmb P Q) (s : Seg P) :
    dualSeg (Seg.mapEmb f s) = Seg.mapEmb (embDual f) (dualSeg s) := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.seg_mapEmb_dualSeg `Chan.Proofs.AltBasics.verify_seg_mapEmb_dualSeg false

theorem verify_dualSeg_zigStart (s : Seg P) :
    (dualSeg s).zigStart = OrderDual.toDual s.zigStart := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.dualSeg_zigStart `Chan.Proofs.AltBasics.verify_dualSeg_zigStart false

theorem verify_dualSeg_zigEnd (s : Seg P) :
    (dualSeg s).zigEnd = OrderDual.toDual s.zigEnd := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.dualSeg_zigEnd `Chan.Proofs.AltBasics.verify_dualSeg_zigEnd false

theorem verify_seg_mapEmb_zigStart (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).zigStart = f.apply s.zigStart := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.seg_mapEmb_zigStart `Chan.Proofs.AltBasics.verify_seg_mapEmb_zigStart false

theorem verify_seg_mapEmb_zigEnd (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).zigEnd = f.apply s.zigEnd := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.seg_mapEmb_zigEnd `Chan.Proofs.AltBasics.verify_seg_mapEmb_zigEnd false

theorem verify_altSeq_ext {a b : AltSeq P} (h : a.items = b.items) : a = b := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.altSeq_ext `Chan.Proofs.AltBasics.verify_altSeq_ext false

theorem verify_dualAltSeq_length (s : AltSeq P) :
    (dualAltSeq s).items.length = s.items.length := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.dualAltSeq_length `Chan.Proofs.AltBasics.verify_dualAltSeq_length false

theorem verify_altSeq_mapEmb_length (f : OrderEmb P Q) (s : AltSeq P) :
    (AltSeq.mapEmb f s).items.length = s.items.length := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.altSeq_mapEmb_length `Chan.Proofs.AltBasics.verify_altSeq_mapEmb_length false

theorem verify_dualAltSeq_dualAltSeq (s : AltSeq P) :
    AltSeq.mapEmb embUndual (dualAltSeq (dualAltSeq s)) = s := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.dualAltSeq_dualAltSeq `Chan.Proofs.AltBasics.verify_dualAltSeq_dualAltSeq false

theorem verify_altSeq_mapEmb_dualAltSeq (f : OrderEmb P Q) (s : AltSeq P) :
    dualAltSeq (AltSeq.mapEmb f s) = AltSeq.mapEmb (embDual f) (dualAltSeq s) := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.altSeq_mapEmb_dualAltSeq `Chan.Proofs.AltBasics.verify_altSeq_mapEmb_dualAltSeq false

theorem verify_altSeq_adjacent_dir (s : AltSeq P) {i : Nat} {a b : Seg P}
    (ha : s.items[i]? = some a) (hb : s.items[i + 1]? = some b) : b.dir = a.dir.flip := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.altSeq_adjacent_dir `Chan.Proofs.AltBasics.verify_altSeq_adjacent_dir false

theorem verify_altSeq_dir_eq_iff_parity (s : AltSeq P) {i j : Nat} {a b : Seg P}
    (ha : s.items[i]? = some a) (hb : s.items[j]? = some b) :
    a.dir = b.dir ↔ i % 2 = j % 2 := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.altSeq_dir_eq_iff_parity `Chan.Proofs.AltBasics.verify_altSeq_dir_eq_iff_parity false

theorem verify_withSource_dir (s : Seg P) (sp : Span) : (Seg.withSource s sp).dir = s.dir := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.withSource_dir `Chan.Proofs.AltBasics.verify_withSource_dir false

theorem verify_withSource_range (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).range = s.range := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.withSource_range `Chan.Proofs.AltBasics.verify_withSource_range false

theorem verify_withSource_priceDir? (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).priceDir? = s.priceDir? := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.withSource_priceDir? `Chan.Proofs.AltBasics.verify_withSource_priceDir? false

theorem verify_withSource_zig (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).zigStart = s.zigStart ∧ (Seg.withSource s sp).zigEnd = s.zigEnd := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.withSource_zig `Chan.Proofs.AltBasics.verify_withSource_zig false

theorem verify_withSource_alternating (xs : List (Seg P)) (f : Seg P → Span)
    (h : xs.IsChain (fun a b => a.dir ≠ b.dir)) :
    (xs.map fun s => Seg.withSource s (f s)).IsChain (fun a b => a.dir ≠ b.dir) := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.withSource_alternating `Chan.Proofs.AltBasics.verify_withSource_alternating false

theorem verify_withSource_joined (xs : List (Seg P)) (f : Seg P → Span)
    (h : ∀ p ∈ xs.zip xs.tail, p.1.zigEnd = p.2.zigStart) :
    ∀ p ∈ (xs.map fun s => Seg.withSource s (f s)).zip
        (xs.map fun s => Seg.withSource s (f s)).tail, p.1.zigEnd = p.2.zigStart := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.withSource_joined `Chan.Proofs.AltBasics.verify_withSource_joined false

theorem verify_zigStart_mem_range (s : Seg P) :
    s.range.lo ≤ s.zigStart ∧ s.zigStart ≤ s.range.hi := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.zigStart_mem_range `Chan.Proofs.AltBasics.verify_zigStart_mem_range false

theorem verify_zigEnd_mem_range (s : Seg P) :
    s.range.lo ≤ s.zigEnd ∧ s.zigEnd ≤ s.range.hi := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.zigEnd_mem_range `Chan.Proofs.AltBasics.verify_zigEnd_mem_range false

theorem verify_zigzag_adjacent_overlaps (z : Zigzag P) {i : Nat} {a b : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b) :
    overlaps a.range b.range := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.zigzag_adjacent_overlaps `Chan.Proofs.AltBasics.verify_zigzag_adjacent_overlaps false

theorem verify_zigzag_triple_bounds (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) :
    max (max a.range.lo b.range.lo) c.range.lo = max a.range.lo c.range.lo ∧
      min (min a.range.hi b.range.hi) c.range.hi = min a.range.hi c.range.hi := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.zigzag_triple_bounds `Chan.Proofs.AltBasics.verify_zigzag_triple_bounds false

theorem verify_zigzag_triple_overlaps_iff (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) :
    overlapsList a.range [b.range, c.range] ↔ overlaps a.range c.range := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.zigzag_triple_overlaps_iff `Chan.Proofs.AltBasics.verify_zigzag_triple_overlaps_iff false

theorem verify_zigzag_triple_overlaps_iff_up (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) (hup : a.dir = .up) :
    overlapsList a.range [b.range, c.range] ↔ a.range.lo ≤ c.range.hi := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.zigzag_triple_overlaps_iff_up `Chan.Proofs.AltBasics.verify_zigzag_triple_overlaps_iff_up false

theorem verify_zigzag_triple_overlaps_iff_down (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) (hdown : a.dir = .down) :
    overlapsList a.range [b.range, c.range] ↔ c.range.lo ≤ a.range.hi := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.zigzag_triple_overlaps_iff_down `Chan.Proofs.AltBasics.verify_zigzag_triple_overlaps_iff_down false

theorem verify_nonzigzag_endpoint_criterion_fails :
    ∃ (s : AltSeq Nat) (a b c : Seg Nat),
      s.items = [a,b,c] ∧ a.dir = .up ∧
      a.exit = b.entry ∧ b.exit = c.entry ∧
      a.entry < a.exit ∧ b.exit < b.entry ∧ c.entry < c.exit ∧
      a.range.lo < a.entry ∧ a.entry < a.range.hi ∧
      (a.zigEnd ≠ b.zigStart ∨ b.zigEnd ≠ c.zigStart) ∧
      overlapsList a.range [b.range,c.range] ∧ c.exit < a.entry := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.nonzigzag_endpoint_criterion_fails `Chan.Proofs.AltBasics.verify_nonzigzag_endpoint_criterion_fails false

theorem verify_zigzag_canSeed_iff (z : Zigzag P) (i : Nat) :
    Chan.Defs.Center.CanSeedCenter z.toAltSeq.items i = true ↔
      ∃ a c : Seg P, z.val.items[i]? = some a ∧ z.val.items[i+2]? = some c ∧
        (if a.dir = .up then a.zigStart ≤ c.zigEnd
         else c.zigEnd ≤ a.zigStart) := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.zigzag_canSeed_iff `Chan.Proofs.AltBasics.verify_zigzag_canSeed_iff false

theorem verify_zigzag_thirdEvent_iff (z : Zigzag P) (w : Chan.Defs.Center P)
    {i : Nat} {a b : Seg P}
    (ha : z.toAltSeq.items[i]? = some a)
    (hb : z.toAltSeq.items[i+1]? = some b) :
    (w.thirdBuyEvent a b ↔ b.dir = .down ∧ w.core.hi < b.zigEnd) ∧
    (w.thirdSellEvent a b ↔ b.dir = .up ∧ b.zigEnd < w.core.lo) := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.zigzag_thirdEvent_iff `Chan.Proofs.AltBasics.verify_zigzag_thirdEvent_iff false

theorem verify_reindex_source_chronology_and_shape
    (xs : List (Seg P)) (ρ : Nat ↪o Nat) :
    let ys := xs.map (fun s => Seg.withSource s
      ⟨ρ s.source.first, ρ s.source.last, ρ.monotone s.source.ordered⟩)
    (ys.Pairwise (fun a b => a.source.last ≤ b.source.first) ↔
     xs.Pairwise (fun a b => a.source.last ≤ b.source.first)) ∧
    Chan.Proofs.RealEndpoints.SameDirRange ys xs := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.AltBasics.reindex_source_chronology_and_shape `Chan.Proofs.AltBasics.verify_reindex_source_chronology_and_shape false

end Chan.Proofs.AltBasics

namespace Chan.Proofs.PenStateMachine

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order

variable {P : Type _} [LinearOrder P]

def verify_allowed091 : PenOnlineState → PenOnlineState → Bool
  | ⟨.up, .extending⟩, ⟨.up, _⟩ => true
  | ⟨.down, .extending⟩, ⟨.down, _⟩ => true
  | ⟨.up, .forming⟩, ⟨.up, _⟩ => true
  | ⟨.up, .forming⟩, ⟨.down, .extending⟩ => true
  | ⟨.down, .forming⟩, ⟨.down, _⟩ => true
  | ⟨.down, .forming⟩, ⟨.up, .extending⟩ => true
  | _, _ => false

run_cmd liftTermElabM do compareExpected `Chan.Proofs.PenStateMachine.allowed091 `Chan.Proofs.PenStateMachine.verify_allowed091 true

def verify_oneEvent091 (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P) (s : PenOnlineState) : Bool :=
  match (penPivots r bars tie).getLast?, (penPivots r (bars ++ [b]) tie).getLast? with
  | some f, some g =>
    let within := match s.dir, f.kind with
      | .up, .bottom => decide (f.extreme ≤ b.range.lo)
      | .down, .top => decide (b.range.hi ≤ f.extreme)
      | _, _ => true
    (f.center == g.center && (s.phase == .forming || within)) ||
      (s.phase == .forming && g.center + 1 == bars.length)
  | _, _ => false

run_cmd liftTermElabM do compareExpected `Chan.Proofs.PenStateMachine.oneEvent091 `Chan.Proofs.PenStateMachine.verify_oneEvent091 true

theorem verify_code_injective : Function.Injective PenOnlineState.code := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.PenStateMachine.code_injective `Chan.Proofs.PenStateMachine.verify_code_injective false

theorem verify_code_mem (s : PenOnlineState) :
    s.code ∈ [((1 : Int), (0 : Nat)), (1, 1), (-1, 0), (-1, 1)] := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.PenStateMachine.code_mem `Chan.Proofs.PenStateMachine.verify_code_mem false

theorem verify_code_surjective_on :
    ∀ c ∈ [((1 : Int), (0 : Nat)), (1, 1), (-1, 0), (-1, 1)],
      ∃ s : PenOnlineState, s.code = c := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.PenStateMachine.code_surjective_on `Chan.Proofs.PenStateMachine.verify_code_surjective_on false

theorem verify_state_cases (s : PenOnlineState) :
    s = ⟨.up, .forming⟩ ∨ s = ⟨.up, .extending⟩ ∨
      s = ⟨.down, .forming⟩ ∨ s = ⟨.down, .extending⟩ := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.PenStateMachine.state_cases `Chan.Proofs.PenStateMachine.verify_state_cases false

theorem verify_state_reachable (s : PenOnlineState) :
    ∃ bars : List (MergedBar Nat), IsInclusionFree bars ∧
      penOnlineState oldPenRule bars = some s := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.PenStateMachine.state_reachable `Chan.Proofs.PenStateMachine.verify_state_reachable false

theorem verify_state_persists (r : PenRule) (tie : PenTiePolicy) (bars : List (MergedBar P))
    (b : MergedBar P) (hfree : IsInclusionFree (bars ++ [b]))
    (h : (penOnlineState r bars tie).isSome) :
    (penOnlineState r (bars ++ [b]) tie).isSome := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.PenStateMachine.state_persists `Chan.Proofs.PenStateMachine.verify_state_persists false

theorem verify_transition_allowed091 (r : PenRule) (tie : PenTiePolicy) (bars : List (MergedBar P))
    (b : MergedBar P) (hfree : IsInclusionFree (bars ++ [b])) {s t : PenOnlineState}
    (hs : penOnlineState r bars tie = some s)
    (ht : penOnlineState r (bars ++ [b]) tie = some t)
    (hstep : oneEvent091 r tie bars b s = true) : allowed091 s t = true := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.PenStateMachine.transition_allowed091 `Chan.Proofs.PenStateMachine.verify_transition_allowed091 false

theorem verify_transition_from_up_extending (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P) (hfree : IsInclusionFree (bars ++ [b]))
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.up, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t)
    (hstep : oneEvent091 r tie bars b ⟨.up, .extending⟩ = true) : t.dir = .up := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.PenStateMachine.transition_from_up_extending `Chan.Proofs.PenStateMachine.verify_transition_from_up_extending false

theorem verify_transition_from_down_extending (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P) (hfree : IsInclusionFree (bars ++ [b]))
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.down, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t)
    (hstep : oneEvent091 r tie bars b ⟨.down, .extending⟩ = true) : t.dir = .down := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.PenStateMachine.transition_from_down_extending `Chan.Proofs.PenStateMachine.verify_transition_from_down_extending false

theorem verify_transition_realized (s t : PenOnlineState) (hst : allowed091 s t = true) :
    ∃ (bars : List (MergedBar Nat)) (b : MergedBar Nat), IsInclusionFree (bars ++ [b]) ∧
      penOnlineState oldPenRule bars = some s ∧
      penOnlineState oldPenRule (bars ++ [b]) = some t := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.PenStateMachine.transition_realized `Chan.Proofs.PenStateMachine.verify_transition_realized false

end Chan.Proofs.PenStateMachine

namespace Chan.Proofs.PenStateMachine

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order

variable {P : Type _} [LinearOrder P]

theorem verify_transition_from_up_forming_normalized (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.up, .forming⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.down, .forming⟩ := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.PenStateMachine.transition_from_up_forming_normalized `Chan.Proofs.PenStateMachine.verify_transition_from_up_forming_normalized false

theorem verify_transition_from_down_forming_normalized (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.down, .forming⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.up, .forming⟩ := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.PenStateMachine.transition_from_down_forming_normalized `Chan.Proofs.PenStateMachine.verify_transition_from_down_forming_normalized false

theorem verify_transition_from_up_extending_not_down_forming_normalized (r : PenRule)
    (tie : PenTiePolicy) (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.up, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.down, .forming⟩ := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.PenStateMachine.transition_from_up_extending_not_down_forming_normalized `Chan.Proofs.PenStateMachine.verify_transition_from_up_extending_not_down_forming_normalized false

theorem verify_transition_from_down_extending_not_up_forming_normalized (r : PenRule)
    (tie : PenTiePolicy) (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.down, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.up, .forming⟩ := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.PenStateMachine.transition_from_down_extending_not_up_forming_normalized `Chan.Proofs.PenStateMachine.verify_transition_from_down_extending_not_up_forming_normalized false

end Chan.Proofs.PenStateMachine

namespace Chan.Proofs.RhythmBasics

open Chan.Defs.Signal Chan.Defs.Alt

universe u

variable {P : Type u} [LinearOrder P]

def verify_rhythmStep : Rhythm → Rhythm → Bool
  | .bottom, .bottom => true
  | .bottom, .middle => true
  | .top, .top => true
  | .top, .middle => true
  | .middle, .middle => true
  | _, _ => false

run_cmd liftTermElabM do compareExpected `Chan.Proofs.RhythmBasics.rhythmStep `Chan.Proofs.RhythmBasics.verify_rhythmStep true

def verify_thirdOn (d : Decomposition P) (side : Dir) (k : Nat) : Bool :=
  match side with
  | .up => isThirdBuy d k || isPseudoThirdBuy d k
  | .down => isThirdSell d k || isPseudoThirdSell d k

run_cmd liftTermElabM do compareExpected `Chan.Proofs.RhythmBasics.thirdOn `Chan.Proofs.RhythmBasics.verify_thirdOn true

theorem verify_constructionOutcome?_eq_none_iff (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat) :
    constructionOutcome? d judge side cut = none ↔
      cut < d.origin ∨ d.steps.length < cut ∨ firstPoint d judge side d.origin = false := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.RhythmBasics.constructionOutcome?_eq_none_iff `Chan.Proofs.RhythmBasics.verify_constructionOutcome?_eq_none_iff false

theorem verify_constructionOutcome?_origin (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (h : firstPoint d judge side d.origin = true) :
    constructionOutcome? d judge side d.origin = some .forming := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.RhythmBasics.constructionOutcome?_origin `Chan.Proofs.RhythmBasics.verify_constructionOutcome?_origin false

theorem verify_constructionOutcome?_settled (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) {c c' : Nat} (hcc : c ≤ c') (hc' : c' ≤ d.steps.length)
    {o : ConstructionOutcome} (ho : o ≠ .forming)
    (h : constructionOutcome? d judge side c = some o) :
    constructionOutcome? d judge side c' = some o := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.RhythmBasics.constructionOutcome?_settled `Chan.Proofs.RhythmBasics.verify_constructionOutcome?_settled false

theorem verify_inConstruction_iff (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat) :
    inConstruction d judge side cut = true ↔
      constructionOutcome? d judge side cut = some .forming := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.RhythmBasics.inConstruction_iff `Chan.Proofs.RhythmBasics.verify_inConstruction_iff false

theorem verify_inConstruction_of_le (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) {c c' : Nat} (hoc : d.origin ≤ c) (hcc : c ≤ c')
    (h : inConstruction d judge side c' = true) :
    inConstruction d judge side c = true := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.RhythmBasics.inConstruction_of_le `Chan.Proofs.RhythmBasics.verify_inConstruction_of_le false

theorem verify_completed_imp_third (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat)
    (h : constructionOutcome? d judge side cut = some .completed) :
    ∃ k, d.origin ≤ k ∧ k ≤ cut ∧ thirdOn d side k = true := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.RhythmBasics.completed_imp_third `Chan.Proofs.RhythmBasics.verify_completed_imp_third false

theorem verify_failed_imp_third (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat)
    (h : constructionOutcome? d judge side cut = some .failed) :
    ∃ k, d.origin ≤ k ∧ k ≤ cut ∧ thirdOn d side.flip k = true := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.RhythmBasics.failed_imp_third `Chan.Proofs.RhythmBasics.verify_failed_imp_third false

theorem verify_constructionOutcome?_sides_exclusive (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) :
    ¬ ((constructionOutcome? d judge .up cut).isSome ∧
        (constructionOutcome? d judge .down cut).isSome) := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.RhythmBasics.constructionOutcome?_sides_exclusive `Chan.Proofs.RhythmBasics.verify_constructionOutcome?_sides_exclusive false

theorem verify_rhythmAt?_eq_bottom_iff (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) :
    rhythmAt? d judge cut = some .bottom ↔ inConstruction d judge .up cut = true := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.RhythmBasics.rhythmAt?_eq_bottom_iff `Chan.Proofs.RhythmBasics.verify_rhythmAt?_eq_bottom_iff false

theorem verify_rhythmAt?_eq_top_iff (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) :
    rhythmAt? d judge cut = some .top ↔ inConstruction d judge .down cut = true := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.RhythmBasics.rhythmAt?_eq_top_iff `Chan.Proofs.RhythmBasics.verify_rhythmAt?_eq_top_iff false

theorem verify_rhythmAt?_eq_middle_iff (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) :
    rhythmAt? d judge cut = some .middle ↔
      ∃ (side : Dir) (o : ConstructionOutcome),
        constructionOutcome? d judge side cut = some o ∧ o ≠ .forming := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.RhythmBasics.rhythmAt?_eq_middle_iff `Chan.Proofs.RhythmBasics.verify_rhythmAt?_eq_middle_iff false

theorem verify_rhythmAt?_eq_none_iff (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) :
    rhythmAt? d judge cut = none ↔
      constructionOutcome? d judge .up cut = none ∧
        constructionOutcome? d judge .down cut = none := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.RhythmBasics.rhythmAt?_eq_none_iff `Chan.Proofs.RhythmBasics.verify_rhythmAt?_eq_none_iff false

theorem verify_rhythmAt?_origin_bottom_iff (d : Decomposition P) (judge : StrengthJudge P) :
    rhythmAt? d judge d.origin = some .bottom ↔ firstPoint d judge .up d.origin = true := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.RhythmBasics.rhythmAt?_origin_bottom_iff `Chan.Proofs.RhythmBasics.verify_rhythmAt?_origin_bottom_iff false

theorem verify_rhythmAt?_origin_top_iff (d : Decomposition P) (judge : StrengthJudge P) :
    rhythmAt? d judge d.origin = some .top ↔ firstPoint d judge .down d.origin = true := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.RhythmBasics.rhythmAt?_origin_top_iff `Chan.Proofs.RhythmBasics.verify_rhythmAt?_origin_top_iff false

theorem verify_rhythmAt?_isSome_of_le (d : Decomposition P) (judge : StrengthJudge P)
    {c c' : Nat} (hcc : c ≤ c') (hc' : c' ≤ d.steps.length)
    (h : (rhythmAt? d judge c).isSome) : (rhythmAt? d judge c').isSome := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.RhythmBasics.rhythmAt?_isSome_of_le `Chan.Proofs.RhythmBasics.verify_rhythmAt?_isSome_of_le false

theorem verify_rhythm_step (d : Decomposition P) (judge : StrengthJudge P) {c : Nat}
    {a b : Rhythm} (ha : rhythmAt? d judge c = some a)
    (hb : rhythmAt? d judge (c + 1) = some b) : rhythmStep a b = true := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.RhythmBasics.rhythm_step `Chan.Proofs.RhythmBasics.verify_rhythm_step false

theorem verify_rhythm_middle_absorbing (d : Decomposition P) (judge : StrengthJudge P)
    {c c' : Nat} (hcc : c ≤ c') (hc' : c' ≤ d.steps.length)
    (h : rhythmAt? d judge c = some .middle) : rhythmAt? d judge c' = some .middle := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.RhythmBasics.rhythm_middle_absorbing `Chan.Proofs.RhythmBasics.verify_rhythm_middle_absorbing false

end Chan.Proofs.RhythmBasics

namespace Chan.Proofs.SmallModelSegs

open Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt

universe u v

variable {P : Type u} {Q : Type v} [LinearOrder P] [LinearOrder Q]

def verify_segShape (xs : List (Seg P)) := xs.map fun s => (s.dir, s.source)

run_cmd liftTermElabM do compareExpected `Chan.Proofs.SmallModelSegs.segShape `Chan.Proofs.SmallModelSegs.verify_segShape true

def verify_segPrice (s : Seg P) : Fin 4 → P
  | 0 => s.range.lo
  | 1 => s.range.hi
  | 2 => s.entry
  | 3 => s.exit

run_cmd liftTermElabM do compareExpected `Chan.Proofs.SmallModelSegs.segPrice `Chan.Proofs.SmallModelSegs.verify_segPrice true

def verify_SameSegOrderType (xs : List (Seg P)) (ys : List (Seg Q)) : Prop :=
  segShape xs = segShape ys ∧
  ∀ (i j : Nat) (a b : Seg P) (c d : Seg Q),
    xs[i]? = some a → xs[j]? = some b →
    ys[i]? = some c → ys[j]? = some d → ∀ k l : Fin 4,
    (segPrice a k ≤ segPrice b l ↔ segPrice c k ≤ segPrice d l)

run_cmd liftTermElabM do compareExpected `Chan.Proofs.SmallModelSegs.SameSegOrderType `Chan.Proofs.SmallModelSegs.verify_SameSegOrderType true

def verify_SegImage {m : Nat} (cs : List (Seg (Fin m))) (xs : List (Seg P)) : Prop :=
  ∃ f : OrderEmb (Fin m) P, cs.map (Seg.mapEmb f) = xs

run_cmd liftTermElabM do compareExpected `Chan.Proofs.SmallModelSegs.SegImage `Chan.Proofs.SmallModelSegs.verify_SegImage true

theorem verify_common_seg_model {xs : List (Seg P)} {ys : List (Seg Q)} :
    SameSegOrderType xs ys ↔
      ∃ m ≤ 4 * xs.length, ∃ cs : List (Seg (Fin m)),
        SegImage cs xs ∧ SegImage cs ys := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.SmallModelSegs.common_seg_model `Chan.Proofs.SmallModelSegs.verify_common_seg_model false

theorem verify_seg_model_exists (xs : List (Seg P)) :
    ∃ ys : List (Seg (Fin (4 * xs.length))), SameSegOrderType xs ys := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.SmallModelSegs.seg_model_exists `Chan.Proofs.SmallModelSegs.verify_seg_model_exists false

theorem verify_seg_model_reduction (shape : List (Dir × Span))
    (Φ : List (Seg P) → Prop) (φ : List (Seg (Fin (4 * shape.length))) → Prop)
    (hΦ : ∀ xs ys, segShape xs = shape → SameSegOrderType xs ys → (Φ xs ↔ φ ys))
    (hsmall : ∀ ys, segShape ys = shape → φ ys) :
    ∀ xs, segShape xs = shape → Φ xs := by sorry

run_cmd liftTermElabM do compareExpected `Chan.Proofs.SmallModelSegs.seg_model_reduction `Chan.Proofs.SmallModelSegs.verify_seg_model_reduction false

end Chan.Proofs.SmallModelSegs

namespace ChanTest.PenStateMachineWitnesses

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order

def verify_jump (ps : List Nat) (p : Nat) (s t : PenOnlineState) : Bool :=
  let bar : Nat → Nat → MergedBar Nat :=
    fun v i => MergedBar.singleton ⟨v, v, Nat.le_refl v⟩ i
  let xs : List (MergedBar Nat) := ps.zipIdx.map fun (v, i) => bar v i
  let ys : List (MergedBar Nat) := xs ++ [bar p ps.length]
  decide (IsInclusionFree ys) &&
    penOnlineState oldPenRule xs .preferEarlier == some s &&
    penOnlineState oldPenRule ys .preferEarlier == some t

run_cmd liftTermElabM do compareExpected `ChanTest.PenStateMachineWitnesses.jump `ChanTest.PenStateMachineWitnesses.verify_jump true

theorem verify_up_extending_to_down_extending :
    jump [2, 1, 2] 0 ⟨.up, .extending⟩ ⟨.down, .extending⟩ = true := by sorry

run_cmd liftTermElabM do compareExpected `ChanTest.PenStateMachineWitnesses.up_extending_to_down_extending `ChanTest.PenStateMachineWitnesses.verify_up_extending_to_down_extending false

theorem verify_down_extending_to_up_extending :
    jump [0, 1, 0] 2 ⟨.down, .extending⟩ ⟨.up, .extending⟩ = true := by sorry

run_cmd liftTermElabM do compareExpected `ChanTest.PenStateMachineWitnesses.down_extending_to_up_extending `ChanTest.PenStateMachineWitnesses.verify_down_extending_to_up_extending false

theorem verify_up_extending_to_down_extending_without_break :
    jump [1, 0, 1, 2, 3, 4] 3 ⟨.up, .extending⟩ ⟨.down, .extending⟩ = true := by sorry

run_cmd liftTermElabM do compareExpected `ChanTest.PenStateMachineWitnesses.up_extending_to_down_extending_without_break `ChanTest.PenStateMachineWitnesses.verify_up_extending_to_down_extending_without_break false

end ChanTest.PenStateMachineWitnesses

namespace ChanTest.PenTransitionCounterexamples

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt

def verify_formingData : List (Nat × Nat) :=
  [(2,0),(0,5),(2,0),(1,0),(2,9),(0,4),
   (1,0),(3,0),(4,8),(1,0),(4,9),(2,0)]

run_cmd liftTermElabM do compareExpected `ChanTest.PenTransitionCounterexamples.formingData `ChanTest.PenTransitionCounterexamples.verify_formingData true

def verify_extendingData : List (Nat × Nat) :=
  [(3,0),(4,2),(1,0),(4,1),(0,6),(4,0),(0,0),
   (2,0),(0,5),(4,4),(0,4),(3,0),(2,0),(4,8),
   (2,0),(3,0),(1,12),(2,0),(0,8),(4,9),(2,0)]

run_cmd liftTermElabM do compareExpected `ChanTest.PenTransitionCounterexamples.extendingData `ChanTest.PenTransitionCounterexamples.verify_extendingData true

def verify_mkBars (dual : Bool) (xs : List (Nat × Nat)) : List (MergedBar Nat) :=
  xs.map fun (v, i) =>
    let p := if dual then 8-v else v
    ⟨⟨p,p,by rfl⟩,⟨0,0,by decide⟩,i,i⟩

run_cmd liftTermElabM do compareExpected `ChanTest.PenTransitionCounterexamples.mkBars `ChanTest.PenTransitionCounterexamples.verify_mkBars true

def verify_ExcludedOnFreeInputs (s t : PenOnlineState) : Prop :=
  ∀ (r : PenRule) (tie : PenTiePolicy) (bs : List (MergedBar Nat)) (b : MergedBar Nat),
    IsInclusionFree (bs ++ [b]) →
    ∀ {u : PenOnlineState}, penOnlineState r bs tie = some s →
      penOnlineState r (bs ++ [b]) tie = some u → u ≠ t

run_cmd liftTermElabM do compareExpected `ChanTest.PenTransitionCounterexamples.ExcludedOnFreeInputs `ChanTest.PenTransitionCounterexamples.verify_ExcludedOnFreeInputs true

theorem verify_disproof_transition_from_up_forming :
    ¬ ExcludedOnFreeInputs ⟨.up, .forming⟩ ⟨.down, .forming⟩ := by sorry

run_cmd liftTermElabM do compareExpected `ChanTest.PenTransitionCounterexamples.disproof_transition_from_up_forming `ChanTest.PenTransitionCounterexamples.verify_disproof_transition_from_up_forming false

theorem verify_disproof_transition_from_down_forming :
    ¬ ExcludedOnFreeInputs ⟨.down, .forming⟩ ⟨.up, .forming⟩ := by sorry

run_cmd liftTermElabM do compareExpected `ChanTest.PenTransitionCounterexamples.disproof_transition_from_down_forming `ChanTest.PenTransitionCounterexamples.verify_disproof_transition_from_down_forming false

theorem verify_disproof_transition_from_up_extending_not_down_forming :
    ¬ ExcludedOnFreeInputs ⟨.up, .extending⟩ ⟨.down, .forming⟩ := by sorry

run_cmd liftTermElabM do compareExpected `ChanTest.PenTransitionCounterexamples.disproof_transition_from_up_extending_not_down_forming `ChanTest.PenTransitionCounterexamples.verify_disproof_transition_from_up_extending_not_down_forming false

theorem verify_disproof_transition_from_down_extending_not_up_forming :
    ¬ ExcludedOnFreeInputs ⟨.down, .extending⟩ ⟨.up, .forming⟩ := by sorry

run_cmd liftTermElabM do compareExpected `ChanTest.PenTransitionCounterexamples.disproof_transition_from_down_extending_not_up_forming `ChanTest.PenTransitionCounterexamples.verify_disproof_transition_from_down_extending_not_up_forming false

def verify_word : List (Nat × Nat) :=
  [(3,5),(6,6),(1,4),(3,5),(2,3),(0,3),(1,5)]

run_cmd liftTermElabM do compareExpected `ChanTest.PenTransitionCounterexamples.word `ChanTest.PenTransitionCounterexamples.verify_word true

def verify_rawBar (dual : Bool) (q : Nat × Nat) : Bar Nat :=
  let (a,b) := if dual then (6-q.2,6-q.1) else q
  ⟨min a b,max a b,(min_le_left ..).trans (le_max_left ..)⟩

run_cmd liftTermElabM do compareExpected `ChanTest.PenTransitionCounterexamples.rawBar `ChanTest.PenTransitionCounterexamples.verify_rawBar true

def verify_norm (dual : Bool) (xs : List (Nat × Nat)) :=
  klineNormalize ⟨if dual then .up else .down⟩ (xs.map (rawBar dual))

run_cmd liftTermElabM do compareExpected `ChanTest.PenTransitionCounterexamples.norm `ChanTest.PenTransitionCounterexamples.verify_norm true

def verify_obs (dual : Bool) (xs : List (Nat × Nat)) :=
  penOnlineState (disjointFractalPenRule newPenRule) (norm dual xs) .preferEarlier

run_cmd liftTermElabM do compareExpected `ChanTest.PenTransitionCounterexamples.obs `ChanTest.PenTransitionCounterexamples.verify_obs true

theorem verify_tick_up_extending_cex :
    obs false word = some ⟨.up,.extending⟩ ∧
    obs false (word ++ [(1,6)]) = some ⟨.down,.forming⟩ := by sorry

run_cmd liftTermElabM do compareExpected `ChanTest.PenTransitionCounterexamples.tick_up_extending_cex `ChanTest.PenTransitionCounterexamples.verify_tick_up_extending_cex false

theorem verify_tick_down_extending_cex :
    obs true word = some ⟨.down,.extending⟩ ∧
    obs true (word ++ [(1,6)]) = some ⟨.up,.forming⟩ := by sorry

run_cmd liftTermElabM do compareExpected `ChanTest.PenTransitionCounterexamples.tick_down_extending_cex `ChanTest.PenTransitionCounterexamples.verify_tick_down_extending_cex false

end ChanTest.PenTransitionCounterexamples
