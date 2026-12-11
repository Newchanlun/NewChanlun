module
public import TechGeometry
public import Chan.Proofs.SegLandPipeline
public import Chan.Proofs.PenSublist
import Mathlib.Tactic
namespace FinTechnical
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open Chan.Proofs.PenBridge Chan.Proofs.SegLand Chan.Proofs.PenSublist
@[expose] public section
abbrev pensOf (bars : List (Bar ℚ)) := parsePens oldPenRule (klineNormalize ⟨.up⟩ bars)
abbrev traceOf (bars : List (Bar ℚ)) := segmentTrace .main (pensOf bars) 0
def doneCount (bars : List (Bar ℚ)) := ((traceOf bars).takeWhile (·.endedBy.isSome)).length
def steps (bars : List (Bar ℚ)) :=
  (((segmentBase ⟨.up⟩ oldPenRule 0 .main).build bars).seq.items).take (doneCount bars)

theorem rawShape (bars : List (Bar ℚ)) : Shape (steps bars) := by
  let ps := pensOf bars
  let ss := traceOf bars
  obtain ⟨_,wf,_,_,exactMap⟩ := pipeline_main_wellformed_and_m4_exact ⟨.up⟩ oldPenRule bars 0
  have slices := (pipeline_main_rawValid_and_extrema ⟨.up⟩ oldPenRule bars 0).2.1
  have links := parsePens_isChain_links oldPenRule (klineNormalize ⟨.up⟩ bars) .preferEarlier
  change ps.IsChain penLinks at links
  have ends (s : Segment ℚ) (hs : s ∈ ss) :
      ps[s.firstPen]?=some s.a ∧
      ps[s.firstPen+2+s.more.length]?=some ((s.c::s.more).getLast (by simp)) := by
    have eq := (slices s hs).1
    change s.a :: s.b :: s.c :: s.more = (ps.drop s.firstPen).take _ at eq
    have front := congrArg (fun ls : List (Pen ℚ) => ls[0]?) eq
    have back := congrArg (fun ls : List (Pen ℚ) => ls[2+s.more.length]?) eq
    have hi : 2+s.more.length < s.firstPen+3+s.more.length-s.firstPen := by omega
    have hz : 0 < s.firstPen+3+s.more.length-s.firstPen := by omega
    simp only [List.getElem?_take,List.getElem?_drop,ite_eq_left hz,ite_eq_left hi,Nat.add_zero] at front back
    constructor
    · exact front.symm
    · rw [show s.firstPen+2+s.more.length=s.firstPen+(2+s.more.length) by omega,←back]
      simp only [show 2+s.more.length=(s.more.length+1)+1 by omega,List.getElem?_cons_succ]
      rw [List.getLast_eq_getElem, List.getElem?_eq_getElem (by simp)]; simp
  have chain : (ss.map Segment.toSeg).IsChain Link := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    have ir : i+1 < ss.length := by simpa using hi
    let s := ss[i]'(by omega); let t := ss[i+1]'ir
    have edge := List.isChain_iff_getElem.mp wf i ir
    change s.firstPen+3+s.more.length=t.firstPen ∧ s.a.dir ≠ t.a.dir at edge
    have a := (ends s (List.getElem_mem (by omega))).2
    have b := (ends t (List.getElem_mem ir)).1
    have adj : ps[s.firstPen+2+s.more.length+1]?=some t.a := by
      rwa [show s.firstPen+2+s.more.length+1=t.firstPen by omega]
    obtain ⟨ia,ea⟩ := List.getElem?_eq_some_iff.mp a
    obtain ⟨ib,eb⟩ := List.getElem?_eq_some_iff.mp adj
    have l := List.isChain_iff_getElem.mp links (s.firstPen+2+s.more.length) ib
    rw [ea,eb] at l
    change (ss.map Segment.toSeg)[i].dir ≠ _ ∧ (ss.map Segment.toSeg)[i].exit=_
    simp only [List.getElem_map]
    exact ⟨edge.2,congrArg LocalFractal.extreme l⟩
  unfold steps; rw [exactMap]
  constructor
  · intro z hz
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hz)
    simpa [Forward,Segment.toSeg,advances] using s.forward
  · exact chain.prefix (List.take_prefix ..)

abbrev barsOf (h : List ℚ) := ConfirmedTick.dots h

open Chan.Proofs.KlineBasics Chan.Proofs.PenInvariantsBase
theorem rightNeighborBar {raw : List (Bar ℚ)} {a : LocalFractal ℚ} (ha : a ∈ scanLocalFractals (klineNormalize ⟨.up⟩ raw)) :
    a.extremeAt+1 < raw.length := by
  let bs := klineNormalize ⟨.up⟩ raw
  obtain ⟨_,em,er⟩ := scanLocalFractals_bars_getElem? bs ha
  obtain ⟨_,hm⟩ := List.getElem?_eq_some_iff.mp em
  obtain ⟨ir,hr⟩ := List.getElem?_eq_some_iff.mp er
  have link : a.middle.source.last+1=a.right.source.first := by
    have e := List.isChain_iff_getElem.mp (klineNormalize_source_chain ⟨.up⟩ raw) a.center ir
    change bs[a.center].source.last+1=bs[a.first+2].source.first at e
    simpa only [hm,hr] using e
  obtain ⟨rlo,_,_,get,_⟩ := klineNormalize_lowAt ⟨.up⟩ raw _ (List.mem_of_getElem? er)
  have right := (List.getElem?_eq_some_iff.mp get).1
  change a.right.lowAt < raw.length at right
  cases k : a.kind with
  | top =>
    have mid := (klineNormalize_highAt ⟨.up⟩ raw _ (List.mem_of_getElem? em)).2.1
    simp only [LocalFractal.extremeAt,k]; omega
  | bottom =>
    have mid := (klineNormalize_lowAt ⟨.up⟩ raw _ (List.mem_of_getElem? em)).2.1
    simp only [LocalFractal.extremeAt,k]; omega

theorem seenPens (h : List (Bar ℚ)) {p : Pen ℚ} (hp : p ∈ pensOf h) : p.source.last+1<h.length := by
  let bs := klineNormalize ⟨.up⟩ h
  have every := penPivots_subset_scanLocalFractals oldPenRule bs .preferEarlier
  have keep (a : RetainedFractal ℚ) (fs : List (LocalFractal ℚ))
      (ha : a.pivot ∈ scanLocalFractals bs) (hf : fs ⊆ scanLocalFractals bs) :
      ∀ p ∈ connectPivots a fs, p.start.pivot ∈ scanLocalFractals bs ∧ p.stop.pivot ∈ scanLocalFractals bs := by
    induction fs generalizing a with
    | nil => simp [connectPivots]
    | cons b fs ih =>
      intro p hp; unfold connectPivots at hp; split at hp
      · rcases List.mem_cons.mp hp with rfl|rest
        · exact ⟨ha,hf List.mem_cons_self⟩
        · exact ih _ (hf List.mem_cons_self) (fun _ m => hf (List.mem_cons_of_mem _ m)) p rest
      · contradiction
  change p ∈ parsePens oldPenRule bs at hp
  unfold parsePens at hp
  cases eq : penPivots oldPenRule bs .preferEarlier with
  | nil => simp [eq] at hp
  | cons a fs =>
    rw [eq] at hp every
    have v := keep _ _ (every List.mem_cons_self) (fun _ m => every (List.mem_cons_of_mem _ m)) p hp
    have v1 := rightNeighborBar v.1
    have v2 := rightNeighborBar v.2
    simp [Pen.source]; omega

theorem rawSeen (h : List (Bar ℚ)) : ∀ s ∈ steps h, s.source.last+1<h.length := by
  intro s hs; unfold steps at hs
  have e := (pipeline_main_wellformed_and_m4_exact ⟨.up⟩ oldPenRule h 0).2.2.2.2
  rw [e] at hs
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hs)
  have e := ((pipeline_main_rawValid_and_extrema ⟨.up⟩ oldPenRule h 0).2.1 z hz).1
  have seen (p : Pen ℚ) (mem : p ∈ z.a::z.b::z.c::z.more) : p.source.last+1<h.length := by
    rw [e] at mem
    exact seenPens h (List.mem_of_mem_drop (List.mem_of_mem_take mem))
  have walk (xs : List (Pen ℚ)) (sp : Span) (init : sp.last+1<h.length)
      (all : ∀ p ∈ xs, p.source.last+1<h.length) :
      (xs.foldl (fun u p => u.join p.source) sp).last+1<h.length := by
    induction xs generalizing sp with
    | nil => exact init
    | cons a xs ih =>
      apply ih (sp.join a.source) _ (fun _ m => all _ (List.mem_cons_of_mem _ m))
      have x := all a List.mem_cons_self
      dsimp [Span.join]; omega
  exact walk _ z.a.source (seen _ List.mem_cons_self) (fun _ m => seen _ (List.mem_cons_of_mem _ m))
end
end FinTechnical
