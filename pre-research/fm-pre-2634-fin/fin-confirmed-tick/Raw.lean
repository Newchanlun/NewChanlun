module
public import Reader
public import Chan.Proofs.SameLevelSearchLead
public import Chan.Proofs.FractalBasics
import Mathlib.Tactic
namespace ConfirmedTick
open Chan.Defs Chan.Defs.Order Chan.Defs.Base Chan.Defs.Alt
open Chan.Proofs.KlineBasics Chan.Proofs.PenInvariantsBase Chan.Proofs.FractalBasics
open FinClockFrame (pivots)
@[expose] public section
abbrev dots (h : List ℚ) := h.map fun x => (⟨x,x,le_rfl⟩ : Bar ℚ)
abbrev bars (h : List ℚ) := klineNormalize ⟨.up⟩ (dots h)
def Dense (h : List ℚ) (j : Nat) := (pivots h).map LocalFractal.extremeAt=List.range' 1 j

theorem starts {h : List ℚ} {i : Nat} (v : i<(bars h).length) :
    i≤(bars h)[i].source.first := by
  induction i with
  | zero => omega
  | succ i ih =>
    have vi : i<(bars h).length := by omega
    have q := List.isChain_iff_getElem.mp (klineNormalize_source_chain ⟨.up⟩ (dots h)) i v
    have o := (bars h)[i].source.ordered
    specialize ih vi; change (bars h)[i].source.last+1=(bars h)[i+1].source.first at q; omega

theorem centerAt {h : List ℚ} {j k : Nat} (de : Dense h j) (hk : k<j) :
    ∃ f ∈ pivots h, f.first=k ∧ f.extremeAt=k+1 := by
  have len : (pivots h).length=j := by simpa [Dense] using congrArg List.length de
  have valid : k<(pivots h).length := by omega
  let f := (pivots h)[k]
  have found : f ∈ pivots h := List.getElem_mem valid
  have eq : f.extremeAt=k+1 := by
    simpa [f,List.getElem?_eq_getElem,hk,valid,Nat.add_comm] using congrArg (fun l : List Nat => l[k]?) de
  have left (i : Nat) (hi : i<(pivots h).length) : i≤(pivots h)[i].first := by
    induction i with
    | zero => omega
    | succ i ih =>
      have vi : i<(pivots h).length := by omega
      have t := List.pairwise_iff_getElem.mp (scanLocalFractals_pairwise_first (bars h)) i (i+1) vi hi (by omega)
      specialize ih vi; change (pivots h)[i].first<(pivots h)[i+1].first at t; omega
  have mid := (scanLocalFractals_bars_getElem? (bars h) found).2.1
  obtain ⟨v,vm⟩ := List.getElem?_eq_some_iff.mp mid
  have ss := starts v; rw [vm] at ss
  have gg : f.middle.source.first ≤ f.extremeAt := by
    cases e : f.kind with
    | top => simpa [LocalFractal.extremeAt,e] using
        (klineNormalize_highAt ⟨.up⟩ (dots h) _ (List.mem_of_getElem? mid)).1
    | bottom => simpa [LocalFractal.extremeAt,e] using
        (klineNormalize_lowAt ⟨.up⟩ (dots h) _ (List.mem_of_getElem? mid)).1
  have lf : k ≤ f.first := left k valid
  change f.first+1 ≤ _ at ss
  exact ⟨f,found,by omega,eq⟩

theorem valueAt {h : List ℚ} {j i : Nat} (de : Dense h j) (hi : i≤j)
    (jpos : 0<j) (hlen : j<h.length) {b : MergedBar ℚ} (eb : (bars h)[i]?=some b) :
    b.range.lo ≤ h[i]'(by omega) ∧ h[i]'(by omega) ≤ b.range.hi := by
  by_cases e : i=0
  · subst i
    obtain ⟨f,hf,ff,ex⟩ := centerAt de (k:=0) jpos
    obtain ⟨_,em,_⟩ := scanLocalFractals_bars_getElem? (bars h) hf
    have em1 : (bars h)[1]?=some f.middle := by simpa [LocalFractal.center,ff] using em
    obtain ⟨v,vm⟩ := List.getElem?_eq_some_iff.mp em1
    obtain ⟨_,vb⟩ := List.getElem?_eq_some_iff.mp eb
    have q := List.isChain_iff_getElem.mp (klineNormalize_source_chain ⟨.up⟩ (dots h)) 0 v
    change (bars h)[0].source.last+1=(bars h)[1].source.first at q
    rw [vb,vm] at q
    have low := klineNormalize_lowAt ⟨.up⟩ (dots h) b (List.mem_of_getElem? eb)
    have high := klineNormalize_highAt ⟨.up⟩ (dots h) b (List.mem_of_getElem? eb)
    have bound : f.middle.source.first≤1 := by
      cases k : f.kind with
      | top =>
        have v : f.middle.highAt≤1 := by simpa [LocalFractal.extremeAt,k] using ex.le
        exact (klineNormalize_highAt ⟨.up⟩ (dots h) _ (List.mem_of_getElem? em)).1.trans v
      | bottom =>
        have v : f.middle.lowAt≤1 := by simpa [LocalFractal.extremeAt,k] using ex.le
        exact (klineNormalize_lowAt ⟨.up⟩ (dots h) _ (List.mem_of_getElem? em)).1.trans v
    obtain ⟨_,lm,x,lval,lx⟩ := low; obtain ⟨_,hm,y,hval,hy⟩ := high
    have li : b.lowAt=0 := by omega
    have hh : b.highAt=0 := by omega
    simp [dots,li,show 0<h.length by omega] at lval
    simp [dots,hh,show 0<h.length by omega] at hval
    subst x; subst y; exact ⟨lx.ge,hy.le⟩
  · obtain ⟨f,hf,ff,ex⟩ := centerAt de (k:=i-1) (by omega)
    have em := (scanLocalFractals_bars_getElem? (bars h) hf).2.1
    have ci : f.center=i := by unfold LocalFractal.center; omega
    rw [ci,eb] at em; cases Option.some.inj em
    have ei : f.extremeAt=i := by omega
    cases kind : f.kind with
    | top =>
      have t := klineNormalize_highAt ⟨.up⟩ (dots h) _ (List.mem_of_getElem? eb)
      obtain ⟨_,_,x,get,v⟩ := t
      have q : f.middle.highAt=i := by simpa [LocalFractal.extremeAt,kind] using ei
      simp [dots,q,show i<h.length by omega] at get
      subst x; exact ⟨by simpa only [←v] using f.middle.range.ordered,v.le⟩
    | bottom =>
      obtain ⟨_,_,x,get,v⟩ := klineNormalize_lowAt ⟨.up⟩ (dots h) _ (List.mem_of_getElem? eb)
      have q : f.middle.lowAt=i := by simpa [LocalFractal.extremeAt,kind] using ei
      simp [dots,q,show i<h.length by omega] at get
      subst x; exact ⟨v.ge,by simpa only [←v] using f.middle.range.ordered⟩

theorem turn {h : List ℚ} {j k : Nat} (de : Dense h j) (room : k+2≤j) (hj : j<h.length) :
    (h[k]<(h[k+1]'(by omega)) ∧ h[k+2]'(by omega)<h[k+1]'(by omega)) ∨
    (h[k+1]'(by omega)<h[k]'(by omega) ∧ h[k+1]'(by omega)<h[k+2]'(by omega)) := by
  obtain ⟨f,hf,ff,ex⟩ := centerAt de (k:=k) (by omega)
  obtain ⟨el,em,er⟩ := scanLocalFractals_bars_getElem? (bars h) hf
  rw [ff] at el er
  have vl := valueAt de (i:=k) (by omega) (by omega) hj el
  have vr := valueAt de (i:=k+2) room (by omega) hj er
  have shape := fm31_classifyTriple_eq_some_iff_shape .. |>.mp f.shape
  cases kind : f.kind with
  | top =>
    have q : f.middle.highAt=k+1 := by simpa [LocalFractal.extremeAt,kind] using ex
    obtain ⟨_,_,x,get,v⟩ := klineNormalize_highAt ⟨.up⟩ (dots h) _ (List.mem_of_getElem? em)
    simp [dots,q,show k+1<h.length by omega] at get
    subst x; rw [kind] at shape; left; exact ⟨vl.2.trans_lt (shape.1.2.trans_eq v.symm),vr.2.trans_lt (shape.2.2.trans_eq v.symm)⟩
  | bottom =>
    have q : f.middle.lowAt=k+1 := by simpa [LocalFractal.extremeAt,kind] using ex
    obtain ⟨_,_,x,get,v⟩ := klineNormalize_lowAt ⟨.up⟩ (dots h) _ (List.mem_of_getElem? em)
    simp [dots,q,show k+1<h.length by omega] at get
    subst x; rw [kind] at shape; right; exact ⟨(v.trans_lt shape.1.1).trans_le vl.1,(v.trans_lt shape.2.1).trans_le vr.1⟩
end
end ConfirmedTick
