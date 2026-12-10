import Universal
import Chan.Proofs.RealEndpoints
import Mathlib.Algebra.Order.Field.Basic
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Path Chan.Defs.Limits Chan.Defs.Order Chan.Defs.Center
open Chan.Proofs.InterfaceLaws R2.CanonDeep R2.StreamDepth
namespace R2.BoundedStream
def chart (q:ℚ) : ℚ := if 0≤q then 3-1/(1+q) else 1+1/(1-q)
theorem chart_band (q:ℚ) : 1<chart q ∧ chart q<3 := by
 unfold chart; split <;> rename_i h
 · have hle : (1:ℚ)/(1+q) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
   have hpos : (0:ℚ)<1/(1+q) := div_pos (by decide) (by linarith)
   constructor <;> linarith
 · have hp : 0<1-q := by linarith
   have hh : (1:ℚ)/(1-q)<1 := (div_lt_one hp).mpr (by linarith)
   have hpos : (0:ℚ)<1/(1-q) := div_pos (by decide) (by linarith)
   constructor <;> linarith
theorem chart_strict : StrictMono chart := by
 intro a b ab
 unfold chart
 split <;> rename_i ha <;> split <;> rename_i hb
 · have h := one_div_lt_one_div_of_lt (by linarith : (0:ℚ)<1+a) (by linarith : 1+a<1+b)
   linarith
 · linarith
 · have h1 : (1:ℚ)/(1-a)<1 := (div_lt_one (by linarith)).mpr (by linarith)
   have h2 : (1:ℚ)/(1+b)≤1 := (div_le_one (by linarith)).mpr (by linarith)
   linarith
 · have h := one_div_lt_one_div_of_lt (by linarith : (0:ℚ)<1-b) (by linarith : 1-b<1-a)
   linarith
def embed : OrderEmb ℚ ℚ := .strict chart chart_strict
def warped (e:E) : E := (chart e.1, chart e.2)
@[simp] theorem dir_warp (e:E) : orient (warped e)=orient e := by simp [orient,warped,chart_strict.lt_iff_lt]
theorem seg_warp (e:E) (i h:Nat) : seg (warped e) i h = (seg e i h).mapEmb embed := by
 cases e with
 | mk a b =>
   simp [seg,orient,warped,Seg.mapEmb,embed,OrderEmb.strict,mapBarEmb,
     chart_strict.lt_iff_lt,chart_strict.monotone.map_min,chart_strict.monotone.map_max]
def p : InfPath ℚ := fun i=>chart (R2.UniversalStream.x i)
def mb (n:Nat) := closedTicks (prefixOf p n)
theorem base_map (n:Nat) : mb n = (R2.UniversalStream.base n).mapEmb embed := by
 apply (show ∀ a b:AltSeq ℚ,a.items=b.items→a=b from by intro a b; cases a; cases b; simp)
 match n with
 | 0 =>rfl
 | 1 =>rfl
 | m+2 =>
   let w := UniversalStream.edge 0
   have hw : ∀ n, Strict (fun i=>warped (w i)) n := fun n i hi=>
     fun e=>(UniversalStream.strict 0 n i hi) (chart_strict.injective e)
   have hs : ∀ n, Seam (fun i=>warped (w i)) n := by
     intro n i hi;obtain ⟨he,hd⟩:=UniversalStream.seam 0 n i hi
     exact ⟨congrArg chart he, by simpa using hd⟩
   change (closedTicks (prefixOf (prices (fun i=>warped (w i))) (m+2))).items = _
   rw [ticks_path _ hw hs m]
   change items _ m 1=(UniversalStream.base (m+2)).items.map _
   rw [UniversalStream.units]
   apply List.ext_getElem (by simp [items])
   intro i h h'
   simp [items, seg_warp,w]
end R2.BoundedStream
