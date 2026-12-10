import Vertices
import ChanLab.Proved.Signal.OptionCounterexampleCases
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level ChanLab.Tower R2.CanonDeep
open ChanLab.Signal.OptionGreeks
namespace R2.Vertices.Finance
theorem publicCtor {P:Type u} [LinearOrder P] (ps:List P) :
 R2.Vertices.segsOfPts ps = ChanLab.Signal.segsOfPts ps := rfl
def priced {n : Nat} (M:CallGreeksSurface) (st:Fin (n+1)→BarState) (e:Fin (n+1)→ℝ) :=
 fun i=>M.price (e i) (st i).τ (st i).σ
def Margin {n : Nat} (M:CallGreeksSurface) (st:Fin (n+1)→BarState) (e:Fin (n+1)→ℝ) (w:Nat) :=
 ∀ i j, near w i j → e i<e j →
 M.θHi*|(st j).τ-(st i).τ|+M.vHi*|(st j).σ-(st i).σ|<M.δLo*(e j-e i)
def Tie {n : Nat} (M:CallGreeksSurface) (st:Fin (n+1)→BarState) (e:Fin (n+1)→ℝ) (w:Nat) :=
 ∀ i j, near w i j → i≠j → e i=e j → priced M st e i=priced M st e j
theorem greekBand {n w} (M:CallGreeksSurface) (st:Fin (n+1)→BarState) (e:Fin (n+1)→ℝ)
 (mg:Margin M st e w) (tie:Tie M st e w):VAgree w e (priced M st e):=by
 intro i j a
 have strict (u v) (h:near w u v) (hl:e u<e v): priced M st e u<priced M st e v :=
  greeks_mvt_pair_strict M hl (mg _ _ h hl)
 rcases lt_trichotomy (e i) (e j) with lt|eq|gt
 · exact iff_of_true lt.le (strict _ _ a lt).le
 · by_cases h:i=j
   · subst j;simp
   · exact iff_of_true eq.le (tie _ _ a h eq).le
 · exact iff_of_false (not_le_of_gt gt) (not_le_of_gt (strict _ _ ⟨a.2,a.1⟩ gt))
theorem greekRows {n} (M:CallGreeksSurface) (st:Fin (n+1)→BarState) (e:Fin (n+1)→ℝ)
 (mg:Margin M st e 20) (tie:Tie M st e 20) (strict:RawStrict e) (alt:RawAlt e) :
 let f:=priced M st e
 let xs:=ChanLab.Signal.segsOfPts (List.ofFn e)
 let ys:=ChanLab.Signal.segsOfPts (List.ofFn f)
 RawStrict f ∧ ys.IsChain (fun a b=>a.dir≠b.dir) ∧
 (∀p∈ys.zip ys.tail,p.1.zigEnd=p.2.zigStart) ∧
 (∀ k p i, walkRow rule k xs p i=walkRow rule k ys p i) ∧ ∀k, confirmedRow rule k xs=confirmedRow rule k ys := by
 have hv:=greekBand M st e mg tie
 have hr:=vertexRows hv alt
 exact ⟨strictImage (w:=19) hv strict,hr.1,joined _,hr.2⟩
#print axioms publicCtor
#print axioms greekRows
end R2.Vertices.Finance
