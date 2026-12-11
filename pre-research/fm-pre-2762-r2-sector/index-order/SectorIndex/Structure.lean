import SectorIndex.Arithmetic
import ChanLab.Proved.Option.RatioStructIso
import ChanLab.Proved.Signal.StructIso
import ChanLab.Proved.Tower.Polyline

namespace R2.SectorIndex
open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Base
open Chan.Proofs.SymmetryBasics Chan.Proofs.InterfaceLaws ChanLab.Tower ChanLab.Signal
variable {n : ℕ} {T : Type}

abbrev Support (r : T → ℚ) := Set.range r
def sample (r : T → ℚ) (t : T) : Support r := ⟨r t,t,rfl⟩

/-- 只在窗口见过的价上取原像。重复报价在目标窗也相同，所以不依赖取哪次出现。 -/
noncomputable def relabel {r b : T → ℚ} (h : Same r b) : OrderEmb (Support r) ℚ where
  apply x := b (Classical.choose x.2)
  le_iff x y := by
    have x' := Classical.choose_spec x.2
    have y' := Classical.choose_spec y.2
    change b _ ≤ b _ ↔ x.val ≤ y.val
    rw [← h, x',y']

theorem relabel_sample {r b : T → ℚ} (h : Same r b) (t : T) :
    (relabel h).apply (sample r t) = b t := by
  let j := Classical.choose (sample r t).2
  have ej : r j=r t := Classical.choose_spec (sample r t).2
  exact le_antisymm ((h j t).1 ej.le) ((h t j).1 ej.ge)

/-- 正式折线的全部段：来源仍是原来的 [k,k+1]，四端按映射改变；同价的向下段没有被删掉。 -/
theorem polyMap {A B : Type} [LinearOrder A] [LinearOrder B] (f : OrderEmb A B) (xs : Fin n → A) :
    segsOfPts (List.ofFn (fun i => f.apply (xs i))) =
      (segsOfPts (List.ofFn xs)).map (Seg.mapEmb f) := by
  apply List.ext_getElem (by simp [segsOfPts])
  intro i hi hj
  simp only [segsOfPts, List.getElem_map, List.getElem_zipIdx, List.getElem_zip,
    List.getElem_tail, List.getElem_ofFn, Nat.zero_add, Seg.ofBounds, Seg.mapEmb, mapBarEmb,
    emb_lt_iff, emb_min, emb_max]

def poly (r : Fin n → ℚ) := segsOfPts (List.ofFn r)

theorem fromCommon {r b : Fin n → ℚ} (h : Same r b) :
    (segsOfPts (List.ofFn (sample r))).map (Seg.mapEmb (relabel h)) = poly b := by
  rw [← polyMap]; simp only [relabel_sample,poly]

theorem commonOrder (r b : Fin n → ℚ) (h : Same r b) : SameSegOrderType (poly r) (poly b) := by
  let C := segsOfPts (List.ofFn (sample r))
  have tidy := (common_seg_model (xs:=C) (ys:=C)).mp (sameSegOrderType_refl C)
  obtain ⟨m,hm,l,⟨e,ee⟩,_⟩ := tidy
  have self : Same r r := fun _ _ => Iff.rfl
  apply common_seg_model.mpr
  have er : C.map (Seg.mapEmb (relabel self)) = poly r := fromCommon self
  have eb : C.map (Seg.mapEmb (relabel h)) = poly b := fromCommon h
  have lengthEq := congrArg List.length er; simp only [List.length_map] at lengthEq
  refine ⟨m,by simpa only [← lengthEq] using hm,l,⟨embComp (relabel self) e,?_⟩,⟨embComp (relabel h) e,?_⟩⟩
  case refine_1 => rw [← er,← ee,List.map_map]; apply List.map_congr_left; intro s _; rfl
  case refine_2 => rw [← eb,← ee,List.map_map]; apply List.map_congr_left; intro s _; rfl

/-- 同步原始点 K，而不是把预造段当成由分型、笔、线段取得的基底。 -/
def pointBar (v : ℚ) : Bar ℚ := ⟨v,v,le_rfl⟩
def bars (r : Fin n → ℚ) := List.ofFn fun t => pointBar (r t)

theorem pointBars (r b : Fin n → ℚ) (h : Same r b) : SameOrderType (bars r) (bars b) := by
  refine ⟨by simp [bars],?_⟩
  intro i j x x' y y' ix jx iy jy
  have hi : i<n := by have := List.getElem?_eq_some_iff.mp ix; simpa [bars] using this.choose
  have hj : j<n := by have := List.getElem?_eq_some_iff.mp jx; simpa [bars] using this.choose
  simp [bars,hi,hj] at ix jx iy jy
  subst_vars; exact ⟨h _ _,h _ _,h _ _,h _ _⟩

end R2.SectorIndex
