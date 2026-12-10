import Chan.Proofs.SmallModelSegs
import Decision

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Order
open Chan.Proofs.SmallModelSegs Chan.Proofs.InterfaceLaws ChanLab.Tower R2.CanonDeep
namespace R2.BandCert
universe u v
variable {A : Type u} {B : Type v} [LinearOrder A] [LinearOrder B]
abbrev EIdx := Nat × Fin 4
def Band (w : Nat) (a b : EIdx) := a.1 ≤ b.1+w ∧ b.1 ≤ a.1+w
def AgreeOn (Q : EIdx → EIdx → Prop) (xs : List (Seg A)) (ys : List (Seg B)) : Prop :=
 xs.length = ys.length ∧
 (∀ (i : Nat) (x : Seg A) (y : Seg B), xs[i]? = some x → ys[i]? = some y → x.dir=y.dir ∧ x.source=y.source) ∧
 ∀ (a b : EIdx), Q a b → ∀ x x' y y', xs[a.1]? = some x → xs[b.1]? = some x' →
   ys[a.1]? = some y → ys[b.1]? = some y' → (segPrice x a.2 ≤ segPrice x' b.2 ↔ segPrice y a.2 ≤ segPrice y' b.2)

def FiniteBand (w : Nat) (xs : List (Seg A)) (ys : List (Seg B)) :=
 ∃ h : xs.length=ys.length,
 (∀ i : Fin xs.length, xs[i].dir = (ys[i.val]'(h ▸ i.isLt)).dir) ∧
 (∀ i : Fin xs.length, xs[i].source = (ys[i.val]'(h ▸ i.isLt)).source) ∧
 ∀ (i j : Fin xs.length) (k l : Fin 4), (Band w (i,k) (j,l)) →
  (segPrice xs[i] k ≤ segPrice xs[j] l ↔ segPrice (ys[i.val]'(h ▸ i.isLt)) k ≤ segPrice (ys[j.val]'(h ▸ j.isLt)) l)

theorem ofFinite {w : Nat} {xs : List (Seg A)} {ys : List (Seg B)}
 (h : FiniteBand w xs ys) : AgreeOn (Band w) xs ys := by
 obtain ⟨he,hd,hs,hb⟩:=h
 refine ⟨he,?_,?_⟩
 · intro i x y hx hy
   obtain ⟨hi,rfl⟩:=List.getElem?_eq_some_iff.mp hx
   obtain ⟨_,rfl⟩:=List.getElem?_eq_some_iff.mp hy
   exact ⟨hd ⟨i,hi⟩,hs ⟨i,hi⟩⟩
 · rintro ⟨i,k⟩ ⟨j,l⟩ hq x x' y y' hx hx' hy hy'
   obtain ⟨hi,rfl⟩:=List.getElem?_eq_some_iff.mp hx
   obtain ⟨hj,rfl⟩:=List.getElem?_eq_some_iff.mp hx'
   obtain ⟨_,rfl⟩:=List.getElem?_eq_some_iff.mp hy
   obtain ⟨_,rfl⟩:=List.getElem?_eq_some_iff.mp hy'
   exact hb ⟨i,hi⟩ ⟨j,hj⟩ k l hq

def win (xs : List (Seg A)) (i n : Nat) := (xs.drop i).take n
theorem winGet {xs : List (Seg A)} {i n a : Nat} {x : Seg A}
  (hx : (win xs i n)[a]? = some x) : a<n ∧ xs[i+a]?=some x := by
 simp only [win,List.getElem?_take,List.getElem?_drop] at hx
 split at hx
 · exact ⟨by assumption,hx⟩
 · contradiction
theorem winType {xs : List (Seg A)} {ys : List (Seg B)} {w : Nat} (h : AgreeOn (Band w) xs ys)
 (i n : Nat) (hn:n≤w+1) : SameSegOrderType (win xs i n) (win ys i n) := by
 have hl:(win xs i n).length=(win ys i n).length := by simp [win,h.1]
 constructor
 · apply List.ext_getElem (by simpa [segShape] using hl)
   intro j hx hy
   simp only [segShape,List.length_map] at hx hy
   simp only [segShape,List.getElem_map]
   obtain ⟨_,ex⟩:=winGet (List.getElem?_eq_getElem hx)
   obtain ⟨_,ey⟩:=winGet (List.getElem?_eq_getElem hy)
   obtain ⟨h1,h2⟩:=h.2.1 _ _ _ ex ey
   exact Prod.ext h1 h2
 · intro j t a b c d ha hb hc hd k l
   obtain ⟨hj,ha⟩:=winGet ha;obtain ⟨ht,hb⟩:=winGet hb
   exact h.2.2 (i+j,k) (i+t,l) (by constructor <;> dsimp <;> omega) a b c d ha hb (winGet hc).2 (winGet hd).2

-- 列表实际相邻段的证书；不把真实交接价误作定向端点。
theorem zipchain {α : Type _} (xs : List α) (R : α → α → Prop) :
 (∀ p ∈ xs.zip xs.tail, R p.1 p.2) ↔ xs.IsChain R := by
 induction xs with
 | nil => simp
 | cons x xs ih =>
   cases xs with
   | nil => simp
   | cons y ys => simpa [List.isChain_cons_cons,List.tail_cons,List.zip_cons_cons] using
       and_congr_right (fun (_ : R x y) => ih)

theorem zigTransfer {xs : List (Seg A)} {ys : List (Seg B)} {w : Nat} (h : AgreeOn (Band w) xs ys)
 (hw:1≤w) (hA:xs.IsChain (fun a b=>a.dir≠b.dir))
 (hZ:∀p∈xs.zip xs.tail,p.1.zigEnd=p.2.zigStart) :
 ys.IsChain (fun a b=>a.dir≠b.dir) ∧ ∀p∈ys.zip ys.tail,p.1.zigEnd=p.2.zigStart := by
 have both (i : Nat) (hi:i+1<ys.length) :
   ys[i].dir≠ys[i+1].dir ∧ ys[i].zigEnd=ys[i+1].zigStart := by
   have hx:i+1<xs.length:=by simpa [h.1] using hi
   have ex:=List.getElem?_eq_getElem (l:=xs) (i:=i) (by omega)
   have ex':=List.getElem?_eq_getElem (l:=xs) hx
   have ey:=List.getElem?_eq_getElem (l:=ys) (i:=i) (by omega)
   have ey':=List.getElem?_eq_getElem (l:=ys) hi
   have da:=(h.2.1 _ _ _ ex ey).1
   have db:=(h.2.1 _ _ _ ex' ey').1
   have za:=(List.isChain_iff_getElem.mp hA) i hx
   have zz:=(List.isChain_iff_getElem.mp ((zipchain xs (fun a b=>a.zigEnd=b.zigStart)).mp hZ)) i hx
   refine ⟨by simpa [←da,←db] using za,?_⟩
   have transEq (k l:Fin 4) (he:segPrice xs[i] k=segPrice xs[i+1] l):
    segPrice ys[i] k=segPrice ys[i+1] l:=by
     exact le_antisymm ((h.2.2 (i,k) (i+1,l) (by constructor <;> dsimp <;> omega) _ _ _ _ ex ex' ey ey').mp he.le)
       ((h.2.2 (i+1,l) (i,k) (by constructor <;> dsimp <;> omega) _ _ _ _ ex' ex ey' ey).mp he.ge)
   cases d : xs[i].dir <;> cases e : xs[i+1].dir <;>
     simp only [Seg.zigEnd,Seg.zigStart,←da,←db,d,e] at zz ⊢
   all_goals first | exact transEq 1 0 zz | exact transEq 1 1 zz | exact transEq 0 0 zz | exact transEq 0 1 zz
 exact ⟨List.isChain_iff_getElem.mpr (fun i hi=>(both i hi).1),
  (zipchain ys (fun a b=>a.zigEnd=b.zigStart)).mpr (List.isChain_iff_getElem.mpr (fun i hi=>(both i hi).2))⟩
end R2.BandCert
