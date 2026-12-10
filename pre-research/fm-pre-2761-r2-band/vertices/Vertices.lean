import BandUniversal
import Mathlib.Tactic.FinCases
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Proofs.SmallModelSegs
open Chan.Proofs.CanonicalTower ChanLab.Tower R2.CanonDeep R2.BandCert
namespace R2.Vertices
universe u v
variable {P : Type u} {Q : Type v} [LinearOrder P] [LinearOrder Q]
def segsOfPts {P : Type _} [LinearOrder P] (ps : List P) : List (Seg P) :=
  (ps.zip ps.tail).zipIdx.map fun ((a, b), i) =>
    Seg.ofBounds (if a < b then .up else .down)
      ⟨min a b, max a b, (min_le_left _ _).trans (le_max_left _ _)⟩ ⟨i, i + 1, by omega⟩ a b
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
abbrev near {n : Nat} (w : Nat) (i j : Fin (n+1)) := i.val≤j.val+w ∧ j.val≤i.val+w
def VAgree {n : Nat} (w : Nat) (e:Fin (n+1)→P) (f:Fin (n+1)→Q) :=
 ∀ i j, near w i j → (e i≤e j ↔ f i≤f j)
abbrev rowSegs {n : Nat} (e:Fin (n+1)→P) := segsOfPts (List.ofFn e)
def step (i:Nat) (a b:P) : Seg P := Seg.ofBounds (if a < b then .up else .down)
  ⟨min a b,max a b,(min_le_left ..).trans (le_max_left ..)⟩ ⟨i,i+1,by omega⟩ a b
  ⟨min_le_left ..,le_max_left ..⟩ ⟨min_le_right ..,le_max_right ..⟩
theorem segLen {n:Nat} (e:Fin (n+1)→P) : (rowSegs e).length=n := by simp [rowSegs,segsOfPts]
theorem segAt {n:Nat} (e:Fin (n+1)→P) (i:Fin n) :
 (rowSegs e)[i.val]'(by rw [segLen];exact i.isLt)=step i (e i.castSucc) (e i.succ) := by
 simp only [rowSegs,segsOfPts,List.getElem_zipIdx,List.getElem_map,List.getElem_zip,List.getElem_tail,List.getElem_ofFn,Nat.zero_add,step];rfl
def corner {n:Nat} (e:Fin (n+1)→P) (i:Fin n) : Fin 4→Fin (n+1)
 | 0 => if e i.castSucc≤e i.succ then i.castSucc else i.succ
 | 1 => if e i.castSucc≤e i.succ then i.succ else i.castSucc
 | 2 => i.castSucc
 | 3 => i.succ
theorem cornerBound {n} (e:Fin (n+1)→P) (i:Fin n) (k:Fin 4):
 i.val≤(corner e i k).val ∧ (corner e i k).val≤i.val+1 := by
 fin_cases k <;> simp [corner] <;> split <;> simp
theorem cornerValue {n} (e:Fin (n+1)→P) (i:Fin n) (k:Fin 4):
 segPrice (step i (e i.castSucc) (e i.succ)) k = e (corner e i k) := by
 by_cases h:e i.castSucc≤e i.succ
 · fin_cases k <;> simp [corner,step,segPrice,Seg.ofBounds,h]
 · have h':e i.succ≤e i.castSucc:=le_of_lt (lt_of_not_ge h)
   fin_cases k <;> simp [corner,step,segPrice,Seg.ofBounds,h,min_eq_right h',max_eq_left h']
theorem adj {n w} {e:Fin (n+1)→P} {f:Fin (n+1)→Q} (h:VAgree (w+1) e f) (i:Fin n) :
 (e i.castSucc≤e i.succ ↔ f i.castSucc≤f i.succ) ∧ (e i.castSucc<e i.succ ↔ f i.castSucc<f i.succ) := by
 refine ⟨h _ _ (by constructor <;> simp; omega),?_⟩
 exact lt_iff_not_ge.trans ((not_congr (h i.succ i.castSucc (by constructor <;> simp; omega))).trans lt_iff_not_ge.symm)
theorem cornerSame {n w} {e:Fin (n+1)→P} {f:Fin (n+1)→Q} (h:VAgree (w+1) e f) (i:Fin n) (k:Fin 4):
 corner e i k=corner f i k := by
 fin_cases k <;> simp [corner,(adj h i).1]
theorem vertexToBand {n w} {e:Fin (n+1)→P} {f:Fin (n+1)→Q} (h:VAgree (w+1) e f):
 AgreeOn (Band w) (rowSegs e) (rowSegs f) := by
 refine ⟨by rw [segLen,segLen],?_,?_⟩
 · intro i a b ha hb
   obtain ⟨hi,rfl⟩:=List.getElem?_eq_some_iff.mp ha;obtain ⟨_,rfl⟩:=List.getElem?_eq_some_iff.mp hb
   let ix:Fin n:=⟨i,by rwa [segLen] at hi⟩
   rw [segAt e ix,segAt f ix]
   simp [step,Seg.ofBounds,(adj h ix).2]
 · rintro ⟨i,k⟩ ⟨j,l⟩ q a b c d ha hb hc hd
   obtain ⟨hi,rfl⟩:=List.getElem?_eq_some_iff.mp ha;obtain ⟨hj,rfl⟩:=List.getElem?_eq_some_iff.mp hb
   obtain ⟨_,rfl⟩:=List.getElem?_eq_some_iff.mp hc;obtain ⟨_,rfl⟩:=List.getElem?_eq_some_iff.mp hd
   let u:Fin n:=⟨i,by rwa [segLen] at hi⟩;let v:Fin n:=⟨j,by rwa [segLen] at hj⟩
   rw [segAt e u,segAt e v,segAt f u,segAt f v,cornerValue,cornerValue,cornerValue,cornerValue,←cornerSame h u k,←cornerSame h v l]
   apply h; obtain ⟨h1,h2⟩:=q;change i≤j+w at h1;change j≤i+w at h2
   have a:=cornerBound e u k;have b:=cornerBound e v l
   change i≤_ ∧ _≤i+1 at a;change j≤_ ∧ _≤j+1 at b
   constructor <;> dsimp only <;> omega
theorem stepEnds (i:Nat) (a b:P) : (step i a b).zigStart=a ∧ (step i a b).zigEnd=b := by
 rcases lt_trichotomy a b with h|rfl|h
 · simp [step,Seg.ofBounds,Seg.zigStart,Seg.zigEnd,h,min_eq_left h.le,max_eq_right h.le]
 · simp [step,Seg.ofBounds,Seg.zigStart,Seg.zigEnd]
 · simp [step,Seg.ofBounds,Seg.zigStart,Seg.zigEnd,not_lt_of_gt h,min_eq_right h.le,max_eq_left h.le]
theorem joined {n} (e:Fin (n+1)→P) : ∀p∈(rowSegs e).zip (rowSegs e).tail,p.1.zigEnd=p.2.zigStart := by
 apply (zipchain (rowSegs e) (fun a b=>a.zigEnd=b.zigStart)).mpr;apply List.isChain_iff_getElem.mpr
 intro i hi;rw [segLen] at hi
 let a:Fin n:=⟨i,by omega⟩;let b:Fin n:=⟨i+1,hi⟩
 rw [segAt e a,segAt e b,(stepEnds ..).2,(stepEnds ..).1];rfl
def RawAlt {n} (e:Fin (n+1)→P) := ∀ i (h:i+1<n),
 (e (⟨i,by omega⟩:Fin (n+1)) < e ⟨i+1,by omega⟩) ↔ ¬(e ⟨i+1,by omega⟩ < e ⟨i+2,by omega⟩)
def RawStrict {n} (e:Fin (n+1)→P) := ∀i:Fin n,e i.castSucc≠e i.succ
theorem altSegs {n} {e:Fin (n+1)→P} (h:RawAlt e) : (rowSegs e).IsChain (fun a b=>a.dir≠b.dir) := by
 apply List.isChain_iff_getElem.mpr;intro i hi;rw [segLen] at hi
 let a:Fin n:=⟨i,by omega⟩;let b:Fin n:=⟨i+1,hi⟩
 rw [segAt e a,segAt e b];change (if _ then Dir.up else .down) ≠ (if _ then .up else .down)
 have ih: (e a.castSucc<e a.succ) ↔ ¬(e b.castSucc<e b.succ):= h i hi
 by_cases ha:e a.castSucc<e a.succ <;> by_cases hb:e b.castSucc<e b.succ <;> simp_all
theorem strictImage {n w} {e:Fin (n+1)→P} {f:Fin (n+1)→Q} (h:VAgree (w+1) e f) (hs:RawStrict e):RawStrict f := by
 intro i eq;apply hs i;apply le_antisymm
 · exact (adj h i).1.mpr eq.le
 · exact (h i.succ i.castSucc (by constructor <;> simp; omega)).mpr eq.ge
theorem vertexRows {P Q:Type u} [LinearOrder P] [LinearOrder Q] {n} {e:Fin (n+1)→P} {f:Fin (n+1)→Q}
 (h:VAgree 20 e f) (ha:RawAlt e):
 (rowSegs f).IsChain (fun a b=>a.dir≠b.dir) ∧
 (∀ k p i, walkRow (carryNineRule prm) k (rowSegs e) p i=walkRow (carryNineRule prm) k (rowSegs f) p i) ∧
 (∀ k,confirmedRow (carryNineRule prm) k (rowSegs e)=confirmedRow (carryNineRule prm) k (rowSegs f)) := by
 let z:Zigzag P:=⟨⟨rowSegs e,altSegs ha⟩,joined e⟩
 have hb:=vertexToBand (w:=19) h
 exact ⟨(zigTransfer hb (by decide) (altSegs ha) (joined e)).1,band19 z _ hb⟩
#print axioms vertexRows
end R2.Vertices
