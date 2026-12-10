import BandUniversal
import BandGap
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Path
open Chan.Proofs.SmallModelSegs Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower ChanLab.Tower R2.CanonDeep
namespace R2.BandCert
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def Sufficient (w : Nat) : Prop := ∀ {A B : Type} [LinearOrder A] [LinearOrder B]
 (xs : Zigzag A) (ys : List (Seg B)), AgreeOn (Band w) xs.val.items ys →
 (∀ k p i, walkRow rule k xs.val.items p i=walkRow rule k ys p i) ∧
 ∀ k, confirmedRow rule k xs.val.items=confirmedRow rule k ys
theorem weakenBand {A B : Type _} [LinearOrder A] [LinearOrder B] {xs : List (Seg A)} {ys : List (Seg B)}
 {w v : Nat} (h:AgreeOn (Band w) xs ys) (hv:v≤w) : AgreeOn (Band v) xs ys := by
 exact ⟨h.1,h.2.1,fun a b q=>h.2.2 a b ⟨le_trans q.1 (by omega),le_trans q.2 (by omega)⟩⟩
theorem noSmall {w : Nat} (h:w≤5) : ¬ Sufficient w := by
 intro s
 let z:Zigzag Nat:=⟨⟨Witness.xs,Witness.zx.1⟩,Witness.zx.2⟩
 have e:walkRow rule 0 Witness.xs [] 0=walkRow rule 0 Witness.ys [] 0:=
   (s z _ (weakenBand Witness.band5 h)).1 0 [] 0
 rw [Witness.readouts.1,Witness.readouts.2.1] at e
 contradiction
theorem leastBound : ∃ w, Sufficient w ∧ (∀ v,Sufficient v → w≤v) ∧ 6≤w ∧ w≤19 := by
 classical
 have he:∃w,Sufficient w:=⟨19,fun x ys h=>band19 x ys h⟩
 refine ⟨Nat.find he,Nat.find_spec he,fun _ hv=>Nat.find_min' he hv,?_,Nat.find_min' he (fun x ys h=>band19 x ys h)⟩
 by_contra! hn
 exact noSmall (by omega) (Nat.find_spec he)

def ratEmbed : OrderEmb Nat ℚ := ⟨Nat.cast,fun _ _=>Nat.cast_le⟩
/-- 有理价的交替非共端反例；切点差异不仅是区间表示失真。 -/
theorem rationalGap :
 ∃ xs ys : List (Seg ℚ), AgreeOn (Band 19) xs ys ∧
 xs.IsChain (fun a b=>a.dir≠b.dir) ∧ ys.IsChain (fun a b=>a.dir≠b.dir) ∧
 walkRow rule 0 xs [] 0=[32] ∧ walkRow rule 0 ys [] 0=[4] ∧
 confirmedRow rule 0 xs=[32] ∧ confirmedRow rule 0 ys=[] := by
 let f:=Seg.mapEmb ratEmbed
 have mm (zs: List (Seg Nat)):
    walkRow rule 0 (zs.map f) [] 0=walkRow rule 0 zs [] 0 ∧
    confirmedRow rule 0 (zs.map f)=confirmedRow rule 0 zs:=by
   have h:=carryNine_orderInvariant prm 0 zs ratEmbed
   exact ⟨walkRowOfEq 0 _ _ (List.length_map _).symm (fun p i j=>(h p i j).1) [] 0,
    confirmedWalkOfEq 0 _ _ (List.length_map _).symm (fun p i j=>(h p i j).1) (fun p i j=>(h p i j).2) [] 0⟩
 refine ⟨Gap.x.map f,Gap.y.map f,agreeTrans (agreeTrans (agreeSymm (mapAgree _ _ ratEmbed)) Gap.agree) (mapAgree _ _ ratEmbed),
 List.isChain_map_of_isChain f (fun _ _ h=>h) Gap.alt.1,List.isChain_map_of_isChain f (fun _ _ h=>h) Gap.alt.2,
 (mm _).1.trans Gap.read.1,(mm _).1.trans Gap.read.2.1,(mm _).2.trans Gap.read.2.2.1,(mm _).2.trans Gap.read.2.2.2⟩

/-- 长折线即使满足 Band 19，两个远端点的全局价格次序仍可翻转。 -/
abbrev longX:=Witness.segsOfPricesNat (Witness.sawNat 19 6 100)
abbrev longY:=Witness.segsOfPricesNat (Witness.sawNat 19 1 70)
theorem strictlyLocal : AgreeOn (Band 19) longX longY ∧
 longX.IsChain (fun a b=>a.dir≠b.dir) ∧ (∀p∈longX.zip longX.tail,p.1.zigEnd=p.2.zigStart) ∧
 ¬ SameSegOrderType longX longY := by
 refine ⟨ofFinite ⟨rfl,by decide +kernel,by decide +kernel,by unfold Band;decide +kernel⟩,by decide +kernel,
   (zipchain longX (fun a b=>a.zigEnd=b.zigStart)).mpr (by decide +kernel),?_⟩
 intro h
 have q:=h.2 0 21 _ _ _ _ (List.getElem?_eq_getElem (l:=longX) (by decide)) (List.getElem?_eq_getElem (l:=longX) (by decide))
    (List.getElem?_eq_getElem (l:=longY) (by decide)) (List.getElem?_eq_getElem (l:=longY) (by decide)) 1 0
 exact (by decide +kernel : ¬(segPrice longX[0] 1≤segPrice longX[21] 0 ↔segPrice longY[0] 1≤segPrice longY[21] 0)) q
#print axioms leastBound
#print axioms rationalGap
#print axioms strictlyLocal
end R2.BandCert
