import GridTicks
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Center
open Chan.Proofs.TrendTypeBasics R2.GridDepth R2.StreamDepth
namespace R2.FinitePair
def Trend {P:Type} [LinearOrder P] {xs:List (Seg P)} (f:Finished xs):Prop :=
 classifyTrend f=some .uptrend ∨ classifyTrend f=some .downtrend
theorem atLeastTwo {P:Type} [LinearOrder P] {xs:List (Seg P)} {f:Finished xs} (t:Trend f):
 2≤f.centers.length := t.elim (fun h=>((classifyTrend_eq_uptrend_iff f).mp h).1)
 (fun h=>((classifyTrend_eq_downtrend_iff f).mp h).1)
theorem splicedFour {P:Type} [LinearOrder P] {xs:List (Seg P)} {l r f:Finished xs}
 (tl:Trend l) (tr:Trend r) {bs cs ds:List (Center P)}
 (full:f.centers=bs++l.centers++cs++r.centers++ds):4≤f.centers.length := by
 rw [full];simp only [List.length_append];have :=atLeastTwo tl;have :=atLeastTwo tr;omega

private theorem fourNums {G m:Nat} {p:Fin G→ℚ} (hp:StrictMono p)
 {a b c d y:Seg ℚ} (ha:bracket p m a) (hb:bracket p m b) (hc:bracket p m c) (hd:bracket p m d)
 (ya:y.range.contains a.range) (yd:y.range.contains d.range)
 (ab:a.range.hi<b.range.lo) (bc:b.range.hi<c.range.lo) (cd:c.range.hi<d.range.lo):bracket p (4*m) y:=by
 obtain ⟨i,j,ij,yi,aj,sp⟩:=ha;obtain ⟨k,l,kl,bk,bl,sq⟩:=hb
 obtain ⟨u,v,uv,cu,cv,sr⟩:=hc;obtain ⟨w,x,wx,dw,dx,ss⟩:=hd
 have jk:j<k:=hp.lt_iff_lt.mp (aj.trans_lt (ab.trans_le bk))
 have lu:l<u:=hp.lt_iff_lt.mp (bl.trans_lt (bc.trans_le cu))
 have vw:v<w:=hp.lt_iff_lt.mp (cv.trans_lt (cd.trans_le dw))
 have g1:j.val<k.val:=jk;have g2:l.val<u.val:=lu;have g3:v.val<w.val:=vw
 exact ⟨i,x,by exact le_trans ij (le_trans jk.le (le_trans kl (le_trans lu.le (le_trans uv (le_trans vw.le wx))))),
   ya.1.trans yi,dx.trans yd.2,by omega⟩

theorem stepBlock {G m:Nat} {p:Fin G→ℚ} (hp:StrictMono p)
 {xs:List (Seg ℚ)} (f:Finished xs) (ht:Trend f) (len:4≤f.centers.length)
 {dir:CoarseDirPolicy} {y:Seg ℚ} (hco:BlockRule.coarsen xs f.first f.stop dir=some y)
 (h:∀a∈xs,bracket p m a):bracket p (4*m) y := by
 let z (i:Fin 4):=f.centers[i.val]'(by omega)
 have anch (i:Fin 4) := anchor f (z:=z i) (List.getElem_mem ..)
 have ob (i:Fin 4):bracket p m (z i).a:=h _ (List.mem_of_mem_drop (List.mem_of_mem_take (anch i).1))
 have inc (i:Fin 4):y.range.contains (z i).a.range:=encloses hco (anch i).1
 have cross (i j:Fin 4) (lt: (z i).zZone.hull.hi<(z j).zZone.hull.lo):
     (z i).a.range.hi<(z j).a.range.lo:=
    (anch i).2.2.trans_lt (lt.trans_le (anch j).2.1)
 rcases ht with up|dn
 · have ch:=(classifyTrend_eq_uptrend_iff f).mp up
   have A:=List.isChain_iff_getElem.mp ch.2
   exact fourNums hp (ob 0) (ob 1) (ob 2) (ob 3) (inc 0) (inc 3)
    (cross 0 1 (A 0 (by omega))) (cross 1 2 (A 1 (by omega))) (cross 2 3 (A 2 (by omega)))
 · have ch:=(classifyTrend_eq_downtrend_iff f).mp dn
   have A:=List.isChain_iff_getElem.mp ch.2
   exact fourNums hp (ob 3) (ob 2) (ob 1) (ob 0) (inc 3) (inc 0)
    (cross 3 2 (A 2 (by omega))) (cross 2 1 (A 1 (by omega))) (cross 1 0 (A 0 (by omega)))

def PairStep (s t:Stage ℚ):Prop:=
 ∃ dir raw lc, s.ascend dir raw=some (lc,t) ∧ ∀ij∈lc.zip lc.tail,
 ∃ f:Finished s.items, f.first=ij.1 ∧ f.stop=ij.2 ∧ Trend f ∧ 4≤f.centers.length
inductive PairTower : Nat→Stage ℚ→Stage ℚ→Prop
 | zero (s):PairTower 0 s s
 | succ {d s u t}:PairStep s u→PairTower d u t→PairTower (d+1) s t

theorem width {G d:Nat} {p:Fin G→ℚ} (hp:StrictMono p) {s t:Stage ℚ} (tw:PairTower d s t)
 (m:Nat) (h:∀a∈s.items,bracket p m a):∀a∈t.items,bracket p (4^d*m) a :=by
 induction tw generalizing m with
 | zero=>simpa using h
 | @succ d s u t c _ ih=>
   obtain ⟨dir,raw,lc,he,hf⟩:=c
   have next (y:Seg ℚ) (hy:y∈u.items):bracket p (4*m) y:=by
     obtain ⟨ij,hin,co⟩:=ofAscend he hy;obtain ⟨f,fl,fr,ft,fn⟩:=hf ij hin
     rw [←fl,←fr] at co;exact stepBlock hp f ft fn co h
   simpa only [pow_succ,Nat.mul_assoc] using ih _ next

theorem tickBound {G d:Nat} {p:Fin G→ℚ} (hp:StrictMono p) (hs:List ℚ)
 (hg:∀v∈hs,∃i,p i=v) {top:Stage ℚ}
 (tw:PairTower d (Stage.bottom (closedTicks hs)) top) (ne:top.items≠[]):2*4^d≤G :=by
 obtain ⟨a,ha⟩:=List.exists_mem_of_ne_nil _ ne
 have h0 (s:Seg ℚ) (hm:s∈(closedTicks hs).items):bracket p 2 s:=by
   obtain ⟨i,j,ij,li,hj⟩:=tickLeaves p hp hs hg s hm
   have gap:i.val<j.val:=ij;exact ⟨i,j,ij.le,li,hj,by omega⟩
 obtain ⟨i,j,_,_,_,hw⟩:=width hp tw 2 h0 a ha
 have hj:=j.isLt;rw [Nat.mul_comm];omega

theorem atMostTwo {d:Nat} (h:2*4^d≤101):d≤2 :=by
 by_contra! hh
 have h3:3≤d:=by omega
 have e:=Nat.pow_le_pow_right (by decide:0<4) h3
 norm_num at e;omega
#print axioms tickBound
end R2.FinitePair
