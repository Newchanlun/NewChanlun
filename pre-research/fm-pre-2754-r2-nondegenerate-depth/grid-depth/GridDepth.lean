import Children
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Basic
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order R2.CanonDeep
namespace R2.GridDepth
/-- 段内存在来自固定有序价表的两端见证，首末格号所夹的格位数不少于 m；
不要求中间各价位逐个有成交。单点叶允许两端是同一格。 -/
def bracket {G:Nat} (price:Fin G→ℚ) (m:Nat) (s:Seg ℚ) : Prop :=
 ∃ i j:Fin G, i≤j ∧ s.range.lo≤price i ∧ price j≤s.range.hi ∧ i.val+m≤j.val+1

theorem singleton {G:Nat} {price:Fin G→ℚ} {s:Seg ℚ} {i:Fin G}
 (ha:s.range.lo≤price i) (hb:price i≤s.range.hi) : bracket price 1 s :=
 ⟨i,i,le_rfl,ha,hb,le_rfl⟩

/-- 取低子段的左端、高子段的右端；两子段严格分离，故所用格号不可能相同。 -/
theorem double {G m:Nat} {price:Fin G→ℚ} (hp:StrictMono price)
 {a c y:Seg ℚ} (ha:bracket price m a) (hc:bracket price m c)
 (ya:y.range.contains a.range) (yc:y.range.contains c.range) (lt:a.range.hi<c.range.lo) :
 bracket price (2*m) y := by
 obtain ⟨i,j,hij,li,hj,sp⟩:=ha;obtain ⟨k,l,hkl,lk,hl,sq⟩:=hc
 have gap : j<k := hp.lt_iff_lt.mp (hj.trans_lt (lt.trans_le lk))
 have g:j.val<k.val:=gap
 exact ⟨i,l,(hij.trans gap.le).trans hkl,ya.1.trans li,hl.trans yc.2,by omega⟩

theorem oneStep {G m:Nat} {price:Fin G→ℚ} (hp:StrictMono price)
 {s t:Stage ℚ} (h:CertifiedStep s t) (hb:∀ a∈s.items, bracket price m a) :
 ∀ y∈t.items, bracket price (2*m) y := by
 intro y hy;obtain ⟨a,c,as0,cs0,ya,yc,hlt⟩:=children h hy
 exact double hp (hb a as0) (hb c cs0) ya yc hlt

/-- 直接对真实 Through 塔归纳，全部层共用同一个有限报价集合。 -/
theorem liveWidth {G k:Nat} {price:Fin G→ℚ} (hp:StrictMono price) {s t:Stage ℚ}
 (h:Through k s t) (m:Nat) (hb:∀ a∈s.items,bracket price m a) :
 ∀ y∈t.items, bracket price (2^k*m) y := by
 induction h generalizing m with
 | zero s=>simpa using hb
 | @succ k s mid t st _ ih=>
   intro y hy
   have ht:=ih (2*m) (oneStep hp st hb) y hy
   simpa only [pow_succ,Nat.mul_assoc] using ht

theorem cardinal_bound {G k m:Nat} {price:Fin G→ℚ} (hp:StrictMono price)
 {s t:Stage ℚ} (h:Through k s t) (hb:∀ a∈s.items,bracket price m a) (ne:t.items≠[]) :
 2^k*m ≤ G := by
 obtain ⟨a,ha⟩:=List.exists_mem_of_ne_nil _ ne
 obtain ⟨i,j,_,_,_,hh⟩:=liveWidth hp h m hb a ha
 have hj:=j.isLt;omega

theorem depth_bound {G k:Nat} {price:Fin G→ℚ} (hp:StrictMono price)
 {s t:Stage ℚ} (h:Through k s t)
 (hb:∀ a∈s.items,∃ i:Fin G,a.range.lo≤price i ∧ price i≤a.range.hi) (ne:t.items≠[]) :
 2^k≤G ∧ k≤G.log2 := by
 have hh:∀ a∈s.items,bracket price 1 a := by
   intro a ha;obtain ⟨i,hi,hj⟩:=hb a ha;exact singleton hi hj
 have hc:2^k≤G := by simpa using cardinal_bound hp h hh ne
 exact ⟨hc,(Nat.le_log2 (by have := Nat.two_pow_pos k;omega)).mpr hc⟩

/-- 若每个叶段确实含两个不同格点，最底层的“1 个格位”可提高到 2。 -/
theorem positive_leaf_bound {G k:Nat} {price:Fin G→ℚ} (hp:StrictMono price)
 {s t:Stage ℚ} (h:Through k s t)
 (hb:∀ a∈s.items,∃ i j:Fin G,i<j ∧ a.range.lo≤price i ∧ price j≤a.range.hi) (ne:t.items≠[]) :
 2^(k+1)≤G ∧ k+1≤G.log2 := by
 have hh:∀ a∈s.items,bracket price 2 a := by
   intro a ha;obtain ⟨i,j,lt,li,hj⟩:=hb a ha
   exact ⟨i,j,lt.le,li,hj,by have hg:i.val<j.val:=lt;omega⟩
 have hc:2^(k+1)≤G := by simpa only [pow_succ] using cardinal_bound hp h hh ne
 exact ⟨hc,(Nat.le_log2 (by have := Nat.two_pow_pos (k+1);omega)).mpr hc⟩

def quote {G:Nat} (base tick:ℚ) (i:Fin G):ℚ:=base+tick*i.val
theorem quotesIncrease {G:Nat} (base tick:ℚ) (ht:0<tick) : StrictMono (quote (G:=G) base tick) := by
 intro i j h;unfold quote;apply add_lt_add_right;apply mul_lt_mul_of_pos_left _ ht
 exact_mod_cast (show i.val<j.val from h)

/-- 以元计量的一般价宽界，用首末格的实际价差而非价格端点浮点取整。 -/
theorem spread {G k m:Nat} (base tick:ℚ) (ht:0<tick) {s t:Stage ℚ}
 (h:Through k s t) (hb:∀ a∈s.items,bracket (quote (G:=G) base tick) m a)
 {y:Seg ℚ} (hy:y∈t.items) :
 ((2^k*m:Nat):ℚ)*tick ≤ y.range.hi-y.range.lo+tick := by
 obtain ⟨i,j,_,li,hj,sp⟩:=liveWidth (quotesIncrease base tick ht) h m hb y hy
 have hq : (i.val:ℚ)+((2^k*m:Nat):ℚ)≤(j.val:ℚ)+1 := by exact_mod_cast sp
 have hm:=mul_le_mul_of_nonneg_right hq ht.le
 unfold quote at li hj;linarith

#print axioms splitPrice
#print axioms children
#print axioms liveWidth
#print axioms depth_bound
#print axioms positive_leaf_bound
#print axioms spread
end R2.GridDepth
