import Depth
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Center
open Chan.Proofs.TrendTypeBasics Chan.Proofs.CenterBasics R2.CanonDeep
namespace R2.GridDepth
variable {P:Type} [LinearOrder P]
/-- 两枢取同块中相邻的前两枢，不把别块的分离借来使用。 -/
theorem neighbors {xs:List (Seg P)} (b:Finished xs)
 (ht:classifyTrend b=some .uptrend ∨ classifyTrend b=some .downtrend) :
 ∃ a c:Center P, a∈b.centers ∧ c∈b.centers ∧ (a,c)∈b.centers.zip b.centers.tail ∧
   (gapUp a.zZone.hull c.zZone.hull ∨ gapDown a.zZone.hull c.zZone.hull) := by
 have pair (R:Center P→Center P→Prop) (h:2≤b.centers.length) (ch:b.centers.IsChain R) :
    ∃ a c:Center P, a∈b.centers ∧ c∈b.centers ∧ (a,c)∈b.centers.zip b.centers.tail ∧ R a c := by
   cases he:b.centers with
   | nil=>simp [he] at h
   | cons a rest=>
     cases rest with
     | nil=>simp [he] at h
     | cons c cs=>
       rw [he] at ch
       refine ⟨a,c,by simp,by simp,by simp,?_⟩
       exact (List.isChain_iff_getElem.mp ch) 0 (by simp)
 rcases ht with ht|ht
 · obtain ⟨h,c⟩:=(classifyTrend_eq_uptrend_iff b).mp ht
   obtain ⟨a,d,ha,hd,hm,hg⟩:=pair _ h c;exact ⟨a,d,ha,hd,hm,Or.inl hg⟩
 · obtain ⟨h,c⟩:=(classifyTrend_eq_downtrend_iff b).mp ht
   obtain ⟨a,d,ha,hd,hm,hg⟩:=pair _ h c;exact ⟨a,d,ha,hd,hm,Or.inr hg⟩
private theorem getInSlice {α:Type} (xs:List α) (s t k:Nat) (h:s≤k) (h':k<t) :
 (xs.extract s t)[k-s]?=xs[k]? := by
   rw [List.extract,List.getElem?_take_of_lt (by omega),List.getElem?_drop];congr 1;omega
/-- z.a 是完整首段，同时属于教义 Z 段；不能把所有 cover 段都塞进 zZone。 -/
theorem anchor {xs:List (Seg P)} (b:Finished xs) {z:Center P} (hz:z∈b.centers) :
 z.a∈xs.extract b.first b.stop ∧ z.zZone.hull.contains z.a.range := by
 obtain ⟨h1,h2,he⟩:=b.inside z hz
 have h3:z.start<z.stop:=by simp [Center.stop,Center.cover]
 have ha : xs[z.start]?=some z.a := by
   have eq:=getInSlice xs z.start z.stop z.start (by omega) h3
   rw [he] at eq
   simpa [Center.cover] using eq.symm
 exact ⟨List.mem_of_getElem? ((getInSlice xs b.first b.stop z.start h1 (by omega)).trans ha),
   zZone_hull_contains_zSegs z z.a (by simp [Center.zSegs,Center.cover])⟩

/-- 主线 BlockRule.coarsen 的完整段包络；不是只用起终价。 -/
theorem encloses {xs:List (Seg P)} {i j:Nat} {dir:CoarseDirPolicy} {s x:Seg P}
 (h:BlockRule.coarsen xs i j dir=some s) (hx:x∈xs.extract i j) : s.range.contains x.range := by
 unfold BlockRule.coarsen at h
 split_ifs at h with hbd
 cases he:xs.extract i j with
 | nil=>simp [he] at h
 | cons a l=>
   simp only [he,Option.some.injEq] at h;subst h
   rw [he] at hx
   rcases List.mem_cons.mp hx with rfl|hmem
   · exact Chan.Proofs.OrderIntervals.hullInterval_contains_head _ _
   · exact Chan.Proofs.OrderIntervals.hullInterval_contains_mem _ _ (List.mem_map_of_mem hmem)
private theorem extractMem {α:Type} {xs:List α} {x:α} {i j:Nat} (h:x∈xs.extract i j) : x∈xs :=
 List.mem_of_mem_drop (List.mem_of_mem_take h)
/-- 先按价低、高排两条子段；它们是块内两个相邻中枢各自的确切首段（下跌时交换次序）。 -/
theorem splitPrice {xs:List (Seg P)} (b:Finished xs) {dir:CoarseDirPolicy} {s:Seg P}
 (co:BlockRule.coarsen xs b.first b.stop dir=some s)
 (ht:classifyTrend b=some .uptrend ∨ classifyTrend b=some .downtrend) :
 ∃ a c:Seg P, a∈xs.extract b.first b.stop ∧ c∈xs.extract b.first b.stop ∧
    s.range.contains a.range ∧ s.range.contains c.range ∧ a.range.hi<c.range.lo := by
 obtain ⟨z,w,hz,hw,_,sep⟩:=neighbors b ht
 obtain ⟨mz,cz⟩:=anchor b hz;obtain ⟨mw,cw⟩:=anchor b hw
 rcases sep with up|dn
 · exact ⟨z.a,w.a,mz,mw,encloses co mz,encloses co mw,cz.2.trans_lt (lt_of_lt_of_le up cw.1)⟩
 · exact ⟨w.a,z.a,mw,mz,encloses co mw,encloses co mz,cw.2.trans_lt (lt_of_lt_of_le dn cz.1)⟩

/-- 实际 ascend 中的每个输出段，确实由局部相邻切点间的完整块产生。 -/
private theorem mapMMem {α β:Type} (f:α→Option β) (ls:List α) {ys:List β}
 (h:ls.mapM f=some ys) {y:β} (hy:y∈ys) : ∃ a∈ls, f a=some y := by
 induction ls generalizing ys with
 | nil=>simp at h;subst ys;simp at hy
 | cons a as ih=>
   rw [List.mapM_cons] at h
   cases ha:f a <;> cases hb:as.mapM f <;> simp [ha,hb] at h
   subst ys;rcases List.mem_cons.mp hy with rfl|hm
   · exact ⟨a,List.mem_cons_self,ha⟩
   · obtain ⟨c,hc,eq⟩:=ih hb hm;exact ⟨c,List.mem_cons_of_mem _ hc,eq⟩
theorem ofAscend {s t:Stage P} {dir:CoarseDirPolicy} {raw lc:List Nat}
 (h:s.ascend dir raw=some (lc,t)) {y:Seg P} (hy:y∈t.items) :
 ∃ ij∈lc.zip lc.tail,BlockRule.coarsen s.items ij.1 ij.2 dir=some y := by
 unfold Stage.ascend at h
 split at h
 · contradiction
 · cases he:(List.map (fun j=>s.raw.idxOf j) raw |>.zip (List.map (fun j=>s.raw.idxOf j) raw).tail).mapM (m:=Option) (fun p=>BlockRule.coarsen s.items p.1 p.2 dir) <;> simp [he] at h
   obtain ⟨rfl,rfl⟩:=h
   exact mapMMem _ _ he hy
/-- 真实 CertifiedStep 把上一层全部块与输出逐一对齐；无需把二叉树作为假设。 -/
theorem children {s t:Stage ℚ} (hc:CertifiedStep s t) {y:Seg ℚ} (hy:y∈t.items) :
 ∃ a c:Seg ℚ, a∈s.items ∧ c∈s.items ∧ y.range.contains a.range ∧
   y.range.contains c.range ∧ a.range.hi<c.range.lo := by
 obtain ⟨_,_,bs,ha,_,hids,_,ht⟩:=hc
 obtain ⟨ij,hm,hco⟩:=ofAscend ha hy
 rw [←hids] at hm
 obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hm
 obtain ⟨a,c,ma,mc,ca,cc,sep⟩:=splitPrice b hco (ht b hb)
 exact ⟨a,c,extractMem ma,extractMem mc,ca,cc,sep⟩
end R2.GridDepth
