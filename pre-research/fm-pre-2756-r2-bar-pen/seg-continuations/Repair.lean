import Prefix
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec
namespace R2.Future
universe u v
variable {P:Type u} [LinearOrder P]
def beforeChoice (e:Fr P→Fr P→Bool) (data:List (Fr P)) (prior:Option (Fr P)) (a b:Fr P):Option (Fr P×Fr P):=
 if prior.isNone then (a::data).findSome? (fun x=>if penPivots.equalExtreme x a && e x b then (data.find? (e · x)).map (·,x) else none) else none
def preferChoice (tie:PenTiePolicy) (e:Fr P→Fr P→Bool) (data:List (Fr P)) (prior:Option (Fr P)) (a b:Fr P):Option (Fr P):=
 data.find? (fun x=>penPivots.preferPivot tie x a && prior.all (e · x) && e x b)
def midChoice (e:Fr P→Fr P→Bool) (data:List (Fr P)) (a b:Fr P):Option (Fr P×Fr P):=
 let pool:=data.filter (fun x=>a.first<x.first && x.first<b.first)
 pool.findSome? (fun x=>if e a x then (pool.find? (fun y=>e x y && e y b)).map (x,·) else none)
def slot (tie:PenTiePolicy) (e:Fr P→Fr P→Bool) (data:List (Fr P)) (prior:Option (Fr P)) (a b:Fr P) (t:List (Fr P)) (k:Option (List (Fr P))):Option (List (Fr P)):=
 match beforeChoice e data prior a b with
 | some (x,y)=>some (x::y::b::t)
 | none=>match preferChoice tie e data prior a b with
   | some x=>some (x::b::t)
   | none=>match midChoice e data a b with
     | some (x,y)=>some (a::x::y::b::t)
     | none=> k
theorem fullSlot (tie:PenTiePolicy) (e:Fr P→Fr P→Bool) (data:List (Fr P)) (prior:Option (Fr P)) (a b:Fr P) (t:List (Fr P)):
 penPivots.penRepair tie e data prior (a::b::t)=slot tie e data prior a b t ((penPivots.penRepair tie e data (some a) (b::t)).map (a::·)):=by
 rw [penPivots.penRepair]
 let k:=(penPivots.penRepair tie e data (some a) (b::t)).map (a::·)
 let fallback := match preferChoice tie e data prior a b with
   | some x=>some (x::b::t)
   | none=> match midChoice e data a b with
     | some (x,y)=>some (a::x::y::b::t)
     | none=>k
 change (match beforeChoice e data prior a b,(none:Option (Fr P×Fr P)) with
   | some (x,y),_=>some (x::y::b::t)
   | _,some (x,y)=>some [x,y]
   | _,_=>fallback) = (match beforeChoice e data prior a b with
   | some (x,y)=>some (x::y::b::t)
   | none=>fallback)
 cases beforeChoice e data prior a b <;> rfl
section Lists
variable {A:Type u} {B:Type v}
theorem sameSome (xs ys:List A) (f g:A→Option B) (start:∀x∈xs,f x=g x) (end':∀y∈ys,f y=none):
 (xs++ys).findSome? f=xs.findSome? g:=by
 rw [List.findSome?_append,List.findSome?_eq_none_iff.mpr end',Option.or_none]
 induction xs with
 | nil=>rfl
 | cons x t ih=>simp only [List.findSome?_cons,start x (by simp),ih (fun z h=>start z (by simp [h]))]
theorem sameFind (xs ys:List A) (f g:A→Bool) (start:∀x∈xs,f x=g x) (end':∀y∈ys,f y=false):
 (xs++ys).find? f=xs.find? g:=by
 have z:ys.find? f=none:=List.find?_eq_none.mpr (fun y hy=>by simp [end' y hy])
 rw [List.find?_append,z,Option.or_none]
 induction xs with
 | nil=>rfl
 | cons x t ih=>simp only [List.find?_cons,start x (by simp),ih (fun z h=>start z (by simp [h]))]
end Lists
/-- 旧终点上的边值仍等于原前缀；新增候选绝不能形成向旧终点的边。 -/
theorem localStable (tie:PenTiePolicy) (e f:Fr P→Fr P→Bool) (pre extra:List (Fr P)) (prior:Option (Fr P)) (a b:Fr P)
 (am:a∈pre) (bm:b∈pre)
 (agree:∀z∈pre,∀x,f x z=e x z)
 (back:∀x∈extra,∀z∈pre,f x z=false)
 (order:∀x∈extra,b.first≤x.first):
 beforeChoice f (pre++extra) prior a b=beforeChoice e pre prior a b ∧
 preferChoice tie f (pre++extra) prior a b=preferChoice tie e pre prior a b ∧
 midChoice f (pre++extra) a b=midChoice e pre a b:=by
 constructor
 · unfold beforeChoice;split
   · change ((a::pre)++extra).findSome? _=_
     apply sameSome
     · intro x hx;have h:x∈pre:=(List.mem_cons.mp hx).elim (fun eq=>eq ▸ am) id
       rw [agree b bm x];split
       · rw [sameFind pre extra _ _ (fun y _=>agree _ h y) (fun y hy=>back y hy _ h)]
       · rfl
     · intro x hx;simp [back x hx b bm]
   · rfl
 constructor
 · unfold preferChoice;apply sameFind
   · intro x hx;rw [agree b bm x];cases prior <;> simp [agree x hx]
   · intro x hx;simp [back x hx b bm]
 · unfold midChoice
   have no:(extra.filter (fun x=>decide (a.first<x.first) && decide (x.first<b.first)))=[]:=by
     apply List.filter_eq_nil_iff.mpr;intro x hx;simp [not_lt_of_ge (order x hx)]
   rw [List.filter_append,no,List.append_nil]
   let pool:=pre.filter (fun x=>decide (a.first<x.first) && decide (x.first<b.first))
   have all:∀ {x},x∈pool→x∈pre:=fun h=>List.mem_of_mem_filter h
   change pool.findSome? _=pool.findSome? _
   apply (show ∀f g:Fr P→Option (Fr P×Fr P), (∀x∈pool,f x=g x)→pool.findSome? f=pool.findSome? g from fun f g h=>by simpa using sameSome pool [] f g h (by simp))
   intro x hx;rw [agree _ (all hx) a]
   split
   · congr 1;apply (show ∀f g:Fr P→Bool, (∀x∈pool,f x=g x)→pool.find? f=pool.find? g from fun f g h=>by simpa using sameFind pool [] f g h (by simp));intro y hy;rw [agree _ (all hy) x,agree _ bm y]
   · rfl
theorem stableSlotRaw (r:PenRule) (tie:PenTiePolicy) (bars rest:List (K P)) (prior:Option (Fr P)) (a b:Fr P)
 (ma:a∈scanLocalFractals bars) (mb:b∈scanLocalFractals bars)
 (list:List (Fr P)) (k:Option (List (Fr P))):
 slot tie (fun x y=>decide (ValidPenPair r (bars++rest) x y)) (scanLocalFractals (bars++rest)) prior a b list k=
 slot tie (fun x y=>decide (ValidPenPair r bars x y)) (scanLocalFractals bars) prior a b list k:=by
 obtain ⟨extra,eq,late⟩:=suffixScan bars rest
 have early (z:Fr P) (mz:z∈scanLocalFractals bars):z.center+1<bars.length:=by
   have:= (List.getElem?_eq_some_iff.mp (Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? bars mz).2.2).1
   unfold LocalFractal.center;omega
 have d:=localStable tie (fun x y=>decide (ValidPenPair r bars x y)) (fun x y=>decide (ValidPenPair r (bars++rest) x y)) _ extra prior a b ma mb
 obtain ⟨l,m,n⟩:=d (fun z mz x=>decide_eq_decide.mpr (validPenPair_congr_take r _ _ bars.length x z (by simp) (by have:=early z mz;omega)))
  (fun x hx z hz=>by
    apply decide_eq_false;intro h;have t:=h.2.1;have i:=late x hx;have j:=early z hz
    unfold LocalFractal.center at i j;omega)
  (fun x hx=>by have i:=late x hx;have j:=early b mb;unfold LocalFractal.center at i j;omega)
 simp only [slot,eq,l,m,n]
#print axioms stableSlotRaw
end R2.Future
