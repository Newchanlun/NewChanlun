import Track
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.Head.Checked
namespace HBridge
open Phase
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
theorem uniqueFind {α} {f:α→Bool} {xs:List α} {a} (inA:a∈xs) (hit:f a=true)
    (un:∀x∈xs,f x=true→x=a) : xs.find? f=some a := by
  cases e:xs.find? f with
  | none=>exact False.elim (List.find?_eq_none.mp e a inA hit)
  | some x=>rw [un x (List.mem_of_find?_eq_some e) (List.find?_some e)]
theorem someOnly {α β} {f:α→Option β} {xs:List α} {a b} (inA:a∈xs) (hit:f a=some b)
    (un:∀x∈xs,∀z,f x=some z→z=b) : xs.findSome? f=some b := by
  cases e:xs.findSome? f with
  | none=>have h:=List.findSome?_eq_none_iff.mp e a inA;rw [hit] at h;contradiction
  | some z=>obtain ⟨l,x,r,eq,h,_⟩:=List.findSome?_eq_some_iff.mp e
            rw [un x (by rw [eq];simp) z h]
abbrev data := RailPeer.cs
abbrev atP := point
abbrev repair (u:List B) := penPivots.penRepair .preferLater (edge u) (data u)
def backTry (u:List B) (a b x:X) := if penPivots.equalExtreme x a && edge u x b then
  ((data u).find? (edge u · x)).map (·,x) else none
theorem beforeSound {u} (q:Q u) {a b} (va:valid u a) (vb:valid u b)
    {x v} (mx:x∈point u a::data u) (r:backTry u (point u a) (point u b) x=some v) :
    ∃y i, valid u y ∧ valid u i ∧ v=(point u y,point u i) ∧
      Index.eqv i a ∧ Index.edge i b ∧ Index.edge y i := by
  have mem:x∈data u:=by rcases List.mem_cons.mp mx with rfl|h;exact member va;exact h
  obtain ⟨i,vi,rfl⟩:=liftMem mem
  unfold backTry at r
  split at r <;> try contradiction
  rename_i test
  obtain ⟨z,find,rfl⟩:=Option.map_eq_some_iff.mp r
  obtain ⟨y,vy,rfl⟩:=liftMem (List.mem_of_find?_eq_some find)
  have z:=List.find?_some find
  rw [Bool.and_eq_true,equals q vi va,edges q vi vb] at test
  change edge u (point u y) (point u i)=true at z
  rw [edges q vy vi] at z
  exact ⟨y,i,vy,vi,rfl,of_decide_eq_true test.1,of_decide_eq_true test.2,of_decide_eq_true z⟩
theorem noPrepend {u} (q:Q u) (d:35≤N u) :
    beforeChoice (edge u) (data u) none (point u 5) (point u 10)=none := by
  apply List.findSome?_eq_none_iff.mpr
  intro x mx
  change backTry _ _ _ _=none
  cases e:backTry _ _ _ _ with
  | none=>rfl
  | some v=>obtain ⟨y,i,vy,_,_,eq,ib,yi⟩:=beforeSound q ⟨by decide,by omega⟩ ⟨by decide,by omega⟩ mx e
            exact False.elim (Index.noPre10 i ⟨eq,ib,y,vy.1,yi⟩)
theorem yesPrepend {u} (q:Q u) (d:35≤N u) :
    beforeChoice (edge u) (data u) none (point u 5) (point u 12)=some (point u 2,point u 7) := by
  have v {i:Nat} (a:0 < i) (b:i≤35):valid u i:=⟨a,by omega⟩
  have find:(data u).find? (edge u · (point u 7))=some (point u 2):=by
    apply uniqueFind (member (v (by decide) (by decide)))
    · rw [edges q (v (by decide) (by decide)) (v (by decide) (by decide))];rfl
    · intro x mx hit
      obtain ⟨i,vi,rfl⟩:=liftMem mx
      rw [edges q vi (v (by decide) (by decide)),decide_eq_true_eq] at hit
      rw [Index.firstPre i vi.1 hit]
  change (point u 5::data u).findSome? (backTry u (point u 5) (point u 12))=_
  apply someOnly (a:=point u 7) (.tail _ (member (v (by decide) (by decide))))
  · unfold backTry
    rw [equals q (v (i:=7) (by decide) (by decide)) (v (i:=5) (by decide) (by decide)),
      edges q (v (i:=7) (by decide) (by decide)) (v (i:=12) (by decide) (by decide)),find]
    rfl
  · intro x mx z h
    obtain ⟨y,i,vy,_,rfl,eq,ib,yi⟩:=beforeSound q (v (by decide) (by decide)) (v (by decide) (by decide)) mx h
    obtain rfl: i=7:=(Index.pre12 i).mp ⟨eq,ib,y,vy.1,yi⟩
    rw [Index.firstPre y vy.1 yi]
theorem noMid {u} (q:Q u) {a b} (va:valid u a) (vb:valid u b) (gap:b<a+15) :
    midChoice (edge u) (data u) (point u a) (point u b)=none := by
  apply List.findSome?_eq_none_iff.mpr
  intro x mx
  obtain ⟨i,vi,rfl⟩:=liftMem (List.mem_filter.mp mx).1
  split
  · rename_i ax
    cases h:List.find? _ _ with
    | none=>rfl
    | some y=>
      obtain ⟨j,vj,rfl⟩:=liftMem (List.mem_filter.mp (List.mem_of_find?_eq_some h)).1
      have z:=List.find?_some h
      change (edge u (point u i) (point u j) && edge u (point u j) (point u b))=true at z
      rw [edges q va vi,decide_eq_true_eq] at ax
      rw [Bool.and_eq_true,edges q vi vj,edges q vj vb] at z
      exact False.elim (Index.noMid gap ⟨i,j,ax,of_decide_eq_true z.1,of_decide_eq_true z.2⟩)
  · rfl
/-- 一个非尾槽的择优。首槽没有前驱，内部槽由 p 指定前驱中心。 -/
def predI (p:Option Nat) (i:Nat):Prop:=∀j∈p,Index.edge j i
theorem prefTest {u} (q:Q u) {p:Option Nat} (vp:∀j∈p,valid u j) {a b i}
    (va:valid u a) (vb:valid u b) (vi:valid u i) :
    (penPivots.preferPivot .preferLater (point u i) (point u a) &&
       (p.map (point u)).all (edge u · (point u i)) && edge u (point u i) (point u b))=true ↔
    Index.prefer i a ∧ predI p i ∧ Index.edge i b := by
  rw [prefs q vi va,edges q vi vb]
  cases p with
  | none=>simp [predI]; omega
  | some j=>simp only [Option.map_some,Option.all_some,edges q (vp j rfl) vi,Bool.and_eq_true,decide_eq_true_eq,and_assoc];simp only [predI,Option.mem_some_iff,forall_eq,forall_eq'];simp only [Index.edge,and_assoc]
theorem pass {u} (q:Q u) {p:Option Nat} (vp:∀j∈p,valid u j) {a b}
    (va:valid u a) (vb:valid u b) (no:beforeChoice (edge u) (data u) (p.map (point u)) (point u a) (point u b)=none)
    (np:∀i,valid u i→Index.prefer i a→predI p i→Index.edge i b→False)
    (gap:b<a+15) (t:List X) :
    repair u (p.map (point u)) (point u a::point u b::t)=
       (repair u (some (point u a)) (point u b::t)).map (point u a::·) := by
  have pr:preferChoice .preferLater (edge u) (data u) (p.map (point u)) (point u a) (point u b)=none:=by
    apply List.find?_eq_none.mpr
    intro x m hit;obtain ⟨i,vi,rfl⟩:=liftMem m
    obtain ⟨h,l,r⟩:=(prefTest q vp va vb vi).mp hit
    exact np i vi h l r
  rw [repair,fullSlot];simp [slot,no,pr,noMid q va vb gap,repair]
theorem release {u} (q:Q u) {p a:Nat} (pp:p+5=a) (ap:a=10 ∨ a=15 ∨ 20≤a)
    (vp:valid u p) (va:valid u a) (vb:valid u (a+7)) (t:List X) :
    repair u (some (point u p)) (point u a::point u (a+7)::t)=
      some (point u (a+2)::point u (a+7)::t) := by
  have vd:valid u (a+2):=⟨by omega,by have:=vb.2;omega⟩
  have pv:∀j∈some p,valid u j:=by simpa using vp
  have pick:preferChoice .preferLater (edge u) (data u) (some (point u p)) (point u a) (point u (a+7))=some (point u (a+2)):=by
    apply uniqueFind (member vd)
    · apply (prefTest (p:=some p) q pv va vb vd).mpr
      obtain ⟨pr,e,f⟩:=(Index.release (x:=a+2) pp ap).mpr rfl
      exact ⟨pr,by simpa [predI] using e,f⟩
    · intro x mx hit;obtain ⟨i,vi,rfl⟩:=liftMem mx
      obtain ⟨pr,l,r⟩:=(prefTest (p:=some p) q pv va vb vi).mp hit
      rw [(Index.release pp ap).mp ⟨pr,l p rfl,r⟩]
  rw [repair,fullSlot];simp [slot,beforeChoice,pick]
end HBridge
