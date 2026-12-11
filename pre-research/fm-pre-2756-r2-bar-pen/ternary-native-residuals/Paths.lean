import RawClock
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs
namespace T3Local
abbrev Path := List (Fr F)
def Records (P:Path→Prop) (c:C F):Prop:=∀m∈members c,P (m.1::m.2)
def TopTwo (P:Path→Prop) : st F → Prop
  | a::b::_=>Records P a ∧ Records P b
  | _=>False
theorem linkProps (P:Path→Prop) (e:Edge) (x:Fr F) (c:C F) (w:Path)
    (g:Records P c) (ok:link (e · x) (some c)=some w):P w:=by
  simp only [link,Option.map_eq_some_iff] at ok
  obtain ⟨m,hm,rfl⟩:=ok
  exact g _ (List.mem_of_mem_filter (List.mem_of_mem_head? hm))
theorem oneRecord (P:Path→Prop) (x:Fr F) (w:Path) (ok:P (x::w)):Records P ⟨(x,w),[]⟩:=by
  intro m hm;simp only [members,List.mem_singleton] at hm;subst m;exact ok
theorem aug (P:Path→Prop) (x:Fr F) (w:Path) (c:C F) (g:Records P c) (ok:P (x::w)):
    Records P {c with laterRev:=(x,w)::c.laterRev}:=by
  intro m hm
  change m∈c.first::(x,w)::c.laterRev at hm
  rcases List.mem_cons.mp hm with first|rest
  · exact g _ (by simp [members,first])
  · rcases List.mem_cons.mp rest with rfl|old
    · exact ok
    · exact g _ (by simp [members,old])

/-- 只要栈高不下降，最新两帧所有成员路径共有的、对追加端点封闭的性质就会保留。 -/
theorem transport (P:Path→Prop) (up:∀x w,P w→P (x::w)) (e:Edge) (x:Fr F) (s:st F)
    (two:TopTwo P s) :
    let n:=applied (localPlan e x s) x s
    s.length≤n.length → TopTwo P n := by
  match s with
  | []|[_]=>contradiction
  | a::b::rest=>
    simp only [localPlan,List.head?_cons]
    split
    · cases z:link (e · x) (some b) with
      | none=>exact fun _=>two
      | some w=>exact fun _=>⟨aug _ x w a two.1 (up _ _ (linkProps _ _ _ _ _ two.2 z)),two.2⟩
    · split
      · simp only [undo₁,List.head?_cons];split
        · cases z:link (e · x) (some b) with
          | none=>exact fun _=>two
          | some w=>exact fun _=>⟨oneRecord _ x w (up _ _ (linkProps _ _ _ _ _ two.2 z)),two.2⟩
        · exact fun _=>two
      · cases z:link (e · x) (some a) with
        | some w=>exact fun _=>⟨oneRecord _ x w (up _ _ (linkProps _ _ _ _ _ two.1 z)),two.1⟩
        | none=>
          simp only [undo₁];split
          · cases y:link (e · x) rest.head? with
            | none=>exact fun _=>two
            | some w=>simp [onUndo,applied]
          · exact fun _=>two

theorem carry (P:Path→Prop) (up:∀x w,P w→P (x::w)) (pol:InitIncludePolicy) (h:List (Bar F))
    (pre extra:Path) (sc:scanLocalFractals (norm pol h)=pre++extra)
    (init:5≤(walkPre pol h pre).length ∧ TopTwo P (walkPre pol h pre)):
    Locked (stack oldPenRule (norm pol h)) ∨ TopTwo P (stack oldPenRule (norm pol h)) := by
  induction extra generalizing pre with
  | nil=>
    rw [List.append_nil] at sc
    exact .inr (by simpa only [stack,sc,walkPre] using init.2)
  | cons x more ih=>
    let s:=walkPre pol h pre
    let n:=penPivots.stepPivots (E pol h) s x
    have scan:=scanExact pol h pre more x sc
    by_cases fall:n.length<s.length
    · left;have lk:=(lossLock pol h pre more x sc fall).2 init.1
      unfold stack;rw [sc,List.foldl_append,List.foldl_cons];exact lockPersists _ _ _ lk
    · have no:=Nat.le_of_not_gt fall
      have carry:TopTwo P n:=by
        change applied (localPlan (E pol h) x s) x s = n at scan
        rw [←scan] at no ⊢
        exact transport _ up _ x s init.2 no
      have next:walkPre pol h (pre++[x])=n:=by simp [walkPre,n,s]
      apply ih (pre++[x]) (by simpa using sc)
      rw [next];exact ⟨init.1.trans no,carry⟩
#print axioms carry
end T3Local
