import Local
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec Chan.Proofs.PenInvariantsBase
open R2.Future R2.TernObs
namespace T3Local
abbrev Edge := Fr F → Fr F → Bool
def Supports (e:Edge) (a b:C F) : Prop := ∃m∈members b,e m.1 a.first.1=true
abbrev Tied (e:Edge) (s:st F) := s.IsChain (Supports e)
theorem found (ok:Fr F→Bool) (c:C F) :
    (∃w,link ok (some c)=some w) ↔ ∃m∈members c,ok m.1=true := by
  simp only [link]
  cases z:((members c).filter (fun m=>ok m.1)).head? with
  | none =>
    have empty:=List.head?_eq_none_iff.mp z
    simp only [Option.map_none,reduceCtorEq,exists_false,false_iff,not_exists,not_and]
    exact List.filter_eq_nil_iff.mp empty
  | some m =>
    have hm:=List.mem_filter.mp (List.mem_of_mem_head? z)
    exact ⟨fun _=>⟨_,hm⟩,fun _=>⟨_,rfl⟩⟩
theorem pushTied (e:Edge) (x:Fr F) (s:st F) (w:List (Fr F))
    (g:Tied e s) (le:link (e · x) s.head?=some w) : Tied e (⟨(x,w),[]⟩::s) := by
  cases s with
  | nil=>exact .singleton _
  | cons c t=>exact List.isChain_cons_cons.mpr ⟨(found _ c).mp ⟨w,le⟩,g⟩
theorem undoTied (e:Edge) (x:Fr F) (s:st F) (g:Tied e s) (w:List (Fr F)) (t:st F)
    (he:undo (e · x) (penPivots.betterExtreme x) s=some (w,t)) :
    Tied e (⟨(x,w),[]⟩::t) := by
  match s with
  | []=>simp [undo] at he
  | [p]=>simp only [undo,List.head?_nil,link] at he;split at he <;> simp_all
  | a::b::rest=>
    rw [undo] at he;split at he
    · cases z:link (e · x) (some b) with
      | none=>simp only [List.head?_cons,z] at he
              exact undoTied _ _ _ g.tail.tail _ _ he
      | some v=>simp only [List.head?_cons,z,Option.some.injEq,Prod.mk.injEq] at he
                obtain ⟨rfl,rfl⟩:=he;exact pushTied _ _ _ _ g.tail z
    · contradiction
termination_by s.length
theorem applyUndoTied (e:Edge) (x:Fr F) (s orig:st F) (g:Tied e s) (og:Tied e orig):
    Tied e (applied (onUndo (undo (e · x) (penPivots.betterExtreme x) s)) x orig) := by
  cases h:undo (e · x) (penPivots.betterExtreme x) s with
  | none=>exact og
  | some p=>exact undoTied e x s g p.1 p.2 h
theorem tiedStep (e:Edge) (s:st F) (x:Fr F) (g:Tied e s) : Tied e (penPivots.stepPivots e s x) := by
  rw [←trueStep]
  cases s with
  | nil=>exact .singleton _
  | cons a t=>
    simp only [plan];split
    · cases z:link (e · x) t.head? with
      | none=>exact g
      | some w=>cases t with
                | nil=>exact .singleton _
                | cons b u=>exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp g).1,g.tail⟩
    · split
      · exact applyUndoTied _ _ _ _ g g
      · cases z:link (e · x) (some a) with
        | none=>exact applyUndoTied _ _ _ _ g.tail g
        | some w=>exact pushTied _ _ _ _ g z
theorem tiedFold (e:Edge) (ds:List (Fr F)) (s:st F) (g:Tied e s):
    Tied e (ds.foldl (penPivots.stepPivots e) s) := by
  induction ds generalizing s with
  | nil=>exact g
  | cons a t ih=>exact ih _ (tiedStep e s a g)

def Earlier (pol:InitIncludePolicy) (h:List (Bar F)) (x:Fr F) (s:st F) : Prop :=
  ∀c∈s,∀m∈members c,m.1∈scanLocalFractals (norm pol h) ∧ m.1.first<x.first
theorem earlyTail {pol h x c s} (a:Earlier pol h x (c::s)) : Earlier pol h x s :=
  fun z hz=>a z (by simp [hz])
theorem immediate (pol:InitIncludePolicy) (h:List (Bar F)) (x:Fr F) (a b:C F) (t:st F)
    (mx:x∈scanLocalFractals (norm pol h)) (seen:Earlier pol h x (a::b::t))
    (g:Tied (E pol h) (a::b::t)) (snd:Sound (a::b::t)) (be:penPivots.betterExtreme x a.first.1=true):
    (∃w,link (E pol h · x) (some b)=some w) ∧ Twin (mark x) (mark b.first.1)
    := by
  obtain ⟨m,hm,ed⟩:=(List.isChain_cons_cons.mp g).1
  have ⟨good,pair⟩:=replaceEdge pol h _ _ _ (seen b (by simp) m hm).1 mx ed
    (seen a (by simp) a.first (by simp [members])).2 be
  refine ⟨(found _ _).mpr ⟨m,hm,good⟩,?_⟩
  rw [←(snd.2.1 m hm).1];exact pair

def undo₁ (ok better:Fr F→Bool) : st F → Option (List (Fr F) × st F)
  | []=>none
  | a::t=>if better a.first.1 then (link ok t.head?).map (·,t) else none

theorem boundedUndo (pol:InitIncludePolicy) (h:List (Bar F)) (x:Fr F) (s:st F)
    (mx:x∈scanLocalFractals (norm pol h)) (seen:Earlier pol h x s)
    (g:Tied (E pol h) s) (snd:Sound s) :
    undo (E pol h · x) (penPivots.betterExtreme x) s =
    undo₁ (E pol h · x) (penPivots.betterExtreme x) s := by
  match s with
  | []=>rfl
  | [a]=>simp [undo,undo₁,link]
  | a::b::t=>
    by_cases be:penPivots.betterExtreme x a.first.1=true
    · obtain ⟨⟨w,le⟩,_⟩:=immediate pol h x a b t mx seen g snd be
      simp only [undo,undo₁,be,ite_true,List.head?_cons,le,Option.map_some]
    · simp [undo,undo₁,be]

def localPlan (e:Edge) (x:Fr F) (s:st F) : Edit F :=
  match s with
  | [] => .attach [] []
  | a::t =>
    if penPivots.equalExtreme x a.first.1 then (link (e · x) t.head?).elim .keep .augment
    else if x.kind=a.first.1.kind then onUndo (undo₁ (e · x) (penPivots.betterExtreme x) s)
    else match link (e · x) (some a) with
    | some p => .attach p s
    | none => onUndo (undo₁ (e · x) (penPivots.betterExtreme x) t)

theorem localExact (pol:InitIncludePolicy) (h:List (Bar F)) (x:Fr F) (s:st F)
    (mx:x∈scanLocalFractals (norm pol h)) (seen:Earlier pol h x s)
    (g:Tied (E pol h) s) (snd:Sound s) :
    applied (localPlan (E pol h) x s) x s = penPivots.stepPivots (E pol h) s x := by
  rw [←trueStep]
  cases s with
  | nil=>rfl
  | cons a t=>
    simp only [localPlan,plan,boundedUndo pol h x _ mx seen g snd,
      boundedUndo pol h x _ mx (earlyTail seen) g.tail snd.2]
    cases h₁:penPivots.equalExtreme x a.first.1 <;>
      by_cases h₂:x.kind=a.first.1.kind <;>
      cases h₃:link (E pol h · x) (some a) <;> simp only [h₂,ite_false,ite_true,Bool.false_eq_true]

def walkPre (pol:InitIncludePolicy) (h:List (Bar F)) (pre:List (Fr F)):st F :=
    pre.foldl (penPivots.stepPivots (E pol h)) []

theorem reach (pol:InitIncludePolicy) (h:List (Bar F)) (pre tail:List (Fr F)) (x:Fr F)
    (split:scanLocalFractals (norm pol h)=pre++x::tail) :
    let s:=walkPre pol h pre
    x∈scanLocalFractals (norm pol h) ∧ Earlier pol h x s ∧ Tied (E pol h) s ∧ Sound s := by
  have po:=scanLocalFractals_pairwise_first (norm pol h)
  rw [split] at po
  have old:=goodFold (fun a=>a∈pre) (E pol h) [] pre
    (fun _ z=>False.elim (List.not_mem_nil z)) (fun _ z=>z)
  refine ⟨by simp [split],?_,tiedFold _ _ _ .nil,soundFold (E pol h) [] trivial pre⟩
  intro c hc m hm
  have z: m.1∈pre:=(old c hc m hm).1
  exact ⟨by simp [split,z],(List.pairwise_append.mp po).2.2 _ z _ (by simp)⟩

theorem scanExact (pol:InitIncludePolicy) (h:List (Bar F)) (pre tail:List (Fr F)) (x:Fr F)
    (split:scanLocalFractals (norm pol h)=pre++x::tail) :
    let s:=walkPre pol h pre
    applied (localPlan (E pol h) x s) x s = penPivots.stepPivots (E pol h) s x := by
  obtain ⟨m,p,g,s⟩:=reach pol h pre tail x split
  exact localExact pol h x _ m p g s

#print axioms scanExact
end T3Local
