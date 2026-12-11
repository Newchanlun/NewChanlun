module

public import ChanLab.Proved.Base.TernaryResidual.Guard

/-! 真实旧笔折栈的局部更新与已封深栈下降。 -/

@[expose] public section

namespace ChanLab.Base.TernaryResidual

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order ScanCore Chan.Proofs.KlineBasics Chan.Proofs.PenInvariantsBase
open Fold Guard

namespace Drop
abbrev E (pol : InitIncludePolicy) (h : List (Bar F)) (a b : Fr F) :=
  decide (ValidPenPair oldPenRule (norm pol h) a b)
def room (k : FractalKind) (b : Bar F) : Prop := if k = .top then 0<b.lo else b.hi<2
theorem shapeRoom (a : Fr F) : room a.kind a.middle.range := by
  have h:=a.shape
  cases ka:a.kind <;> rw [ka] at h <;> unfold classifyTriple at h <;>
    split at h <;> (repeat' split at h) <;> try contradiction
  · have ab : a.left.range.strictUp a.middle.range := by assumption
    exact (Fin.zero_le _).trans_lt ab.1
  · have ab : a.left.range.strictDown a.middle.range := by assumption
    have max₂ : a.left.range.hi ≤ (2:F) := by have := a.left.range.hi.isLt; change a.left.range.hi.val ≤ 2; omega
    exact ab.2.trans_le max₂

/-- 在已有合法前驱的帧上严格换优，三档价格迫使新端和旧前驱取全格两极；中心区间仍可相接。 -/
theorem geometry (y a x : Fr F)
    (g : Geo (mark y) (mark a)) (better : penPivots.betterExtreme x a=true) :
    Twin (mark x) (mark y) ∧ y.kind ≠ x.kind ∧
    (if y.kind=.bottom then y.middle.range.strictUp x.middle.range else x.middle.range.strictUp y.middle.range) := by
  have r₁:=shapeRoom y
  have r₂:=shapeRoom x
  have oy:=y.middle.range.ordered
  have ox:=x.middle.range.ordered
  have oa:=a.middle.range.ordered
  cases ky:y.kind <;> cases ka:a.kind <;> cases kx:x.kind <;>
    simp only [penPivots.betterExtreme,mark,Geo,dir,room,advances,Twin,top,bottom,LocalFractal.extreme,
      Bar.strictUp,ky,ka,kx] at * <;> simp_all <;>
    simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def, Fin.isValue] at * <;>
    (have := y.middle.range.hi.isLt; have := x.middle.range.hi.isLt; have := x.middle.range.lo.isLt;
     have := y.middle.range.lo.isLt; have := a.middle.range.hi.isLt; have := a.middle.range.lo.isLt;
     grind)

theorem replaceEdge (pol : InitIncludePolicy) (h : List (Bar F)) (y a x : Fr F)
    (my : y∈scanLocalFractals (norm pol h)) (mx : x∈scanLocalFractals (norm pol h))
    (ed : E pol h y a = true) (ax : a.first < x.first)
    (be : penPivots.betterExtreme x a=true) :
    E pol h y x = true ∧ Twin (mark x) (mark y) := by
  have e:=of_decide_eq_true ed
  obtain ⟨pair,kind,geom⟩:=geometry y a x (geo e) be
  refine ⟨decide_eq_true ?_,pair⟩
  have dt:=rawTime pol h y x my mx (by have:=e.2.1;omega)
  refine ⟨kind,by have:=e.2.1;omega,by
    have z:=e.2.2.1;unfold LocalFractal.center at *;omega,by change y.extremeAt+1+0≤x.extremeAt;omega,geom,by simp [oldPenRule],?_⟩
  apply List.all_eq_true.mpr
  intro v _
  rcases pair with ⟨l,r⟩|⟨l,r⟩ <;>
    have ep:=congrArg Prod.snd l <;> have eq:=congrArg Prod.snd r <;>
    simp only [mark,top,bottom] at ep eq <;> simp [ep,eq,Fin.le_def] <;>
    have := v.range.hi.isLt <;> omega
end Drop
end

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order ScanCore Chan.Proofs.PenInvariantsBase
open Fold Guard

namespace Drop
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

end Drop
end


section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order ScanCore Fold Guard

namespace Drop
def Drops (x:Fr F) (s new:st F):Prop :=
  ∃ a b t w, s=a::b::t ∧ new=⟨(x,w),[]⟩::t ∧ penPivots.betterExtreme x b.first.1=true
/-- 这里仅展开无递归分派器，因此对任意成边过程都成立。 -/
theorem falling (e:Edge) (x:Fr F) (s:st F) :
    let new:=applied (localPlan e x s) x s
    new.length<s.length → Drops x s new := by
  cases s with
  | nil=>simp [localPlan,applied]
  | cons a t=>
    simp only [localPlan]
    split
    · cases z:link (e · x) t.head? <;> simp [applied]
    · split
      · simp only [undo₁];split
        · cases z:link (e · x) t.head? <;> simp [applied,onUndo]
        · simp [applied,onUndo]
      · cases z:link (e · x) (some a) with
        | some w=>simp [applied]
        | none=>
          cases t with
          | nil=>simp [undo₁,onUndo,applied]
          | cons b rest=>
            simp only [undo₁];split
            · rename_i better
              cases y:link (e · x) rest.head? with
              | none=>simp [onUndo,applied]
              | some w=>intro _;exact ⟨a,b,rest,w,rfl,rfl,better⟩
            · simp [onUndo,applied]

theorem lossLock (pol:InitIncludePolicy) (h:List (Bar F)) (pre tail:List (Fr F)) (x:Fr F)
    (sc:scanLocalFractals (norm pol h)=pre++x::tail) :
    let s:=walkPre pol h pre
    let n:=penPivots.stepPivots (E pol h) s x
    n.length<s.length → n.length+1=s.length ∧ (5≤s.length → Locked n) := by
  dsimp only
  rw [←scanExact pol h pre tail x sc]
  intro drop
  obtain ⟨a,b,t,w,old,new,better⟩:=falling _ _ _ drop
  rw [new,old]
  refine ⟨by simp [Nat.add_assoc],?_⟩
  intro height
  cases t with
  | nil=>simp at height
  | cons c rest=>
    have ⟨mx,seen,g,sd⟩:=reach pol h pre tail x sc
    rw [old] at seen g sd
    have pair:=(immediate pol h x b c rest mx (earlyTail seen) g.tail sd.2 better).2
    exact ⟨(x,w),c,rest,⟨[],[],rfl⟩,pair,by simp only [List.length_cons] at height;omega⟩

theorem lockPersists (e:Edge) (ds:List (Fr F)) (s:st F) (lock:Locked s):
    Locked (ds.foldl (penPivots.stepPivots e) s):=by
  obtain ⟨a,b,old,sh,pair,len⟩:=lock
  refine ⟨a,b,old,foldAnchored e ds a b old s sh ?_,pair,len⟩
  intro x _
  rcases pair with ⟨ap,bp⟩|⟨ap,bp⟩
  · exact ⟨cannotBeat _ _ (.inl ap),cannotBeat _ _ (.inr bp)⟩
  · exact ⟨cannotBeat _ _ (.inr ap),cannotBeat _ _ (.inl bp)⟩

theorem lockedRead (pol:InitIncludePolicy) (tie:PenTiePolicy) (h:List (Bar F))
    (lock:Locked (stack oldPenRule (norm pol h))) : emptyAt pol tie h=false := by
  obtain ⟨a,b,old,prot,pair,sz⟩:=lock
  have keep:=shieldBoth prot pair sz
  rw [←anchorSpine _ (actual oldPenRule (norm pol h))] at keep
  have emb:Emb (Anchor.anchor (stack oldPenRule (norm pol h))) (penPivots oldPenRule (norm pol h) tie):=satEmbed _ _ _ _ _
  have ch:=Chan.Proofs.PenBridge.penPivots_isChain_validPenPair oldPenRule (norm pol h) tie
  have g:= (List.isChain_map mark).mpr (ch.imp (fun {_ _} ed=>geo ed))
  simpa only [emptyAt,rows] using
    (trueGate oldPenRule (norm pol h) tie).mpr (liveOfBoth _ g (embBoth emb keep))

end Drop
end

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order ScanCore Chan.Proofs.KlineBasics Fold Guard

namespace Drop
def SealedDrop (pol:InitIncludePolicy) (h:List (Bar F)):Prop :=
  ∃ pre x rest, scanLocalFractals (stableBars pol h)=pre++x::rest ∧
    let s:=walkPre pol h pre
    5≤s.length ∧ (penPivots.stepPivots (E pol h) s x).length<s.length

/-- 只扫已封分型；因此证书对所有未来原始区间后缀生效，而不只是当前预览。 -/
theorem _root_.ChanLab.Base.TernaryResidual.sealed_nonempty (pol:InitIncludePolicy) (h:List (Bar F)) (event:SealedDrop pol h)
    (tie:PenTiePolicy) (u:List (Bar F)) : emptyAt pol tie (h++u)=false := by
  obtain ⟨pre,x,rest,part,hi,down⟩:=event
  obtain ⟨pending,rev⟩:=List.dropLast_prefix (norm pol h)
  have full : (norm pol h) = stableBars pol h ++ pending := rev.symm
  obtain ⟨post,sc,_⟩:=suffixScan (stableBars pol h) pending
  have total: scanLocalFractals (norm pol h)=pre++x::(rest++post):=by rw [full,sc,part,List.append_assoc];rfl
  have lk:=(lossLock pol h pre _ x total down).2 hi
  have folded:(scanLocalFractals (stableBars pol h)).foldl (penPivots.stepPivots (E pol h)) [] = base pol h := by
    unfold base;change _=stack _ (stableBars pol h)
    unfold E;rw [full];exact sameFold _ _ _
  apply allSuffixes pol tie h _ u
  rw [←folded,part,List.foldl_append,List.foldl_cons]
  exact lockPersists _ _ _ lk

end Drop
end

end ChanLab.Base.TernaryResidual
