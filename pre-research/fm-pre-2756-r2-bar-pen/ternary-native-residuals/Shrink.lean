import Stack
import RightLanguage
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs
namespace T3Local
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
    (lock:Locked (stack oldPenRule (norm pol h))) : bit pol tie h=false := by
  obtain ⟨a,b,old,prot,pair,sz⟩:=lock
  have keep:=shieldBoth prot pair sz
  rw [←anchorSpine _ (actual oldPenRule (norm pol h))] at keep
  have emb:Emb (R2.Wipe.anchor (stack oldPenRule (norm pol h))) (penPivots oldPenRule (norm pol h) tie):=satEmbed _ _ _ _ _
  have ch:=Chan.Proofs.PenBridge.penPivots_isChain_validPenPair oldPenRule (norm pol h) tie
  have g:= (List.isChain_map mark).mpr (ch.imp (fun {_ _} ed=>geo ed))
  simpa only [bit,segView,List.isEmpty_map] using
    (trueGate oldPenRule (norm pol h) tie).mpr (liveOfBoth _ g (embBoth emb keep))

theorem dropRead (pol:InitIncludePolicy) (tie:PenTiePolicy) (h:List (Bar F)) (pre tail:List (Fr F)) (x:Fr F)
    (sc:scanLocalFractals (norm pol h)=pre++x::tail) :
    let s:=walkPre pol h pre
    5≤s.length → (penPivots.stepPivots (E pol h) s x).length<s.length → bit pol tie h=false := by
  dsimp only;intro hi down
  have lock:=(lossLock pol h pre tail x sc down).2 hi
  apply lockedRead
  unfold stack
  rw [sc,List.foldl_append,List.foldl_cons]
  exact lockPersists _ _ _ lock
#print axioms lossLock
#print axioms dropRead
end T3Local
