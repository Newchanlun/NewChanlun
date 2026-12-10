import Core
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level Chan.Defs.Order Chan.Defs.Limits
open R2.StreamDepth R2.CanonDeep Scratch.WF1M9RevLive ChanLab.Tower
namespace R2.IncrementalTicks
def observation (t:Tick ℚ):Obs:=point t.price t.time
theorem realTicks (ts:(tickBase (P:=ℚ)).Input) :
 allList (run (ts.val.map observation))=(tickBase.build ts).seq.items ∧
 closedList (run (ts.val.map observation))=(tickBase.build ts).seq.items.dropLast := by
 exact ⟨fullCorrect _,(closedCorrect _).trans (closed_actual _)⟩

theorem seal_old {m:Machine} {a:Obs} {s:Seg ℚ} (he:(emit m.tail a).2=some s):
 live m=some s := by
 cases ht:m.tail with
 | none=>simp [emit,ht] at he
 | some t=>
   cases hd:rangeStep t.prev.1 a.1 with
   | none=>simp [emit,ht,hd] at he
   | some d=>
     cases hh:t.dir with
     | none=>simp [emit,ht,hd,hh] at he
     | some old=>
       by_cases eq:old=d
       · simp [emit,ht,hd,hh,eq] at he
       · simpa [live,emit,ht,hd,hh,eq] using he

/-- 可达性只用于证明段列交替，Prop 擦除；执行态不保存见证该性质的逐笔列表。 -/
def Checked := {m:Machine // ∃ xs:List Obs, run xs=m}
def beginC : Checked:=⟨empty,[],rfl⟩
def install (m:Machine) (tr:Tail×Option (Seg ℚ)):Machine :=
 ⟨some tr.1, match tr.2 with | none=>m.sealedRev | some b=>b::m.sealedRev⟩
theorem put_install (m:Machine) (a:Obs):put m a=install m (emit m.tail a):=rfl
theorem eligible (m:Checked) (a:Obs): ∃xs:List Obs, run xs=install m.val (emit m.val.tail a) := by
 obtain ⟨xs,h⟩:=m.property
 exact ⟨xs++[a],by simp [run,List.foldl_append];change put (run xs) a=_;rw [h,put_install]⟩
/-- emit 只求值一次；此处把事件交给缓存，状态更新和下游共用同一枚事件。 -/
def next (m:Checked) (a:Obs):Checked × Option (Seg ℚ) :=
 let tr:=emit m.val.tail a
 (⟨install m.val tr,eligible m a⟩,tr.2)
theorem next_value (m:Checked) (a:Obs):(next m a).1.val=put m.val a:=rfl
theorem next_delta (m:Checked) (a:Obs) :
 closedList (next m a).1.val=closedList m.val++(next m a).2.toList:=eventLaw _ _
def snapshot (m:Checked):AltSeq ℚ :=
 ⟨closedList m.val,by
   obtain ⟨xs,h⟩:=m.property
   rw [←h,closedCorrect];exact (closedObs xs).alternating⟩
theorem snapshotEq {m m':Checked} (he:closedList m.val=closedList m'.val): snapshot m=snapshot m' := by
 unfold snapshot;congr 1

def observed (k:Nat) (m:Checked):List (Nat×Nat) :=
 pairs (((confirmedCuts rule .firstSegment (snapshot m))[k]?).getD [])
structure Watch (k:Nat) where
 seen : Nat
 core : Checked
 row : List (Nat×Nat)
def start {k:Nat} : Watch k:=⟨0,beginC,[]⟩
/-- 历史没有新封口则不读段表、不执行任何塔算法。有新段才用新的已封段列刷新所观察的 k 行。 -/
def ingest (k:Nat) (w:Watch k) (a:Obs):Watch k :=
 let z:=next w.core a
 ⟨w.seen+1,z.1,match z.2 with | none=>w.row | some _=>observed k z.1⟩
def inputPrice (k:Nat) (w:Watch k) (p:ℚ):Watch k := ingest k w (point p w.seen)
def sample (k:Nat) (h:List ℚ) := h.foldl (inputPrice k) start
theorem unchanged {k:Nat} {w:Watch k} {a:Obs} (hn:(next w.core a).2=none) :
 (ingest k w a).row=w.row := by simp [ingest,hn]
theorem onSeal {k:Nat} {w:Watch k} {a:Obs} {s:Seg ℚ} (he:(next w.core a).2=some s) :
 (ingest k w a).row=observed k (next w.core a).1 := by simp [ingest,he]
theorem refresh (k:Nat) (w:Watch k) (a:Obs) (hr:w.row=observed k w.core) :
 (ingest k w a).row=observed k (ingest k w a).core := by
 cases ev:(next w.core a).2 with
 | none=>
   have delta:=next_delta w.core a
   rw [ev] at delta
   have same:=snapshotEq (by simpa using delta)
   simp only [ingest,ev,hr,observed,same]
 | some s=>simp [ingest,ev]
theorem watchFold (k:Nat) (w:Watch k) (xs:List Obs) (hr:w.row=observed k w.core) :
 let final:=xs.foldl (ingest k) w
 final.seen=w.seen+xs.length ∧ final.core.val=xs.foldl put w.core.val ∧ final.row=observed k final.core := by
 induction xs generalizing w with
 | nil=>exact ⟨rfl,rfl,hr⟩
 | cons a xs ih=>
   obtain ⟨ha,hb,hc⟩:=ih (ingest k w a) (refresh k w a hr)
   exact ⟨by simpa [ingest,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ha,hb,hc⟩
theorem priceClock (k:Nat) (w:Watch k) (h:List ℚ):
 h.foldl (inputPrice k) w=(obsFrom w.seen h).foldl (ingest k) w := by
 induction h generalizing w with
 | nil=>rfl
 | cons p h ih=>exact ih (ingest k w (point p w.seen))
theorem clockReport (k:Nat) (h:List ℚ) :
 (sample k h).seen=h.length ∧ snapshot (sample k h).core=closedTicks h ∧
 (sample k h).row=reader.val.confirmedOn k h := by
 have f:=watchFold k start (obsFrom 0 h) (by rfl)
 have len (i:Nat) (hs:List ℚ) : (obsFrom i hs).length=hs.length:=by
   induction hs generalizing i with | nil=>rfl | cons p hs ih=>simp [obsFrom,ih]
 have fc:sample k h=(obsFrom 0 h).foldl (ingest k) (start (k:=k)):=priceClock _ _ _
 rw [←fc] at f
 have cm:(sample k h).core.val=run (obsFrom 0 h):=f.2.1
 have he: snapshot (sample k h).core=closedTicks h := by
   have eq: (snapshot (sample k h).core).items=(closedTicks h).items :=
     (congrArg closedList cm).trans (closedCorrect _)
   cases ea:snapshot (sample k h).core with
   | mk aa ac=>cases eb:closedTicks h with
               | mk bb bc=>rw [ea,eb] at eq;congr
 refine ⟨by simpa [start,len] using f.1,he,?_⟩
 rw [f.2.2,observed,he];rfl
theorem everyPrefix (k:Nat) (h:List ℚ) (n:Nat):
 (sample k (h.take n)).row=reader.val.confirmedOn k (h.take n) := (clockReport _ _).2.2
theorem resumePrice (k:Nat) (h:List ℚ) (p:ℚ):
 sample k (h++[p])=inputPrice k (sample k h) p := by simp [sample,List.foldl_append]
#print axioms realTicks
#print axioms next_delta
#print axioms clockReport
#print axioms everyPrefix
end R2.IncrementalTicks
