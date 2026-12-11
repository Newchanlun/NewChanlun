import ADLocal
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND R2.Delayed R2.Whole R2.WholeDeep R2.LivePair
namespace R2.AllDepth

/-- 证明用的完整事件清单，不参与运行。第 j 项是处理第 j+1 个下层发布块后实返的 stage。 -/
def frames (t m h : Nat) : List Frame := vlist m (fun j=>some (row t (j+1) h))
def signature (t m h : Nat) : State := ⟨R2.LivePair.ids (quota m),frames (t+1) (quota m) (21*h)⟩

theorem framesSnoc (t m h : Nat) :
    frames t (m+1) h=frames t m h++[some (row t (m+1) h)] := vl_end _ _

theorem pushRow (k t m h : Nat) (hh : 0<h) :
    push k (signature t m h) (some (row t (m+1) h))=signature t (m+1) h := by
  by_cases e : quota (m+1)=quota m
  · have sub := offerCap t h k (m+1) hh
    rw [e] at sub
    rw [idle _ _ _ sub]
    simp only [signature,e]
  · let n:=quota m
    have jump : quota (m+1)=n+1 := by dsimp [n,quota] at *;omega
    have wall : m+1=21*(n+1)+10 := by dsimp [n,quota] at *;omega
    have off : offer k (row t (m+1) h)=R2.LivePair.ids (n+1) := wall ▸ offerWall t h k n hh
    have adv : advanceTable (R2.LivePair.ids n) (offer k (row t (m+1) h))=R2.LivePair.ids (n+1) := by
      rw [off]; simp [advanceTable,idsPrefix (Nat.le_succ n)]
    have len (a : Nat) : (R2.LivePair.ids a).length=a := vl_len _ _
    unfold push
    change State.mk (advanceTable (R2.LivePair.ids n) _) _ = _
    simp only [signature,show quota m=n from rfl,adv,jump,len,Nat.add_sub_cancel_left,List.range_one,List.map_cons,List.map_nil,
      Nat.add_zero]
    rw [List.take_of_length_le (by rw [len]),liftIds t (m+1) (n+1) h (by omega) (by omega) hh,
      framesSnoc]

theorem runFrames (k t m h : Nat) (hh : 0<h) :
    run k (frames t m h)=signature t m h := by
  induction m with
  | zero => rfl
  | succ m ih => rw [framesSnoc,runSnoc,ih,pushRow k t m h hh]

theorem bottomRun (q : Nat) :
    run 0 (quoted theTick q)=signature 0 (q-2) 1 := by
  have sn (q : Nat) : quoted theTick (q+1)=quoted theTick q++[some (tape (q+1))] := by
    simp [quoted,List.range_succ,tape]
  have balanced (z : State) (eq : z.next.length=z.saved.length) (f : Frame) :
      (push 0 z f).next.length=(push 0 z f).saved.length := by
    cases f with
    | none => exact eq
    | some s =>
      have le:=(advanceMono z.saved (offer 0 s)).length_le
      simp only [push,List.length_append,List.length_map,List.length_range,eq];omega
  have bal (xs : List Frame) : (run 0 xs).next.length=(run 0 xs).saved.length := by
    induction xs using List.reverseRecOn with
    | nil => rfl
    | append_singleton xs a ih => rw [runSnoc];exact balanced _ ih _
  have small (r : Nat) (le:r≤2) : run 0 (quoted theTick r)=signature 0 0 1 := by
    have e : (run 0 (quoted theTick r)).saved=[] := by
      change book theTick r 0=[]
      rw [baseAgrees];change archive (hist r)=[]
      rw [everyClock,show (r-12)/21=0 by omega];rfl
    have b:=bal (quoted theTick r)
    rw [e] at b
    have v:=List.length_eq_zero_iff.mp b
    cases state : run 0 (quoted theTick r) with
    | mk a l => rw [state] at e v;cases e;cases v;rfl
  match q with
  | 0 => exact small 0 (by decide)
  | 1 => exact small 1 (by decide)
  | m+2 =>
    simp only [Nat.add_sub_cancel]
    induction m with
    | zero => exact small 2 (by decide)
    | succ m ih =>
      rw [sn,runSnoc,ih,R2.LivePair.baseAt,pushRow];decide

/-- C₀ 是闭合原段数；Cₖ (k>0) 是第 k 层已发布数，亦即上一层发往该 stage 的条数。 -/
def count (q : Nat) : Nat → Nat
  | 0 => q-2
  | k+1 => quota (count q k)

theorem flow (q k : Nat) :
    run k (inputs theTick q k)=signature k (count q k) (21^k) := by
  induction k with
  | zero => exact bottomRun _
  | succ k ih =>
    change run (k+1) (run k (inputs theTick q k)).next=_
    rw [ih]
    change run (k+1) (frames (k+1) (count q (k+1)) (21*21^k))=_
    rw [runFrames _ _ _ _ (by positivity),pow_succ,Nat.mul_comm (21^k) 21]

theorem inputsExact (q k : Nat) :
    inputs theTick q (k+1)=frames (k+1) (count q (k+1)) (21^(k+1)) := by
  rw [inputs,flow]
  simp only [signature,count,pow_succ,Nat.mul_comm (21^k) 21]

theorem bookExact (q k : Nat) :
    book theTick q k = R2.LivePair.ids (count q (k+1)) := congrArg State.saved (flow q k)

end R2.AllDepth
