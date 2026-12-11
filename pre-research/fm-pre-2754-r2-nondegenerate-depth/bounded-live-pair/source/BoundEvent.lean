import BoundOffer
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Order Chan.Defs.Path Chan.Defs.Limits
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws ChanLab.Tower
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND R2.Delayed R2.Whole R2.WholeDeep R2.LivePair
open R2.Directional R2.Interval R2.AllDepth
namespace R2.Bounded
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
def events (w : Edges) (m h:Nat) : List Frame := vlist m (fun j=>some (st w (j+1) h))
def lineState (t : Lane) (m h:Nat) : R2.AllDepth.State := ⟨ids (quota m),events t.u (quota m) (21*h)⟩
theorem eventsSnoc (w : Edges) (m h : Nat) : events w (m+1) h=events w m h++[some (st w (m+1) h)] := vl_end _ _
theorem linePush (k : Nat) (t : Lane) (m h : Nat) (hh : 0<h) :
    push k (lineState t m h) (some (line t (m+1) h))=lineState t (m+1) h := by
  by_cases e : quota (m+1)=quota m
  · have sub := lineCap t h k (m+1) hh
    rw [e] at sub
    rw [idle _ _ _ sub]
    simp only [lineState,e]
  · let n:=quota m
    have jump : quota (m+1)=n+1 := by dsimp [n,quota] at *;omega
    have wall : m+1=21*(n+1)+10 := by dsimp [n,quota] at *;omega
    have off : offer k (line t (m+1) h)=R2.LivePair.ids (n+1) := wall ▸ lineOffer t h k n hh
    have adv : advanceTable (R2.LivePair.ids n) (offer k (line t (m+1) h))=R2.LivePair.ids (n+1) := by
      rw [off]; simp [advanceTable,idsPrefix (Nat.le_succ n)]
    have len (a : Nat) : (R2.LivePair.ids a).length=a := vl_len _ _
    unfold push
    change R2.AllDepth.State.mk (advanceTable (R2.LivePair.ids n) _) _ = _
    simp only [lineState,show quota m=n from rfl,adv,jump,len,Nat.add_sub_cancel_left,List.range_one,List.map_cons,List.map_nil,
      Nat.add_zero]
    rw [List.take_of_length_le (by rw [len]),lineLift t (m+1) (n+1) h (by omega) (by omega) hh,
      eventsSnoc]

theorem lineRun (k : Nat) (t : Lane) (m h : Nat) (hh : 0<h) :
    run k (events t.w m h)=lineState t m h := by
  induction m with
  | zero => rfl
  | succ m ih => rw [eventsSnoc,runSnoc,ih,linePush k t m h hh]


end R2.Bounded
