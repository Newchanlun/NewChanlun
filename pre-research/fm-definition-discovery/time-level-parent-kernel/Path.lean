import Stair
import Tiles
namespace KernelBridge
open Cross Causal Reach Chan.Defs Chan.Defs.Alt Chan.Defs.Level ChanLab.Tower
abbrev S := Seg Q
def cd (u : Bool) : Causal.Dir := if u then .up else .down
def sd (u : Bool) : Chan.Defs.Alt.Dir := if u then .up else .down
def rising (u : Bool) (p q : Q) : Prop := if u then p<q else q<p
def seg (n : Nat) (u : Bool) (p q : Q) : S :=
  Seg.ofBounds (sd u) ⟨min p q,max p q,(min_le_left _ _).trans (le_max_left _ _)⟩
    ⟨n,n+1,by omega⟩ p q ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩
def draw (n : Nat) (u : Bool) (p : Q) : List Q → List S
 | [] => []
 | q::qs => seg n u p q :: draw (n+1) (!u) q qs

def pending (t : Tape) : Piece := ⟨t.corners.d,t.corners.c,t.corners.x⟩
/-- 未读确认下一拍时，把唯一待封片单独挂在末端，不能将其输出。 -/
structure Held (t : Tape) (xs : List S) (n : Nat) (u : Bool) (p : Q) : Prop where
  clock : t.clock = n+1
  dir : t.corners.d = cd (!u)
  last : t.corners.x = ⟨p,n⟩
  ledger : (t.closed++[pending t]).mapM toSeg? = some xs
  alt : (xs.map Seg.dir ++ [sd u]).IsChain (· ≠ ·)

theorem feed_append (t : Tape) (a b : List Q) : feed t (a++b) = feed (feed t a) b := by
  simp [feed,List.foldl_append]

theorem turned {t : Tape} {xs n u p q} (ht : Held t xs n u p) (h : rising u p q) :
    (push t q).closed = t.closed++[pending t] ∧
    (push t q).corners.d = cd u ∧ (push t q).corners.c = ⟨p,n⟩ ∧
    (push t q).corners.x = ⟨q,n+1⟩ := by
  have hh : (match t.corners.d with | .up => q < t.corners.x.price | .down => t.corners.x.price < q) := by
    rw [ht.dir,ht.last]; cases u <;> exact h
  obtain ⟨ev,c,x,d⟩ := vertex_replay t.corners (⟨q,t.clock⟩ : Mark Q) hh
  have ee : ((rawStep t.corners ⟨q,t.clock⟩).1.map piece).toList = [pending t] := by rw [ev]; rfl
  refine ⟨congrArg (t.closed++·) ee,?_,c.trans ht.last,x.trans (by rw [ht.clock])⟩
  change (rawStep _ _).2.d = _
  rw [d,ht.dir]; cases u <;> rfl

theorem held_step {t : Tape} {xs n u p q} (ht : Held t xs n u p) (h : rising u p q) :
    Held (push t q) (xs++[seg n u p q]) (n+1) (!u) q := by
  obtain ⟨ee,d,c,x⟩ := turned ht h
  refine ⟨congrArg (·+1) ht.clock,by simpa using d,x,?_,?_⟩
  · have sc : toSeg? (pending (push t q)) = some (seg n u p q) := by
      simp only [pending,d,c,x]
      cases u <;> simp_all [rising,toSeg?,cd,sd,seg]
    rw [ee,List.mapM_append,ht.ledger]
    simp [sc]
  · have diff : sd u ≠ sd (!u) := by cases u <;> decide
    have sd0 : (seg n u p q).dir = sd u := rfl
    simpa only [List.map_append,List.map_singleton,List.append_assoc, List.singleton_append,
      List.isChain_append_cons_cons,sd0] using
      (show (xs.map Seg.dir ++ [sd u]).IsChain (· ≠ ·) ∧ sd u ≠ sd (!u) ∧ [sd (!u)].IsChain (· ≠ ·)
        from ⟨ht.alt,diff,by simp⟩)

theorem unpack {t : Tape} {xs n u p q} (ht : Held t xs n u p) (h : rising u p q) :
    ∃ base, alt? (push t q) = some base ∧ base.items = xs := by
  have ch := (List.isChain_map Seg.dir).1 (List.isChain_append.mp ht.alt).1
  unfold alt?
  rw [(turned ht h).1,ht.ledger]
  exact ⟨⟨xs,ch⟩,by simp [ch],rfl⟩

def good (u : Bool) (p : Q) : List Q → Prop
  | [] => True
  | q::qs => rising u p q ∧ good (!u) q qs
def finish (u : Bool) (p : Q) : List Q → Bool × Q
  | [] => (u,p)
  | q::qs => finish (!u) q qs

theorem follow {t : Tape} {ys n u p} (ht : Held t ys n u p) {qs} (g : good u p qs) :
    Held (feed t qs) (ys++draw n u p qs) (n+qs.length) (finish u p qs).1 (finish u p qs).2 := by
  induction qs generalizing t ys n u p with
  | nil => simpa [feed,draw,finish] using ht
  | cons q qs ih =>
    have hh := ih (held_step ht g.1) g.2
    simpa [feed,draw,finish,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

end KernelBridge
