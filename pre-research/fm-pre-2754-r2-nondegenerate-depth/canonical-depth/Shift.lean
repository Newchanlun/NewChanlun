import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.InterfaceLaws
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
namespace R2.CanonDeep
set_option linter.unusedSimpArgs false
variable {P : Type} [LinearOrder P]
def move (n:Nat) (z:Center P) : Center P := {z with start:=n+z.start}
@[simp] theorem mvstop (n:Nat) (z:Center P) : (move n z).stop=n+z.stop := by simp [move,stop,cover,Nat.add_assoc]
@[simp] theorem slicePre {α:Type} (pre xs:List α) (i j:Nat) :
    (pre++xs).extract (pre.length+i) (pre.length+j) = xs.extract i j := by
  simp [List.extract,List.drop_length_add_append,Nat.add_sub_add_left]
@[simp] theorem getPre {α:Type} (pre xs:List α) (i:Nat) :
    (pre++xs)[pre.length+i]? = xs[i]? := by rw [List.getElem?_append_right (by omega)]; simp
theorem winPre (pre xs:List (Seg P)) (i j:Nat) :
    Center.window? (pre++xs) (pre.length+i) (pre.length+j) =
    (Center.window? xs i j).map (move pre.length) := by
  unfold Center.window?; simp only [List.length_append,Nat.add_lt_add_iff_left,slicePre]
  split <;> try rfl
  rcases hh:xs.extract i j with _|⟨a,_|⟨b,_|⟨c,t⟩⟩⟩ <;> try rfl
  repeat' first | split <;> try rfl
theorem coarsePre (pre xs:List (Seg P)) (i j:Nat) (d:CoarseDirPolicy) :
    BlockRule.coarsen (pre++xs) (pre.length+i) (pre.length+j) d = BlockRule.coarsen xs i j d := by
  unfold BlockRule.coarsen
  simp only [List.length_append,Nat.add_le_add_iff_left,Nat.add_lt_add_iff_left,slicePre]
theorem ninePre (pre xs:List (Seg P)) (i:Nat) :
    nineAt (pre++xs) (pre.length+i)=nineAt xs i := by simp [nineAt,Nat.add_assoc,winPre,coarsePre]
theorem expandMove (n:Nat) (a b:Center P) : expandsWith (move n a) (move n b)=expandsWith a b := rfl
theorem beqAdd (n a b:Nat) : (n+a == n+b) = (a==b) := by
  by_cases h:a=b
  · simp [h]
  · simp [bne_iff_ne.mpr h,beq_eq_false_iff_ne.mpr h,beq_eq_false_iff_ne.mpr (show n+a≠n+b by omega)]
theorem thirdShapePre (pre xs: List (Seg P)) (z:Center P) (d:Dir) (i:Nat) :
    (move pre.length z).thirdShapeAt d (pre++xs) (pre.length+i)=z.thirdShapeAt d xs i := by
  unfold thirdShapeAt; simp only [mvstop,show (move pre.length z).start=pre.length+z.start from rfl,
    show (move pre.length z).cover=z.cover from rfl,slicePre,Nat.add_assoc,getPre]
  cases xs[i]? <;> try rfl
  cases xs[i+1]? <;> try rfl
  cases d <;> simp only [Nat.add_assoc,beqAdd] <;> rfl
theorem prefStop (pre:List (Seg P)) (z:Center P) :
    (move pre.length z).stop-1=pre.length+(z.stop-1) := by
  rw [mvstop]; have h:3≤z.stop:=by simp [stop,cover]; omega
  omega
theorem shapePre (pre xs:List (Seg P)) (z:Center P) (d:Dir) :
    (move pre.length z).firstShapeIndex? d (pre++xs) =
      (z.firstShapeIndex? d xs).map (pre.length+·) := by
  unfold firstShapeIndex?
  rw [prefStop]
  simp only [mvstop,List.find?_cons,thirdShapePre,List.find?_nil]
  split <;> try rfl
  split <;> rfl
theorem thirdPre (pre xs:List (Seg P)) (z:Center P) (d:Dir) (i:Nat) :
    (move pre.length z).thirdAt d (pre++xs) (pre.length+i)=z.thirdAt d xs i := by
  unfold thirdAt
  rw [shapePre]; change (decide ((pre.length+z.start)+3≤pre.length+i) && _) = _
  cases z.firstShapeIndex? d xs <;> simp [Nat.add_assoc,beqAdd]
theorem departPre (pre xs:List (Seg P)) (z:Center P) (d:Dir) :
    (move pre.length z).departureIndex? d (pre++xs) = (z.departureIndex? d xs).map (pre.length+·) := by
  unfold departureIndex?
  rw [prefStop]
  simp only [mvstop,List.find?_cons,thirdPre,List.find?_nil]
  split <;> try rfl
  split <;> rfl
theorem seedPre (pre xs:List (Seg P)) (i:Nat) :
    firstSeedFrom (pre++xs) (pre.length+i) = (firstSeedFrom xs i).map (pre.length+·) := by
  unfold firstSeedFrom; simp only [List.length_append,Nat.add_sub_add_left,List.find?_map,Function.comp_def,
    Nat.add_assoc,winPre,Option.isSome_map,Option.map_map]
theorem earlyPre (pre xs:List (Seg P)) (seed j:Nat) :
    earlyTimingPullback (pre++xs) (pre.length+seed) (pre.length+j) = earlyTimingPullback xs seed j := by
  unfold earlyTimingPullback
  simp only [List.take_length_add_append,Nat.add_assoc,winPre]
  congr 1; funext off
  cases hw : Center.window? (xs.take j) seed (seed+(3+off)) with
  | none=>rfl
  | some z=>
    simp only [Option.map_some,departPre]
    cases hu:z.departureIndex? .up (xs.take j) <;> cases hd:z.departureIndex? .down (xs.take j) <;>
      simp [Nat.add_assoc,seedPre,winPre,expandMove,Option.bind_map,Function.comp_def]
    all_goals
      generalize firstSeedFrom (xs.take j) _ = hh
      cases hh with
      | none=>rfl
      | some n=>
        simp only [Option.map_some,Option.any_some,winPre]
        cases Center.window? (xs.take j) n j <;> rfl
end R2.CanonDeep
