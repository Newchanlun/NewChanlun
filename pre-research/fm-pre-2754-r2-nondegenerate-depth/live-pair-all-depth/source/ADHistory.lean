import ADResult
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Limits Chan.Proofs.CanonicalTower
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND R2.Delayed R2.Whole R2.WholeDeep R2.LivePair
namespace R2.AllDepth

/-- 有限报价表入口：无无限行情参数、无补值。每一层复用 run。 -/
def finiteInputs (h : List ℚ) (k : Nat) : List Frame :=
  (List.range k).foldl (fun fs r=>(run r fs).next)
    ((List.range (h.length+1)).map fun j=>some (Stage.bottom (closedTicks (h.take j))))
def readHistory (h : List ℚ) (k : Nat) := (run k (finiteInputs h k)).saved

theorem finiteEq (x : Nat→ℚ) (q k : Nat) :
    finiteInputs (prefixOf x q) k=inputs x q k := by
  induction k with
  | zero =>
    change (List.range ((prefixOf x q).length+1)).map _=(List.range (q+1)).map _
    rw [show (prefixOf x q).length=q from vl_len q x]
    apply List.map_congr_left
    intro j hj
    have le:j≤q:=by have := List.mem_range.mp hj;omega
    have sub:=prefixMono x le
    have take : (prefixOf x q).take j=prefixOf x j := by
      obtain ⟨r,eq⟩:=sub;rw [←eq,List.take_append_of_le_length (by simp [prefixOf])]
      exact List.take_of_length_le (by simp [prefixOf])
    rw [take]
  | succ k ih =>
    change (List.range (k+1)).foldl _ _=(run k (inputs x q k)).next
    rw [List.range_succ (n:=k),List.foldl_append]
    exact congrArg (fun fs=>(run k fs).next) ih

theorem finiteBook (x : Nat→ℚ) (q k : Nat) :
    readHistory (prefixOf x q) k=book x q k := congrArg (fun fs=>(run k fs).saved) (finiteEq x q k)

theorem sameRule (s : S) (k l : Nat) : offer k s=offer l s := by
  have pub (t : Nat) : publishAt s k t=publishAt s l t := by
    unfold publishAt;rw [levelCoords k,levelCoords l]
  simp only [offer,levelCoords,pub]

theorem samePush (k l : Nat) (z : State) (f : Frame) : push k z f=push l z f := by
  cases f with
  | none => rfl
  | some s => simp only [push,sameRule s k l]

theorem rowExt (t h : Nat) {m n : Nat} (le : m≤n) : Compatible (row t m h) (row t n h) :=
  ⟨itemsPre _ _ le,subVL (fun i : Nat=>i*h) (by omega : m+1≤n+1)⟩

theorem legalCurrent (q k : Nat) {s : S} (hit : current theTick q k=some s) :
    LegalAt (inputs theTick q k) s := by
  rw [identify hit]
  cases k with
  | zero =>
    intro z mem
    obtain ⟨j,hj,eq⟩:=List.mem_map.mp mem
    have le:=List.mem_range.mp hj
    change some (tape j)=some z at eq
    have geo : tape j=row 0 (j-2) 1 := by
      match j with
      | 0 => rfl
      | 1 => rfl
      | m+2 => exact R2.LivePair.baseAt m
    rw [←Option.some.inj eq,geo]
    exact rowExt _ _ (by change j-2≤q-2;omega)
  | succ k =>
    rw [inputsExact]
    intro z mem
    obtain ⟨j,hj,eq⟩:=List.getElem_of_mem mem
    simp only [frames,vl_get,vl_len] at hj eq
    rw [←Option.some.inj eq];exact rowExt _ _ (by omega)

theorem currentArchivePrefix (q k : Nat) {s : S} (got : current theTick q k=some s) :
    ∃ path ps, result k s=some (path,ps) ∧ book theTick q k <+: ps.map fun f=>(f.first,f.stop) := by
  obtain ⟨⟨p,ps⟩,res⟩:=Option.isSome_iff_exists.mp (currentHealthy got)
  exact ⟨p,ps,res,reread _ (legalCurrent q k got) res⟩

end R2.AllDepth
