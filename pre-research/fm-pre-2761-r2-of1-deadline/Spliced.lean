import Quote

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Base Chan.Defs.Level Chan.Defs.Limits
open R2.CanonDeep R2.StreamDepth R2.UniversalStream
open FinOF1.Quote Scratch.WF1M9RevLive
namespace FinOF1.Spliced
set_option linter.unusedSimpArgs false

def warp (t H:Nat) : ℕ ↪o ℕ :=
  OrderEmbedding.ofStrictMono (fun i=>if i≤t then i else i+H) (by
    intro i j h;dsimp;split <;> split <;> omega)

def q (m H:Nat) := curve (x (m+1)) (x (m+2)) H
def lead (m:Nat) := prefixOf x (m+2)
def fill (m H n:Nat) := vlist n (fun j=>q m H (j+1))
def rest (m r:Nat) := vlist r (fun j=>x (m+3+j))
def slow (m H r:Nat) := lead m ++ fill m H (H+1) ++ rest m r

theorem vlAdd {α:Type} (n r:Nat) (g:Nat→α) :
 vlist (n+r) g=vlist n g ++ vlist r (fun j=>g (n+j)) := by
 induction r with
 | zero=>simp [vlist]
 | succ r ih=>rw [←Nat.add_assoc,vl_end,ih,vl_end r,List.append_assoc]

theorem obsFin (i n:Nat) (g:Nat→ℚ) :
 obsFrom i (vlist n g)=vlist n (fun j=>point (g j) (i+j)) := by
 induction n generalizing i g with
 | zero=>rfl
 | succ n ih=>rw [vl_succ,vl_succ n (fun j=>point (g j) (i+j))]
              simp only [obsFrom,Nat.add_zero];congr 1
              rw [ih];congr 1;funext j;congr 1; omega

theorem qStrict (m H:Nat) : StrictMono (q m H) ∨ StrictAnti (q m H) := by
 apply curveOrder
 have e := (seam 0 (m+3) (m+1) (by omega)).1
 have ne := strict 0 (m+2) (m+1) (by omega)
 change (edge 0 (m+1)).1 ≠ (edge 0 (m+2)).1
 rwa [←e]

def beginObs := point (x 0) 0
def headObs (m:Nat) := vlist (m+1) (fun j=>point (x (j+1)) (j+1))
def midObs (m H:Nat) := vlist (H+1) (fun i=>point (q m H (i+1)) (m+1+(i+1)))
def endObs (m H:Nat) := point (x (m+2)) (m+2+H)
def restObs (m H r:Nat) := vlist r (fun j=>point (x (m+3+j)) (m+3+j+H))

theorem headEq (m:Nat) : obsFrom 0 (lead m) = beginObs :: headObs m := by
 change obsFrom 0 (vlist (m+2) x) = _
 rw [obsFin,vl_succ]; simp [beginObs,headObs]
theorem slowEq (m H r:Nat) :
 obsFrom 0 (slow m H r)=beginObs :: (headObs m ++ midObs m H ++ restObs m H r) := by
 unfold slow
 rw [obs_append, obs_append, headEq]
 have lenH : (lead m).length=m+2 := by change (vlist _ _).length=_;simp
 simp only [fill, rest, lenH, List.length_append, vl_len, Nat.zero_add, obsFin,List.cons_append]
 congr 2
 · unfold midObs;congr 2;funext j;congr 1; omega
 · unfold restObs;congr 1;funext j;congr 1; omega

theorem mapped (m H r:Nat) :
   (obsFrom 0 (prefixOf x (m+3+r))).map (mo (warp (m+1) H)) =
   beginObs :: (headObs m ++ [endObs m H] ++ restObs m H r) := by
  change (obsFrom 0 (vlist (m+3+r) x)).map _=_
  rw [vlAdd (m+3) r,vl_end (m+2),obs_append,obs_append]
  change (obsFrom 0 (lead m) ++ obsFrom _ [x (m+2)] ++ obsFrom _ (rest m r)).map _=_
  rw [headEq]
  have lenH : (lead m).length=m+2 := by change (vlist _ _).length=_;simp
  simp only [List.length_append,List.length_singleton,lenH,Nat.zero_add,obsFrom,List.map_append,List.map_cons,List.map_nil,List.cons_append,rest,obsFin]
  have moPt (i:Nat) (v:ℚ) : mo (warp (m+1) H) (point v i) =
      point v (if i≤m+1 then i else i+H) := rfl
  have initialEq : mo (warp (m+1) H) beginObs = beginObs := by rw [beginObs,moPt];simp
  rw [initialEq]
  have hh : (headObs m).map (mo (warp (m+1) H))=headObs m := by
    apply List.ext_getElem (by simp)
    intro i hi _;simp only [headObs,List.getElem_map,vl_get,moPt]
    have h : i<m+1 := by simpa [headObs] using hi
    simp [show i+1≤m+1 by omega]
  rw [hh,moPt,vl_len,ite_eq_right (by omega : ¬m+2≤m+1)]
  have hr : (vlist r fun j=>point (x (m+3+j)) (m+2+1+j)).map (mo (warp (m+1) H))=restObs m H r := by
    apply List.ext_getElem (by simp [restObs]);intro i _ _
    simp [restObs,moPt,show ¬m+2+1+i≤m+1 by omega]
  rw [hr];rfl

theorem bridgeEq (m H:Nat) :
 (midObs m H).foldl advance ((headObs m).foldl advance (initial beginObs)) =
 advance ((headObs m).foldl advance (initial beginObs)) (endObs m H) := by
 let s := (headObs m).foldl advance (initial beginObs)
 have scanned := scanPath (edge 0) (strict _) (seam _) m
 change s = _ at scanned
 have prev : s.prev=point (q m H 0) (m+1) := by rw [scanned];simp [q,curve0,obsAt,x]
 have cd : s.dir=some (orient (edge 0 m)) := by rw [scanned]
 have first : s.first.isSome=true := by rw [scanned];rfl
 have differing : s.dir≠some (way (q m H)) := by
   have cmp:=dirAll (qStrict m H) 0 (H+1) (m+1) (m+2) (by omega)
   rw [show q m H 0=x (m+1) from curve0 _ _ _,show q m H (H+1)=x (m+2) from curveEnd _ _ _] at cmp
   have hh:=atCmp (edge 0) (m+1) (strict 0 (m+2) _ (by omega)) ((seam 0 (m+3) _ (by omega)).1)
   change rangeStep (point (x (m+1)) (m+1)).1 (point (x (m+2)) (m+2)).1=_ at hh
   rw [hh] at cmp;rw [cd,←Option.some.inj cmp]
   exact fun e=>(seam 0 (m+2) m (by omega)).2 (Option.some.inj e)
 have z := splitRun (q m H) (qStrict m H) (m+1) H s prev (by rw [cd];rfl) first differing
 change _ = advance s (endObs m H)
 rw [show q m H (H+1)=x (m+2) from curveEnd _ _ _,show m+1+(H+1)=m+2+H by omega] at z
 exact z

theorem actual (m H r:Nat) (k:Nat) :
 reader.val.confirmedOn k (slow m H r) = reader.val.confirmedOn k (prefixOf x (m+3+r)) := by
  let f:=warp (m+1) H
  have cc : closedObs (obsFrom 0 (slow m H r)) =
      closedObs ((obsFrom 0 (prefixOf x (m+3+r))).map (mo f)) := by
    rw [slowEq,mapped,closedObs,closedObs,List.foldl_append,List.foldl_append,
      List.foldl_append,List.foldl_append,List.foldl_cons,List.foldl_nil,bridgeEq]
  have hh : closedTicks (slow m H r)=Tower.alt f (closedTicks (prefixOf x (m+3+r))) := by
    have e : (closedTicks (slow m H r)).items=(Tower.alt f (closedTicks (prefixOf x (m+3+r)))).items :=
      (congrArg AltSeq.items cc).trans (closedMap f _)
    generalize closedTicks (slow m H r)=a at *
    generalize Tower.alt f (closedTicks (prefixOf x (m+3+r)))=b at *
    cases a;cases b;congr
  change pairs (((ChanLab.Tower.confirmedCuts rule .firstSegment (closedTicks _))[k]?).getD []) = _
  rw [hh,Tower.cuts]
  rfl
end FinOF1.Spliced
