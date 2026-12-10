import Next
open R2.RowZero R2.StreamDepth Scratch.WF1M9RevLive
namespace FinGrid
abbrev rows (h:List ℚ) := reader.val.confirmedOn 0 h
def firstWithin (h:List ℚ) (xs:List ℚ) (B:Nat) := ∃ t, 0<t ∧ t≤B ∧ t≤xs.length ∧
 (∀ u<t,rows (h++xs.take u)=rows h) ∧ ∃ id,rows (h++xs.take t)=rows h++[id]

theorem firstFromCount (h xs:List ℚ) (B:Nat)
 (later:nblocks h<nblocks (h++xs)) (bound:nblocks h<nblocks (h++xs.take B)):
 firstWithin h xs B := by
 let P:=fun n=>nblocks h<nblocks (h++xs.take n)
 have ex:∃n,P n:=⟨B,bound⟩
 let t:=Nat.find ex
 have grow:P t:=Nat.find_spec ex
 have lengthBound:t≤xs.length:=Nat.find_min' ex (show P xs.length by simpa [P] using later)
 have before:∀u<t, rows (h++xs.take u)=rows h := by
   intro u hu
   have ng:=Nat.find_min ex hu
   have pre:=pairsHistory (List.prefix_append h (xs.take u)) 0
   change rows h <+: rows (h++xs.take u) at pre
   exact (pre.eq_of_length_le (Nat.le_of_not_gt ng)).symm
 have positive:0<t:=by
   by_contra! hz
   have e:t=0:=by omega
   simp [P,e] at grow
 refine ⟨t,positive,Nat.find_min' ex bound,lengthBound,before,?_⟩
 obtain ⟨u,eu⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
 have idx:u<xs.length:=by omega
 have prev:=before u (by omega)
 have eq :h++xs.take t=(h++xs.take u)++[xs[u]]:=by
   rw [eu,List.take_add_one,List.getElem?_eq_getElem idx];simp
 have ev:=priceEvent (h++xs.take u) xs[u]
 change rows ((h++xs.take u)++[xs[u]])=rows (h++xs.take u)++_ at ev
 rw [prev] at ev
 rw [eq,ev]
 cases he:emitted (fromPrices (h++xs.take u)).row (addPrice (fromPrices (h++xs.take u)) xs[u]).row with
 | none=>
   rw [he] at ev
   have bad : rows (h++xs.take t)=rows h:=by rw [eq,ev];simp
   unfold P at grow
   change (rows h).length<(rows (h++xs.take t)).length at grow
   rw [bad] at grow;omega
 | some id=>exact ⟨id,rfl⟩

/-- 真实下一身份的首发承诺：只对后来确实长出新块的严格异价价表延拓，首次长出恰一块。 -/
theorem nextIdentityOnGrid {G:Nat} {p:Fin G→ℚ} (hp:StrictMono p) (before:List ℚ)
 (i j:Fin G) (ne:i≠j) (xs:List (Fin G)) (strict:(j::xs).IsChain (·≠·))
 (later:nblocks ((before++[p i])++[p j])<nblocks (((before++[p i])++[p j])++xs.map p)):
 firstWithin ((before++[p i])++[p j]) (xs.map p) (19*(G-1)) := by
 apply firstFromCount _ _ _ later
 simpa [List.map_take] using afterStrictMove hp before i j ne xs strict later
theorem tiny {G:Nat} (small:G≤1) (xs:List (Fin G)) (h:xs.IsChain (·≠·)) : xs.length≤1 := by
 cases xs with
 | nil=>simp
 | cons i xs=>
   cases xs with
   | nil=>simp
   | cons j rest=>exact False.elim ((List.isChain_cons_cons.mp h).1 (Fin.ext (by omega)))
#print axioms nextIdentityOnGrid
end FinGrid
