import Fm21Witnesses
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower
open ChanTest.LevelTowerWitnesses Chan.Proofs.InterfaceLaws
namespace FM21Review.TwoTimes
def delayed : BlockRule.{0} where
 rank := exactTriples.rank
 confirmed k xs p i j := (k != 0 || 10 ≤ xs.length) && exactTriples.confirmed k xs p i j

theorem lawful : InterfaceLaws delayed := by
 apply interfaceLaws_of_clauses
 · exact sameLevel_contracts 1 _ (sameLevel_contracts 0 _ nocap_contracts)
 · exact sameLevel_seeded 1 _ (sameLevel_seeded 0 _ nocap_seeded)
 · intro A B _ _ k xs f p i j
   obtain ⟨hr,hc⟩ := sameLevel_orderInvariant 1 _ (sameLevel_orderInvariant 0 _ nocap_orderInvariant) k xs f p i j
   exact ⟨hr,by simp [delayed,hc]⟩
 · intro A _ k xs p i j
   obtain ⟨hr,hc⟩ := sameLevel_mirrorInvariant 1 _ (sameLevel_mirrorInvariant 0 _ nocap_mirrorInvariant) k xs p i j
   exact ⟨hr,by simp [delayed,hc]⟩
 · intro A _ k xs ys p i j h pre
   obtain ⟨hg,hc⟩ := Bool.and_eq_true_iff.mp h
   obtain ⟨ha,hb,hr,hb',hc'⟩ := sameLevel_stable 1 _ (sameLevel_stable 0 _ nocap_stable) k xs ys p i j hc pre
   refine ⟨ha,hb,hr,hb',?_⟩
   have len := pre.length_le
   have gate : (k != 0 || 10 ≤ ys.length) = true := by
     rcases Bool.or_eq_true_iff.mp hg with hk|hn
     · simp [hk]
     · have : 10 ≤ ys.length := Nat.le_trans (of_decide_eq_true hn) len
       simp [this]
   exact Bool.and_eq_true_iff.mpr ⟨gate,hc'⟩

def reads (n : Nat) : Bool × Bool × Bool := Id.run do
 let xs := prices ((List.range (n+1)).map (·%2))
 let st : Stage Nat := ⟨xs,List.range (n+1)⟩
 let lo := (List.range (n/3+1)).map (3*·)
 let rows := if n < 3 then [] else if n < 9 then [lo] else [lo,[0,9]]
 let some (lv,top) := realize policy st rows | return (false,false,false)
 let canonical := (lv.zipIdx.all fun ((s,c),k) => DeterministicBlocks delayed k s.items c) &&
     (delayed.ends lv.length top.items [] 0).isEmpty
 let low := lo.contains 9 && delayed.confirmed 0 xs [3,0] 6 9
 let high := (rows[1]?).any (fun row => row.contains 9) &&
    (lv[1]?).any (fun (s,_) => delayed.confirmed 1 s.items [] 0 3)
 return (canonical,low,high)
theorem both_finite :
 (List.range 11).map reads = List.replicate 9 (true,false,false) ++ [(true,false,true),(true,true,true)] := by decide +kernel
#print axioms lawful
#print axioms both_finite
end FM21Review.TwoTimes
