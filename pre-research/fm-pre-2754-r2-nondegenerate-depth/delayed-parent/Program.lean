import Consume
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws Chan.Defs.Limits
open R2.Whole R2.WholeDeep R2.CanonDeep R2.StreamDepth R2.UniversalStream
namespace R2.Delayed
abbrev Table := List (Nat×Nat)
def offered (h:List ℚ):Table:=
 ((rawAt h ((observed h).length-3)).map (fun r=>Scratch.WF1M9RevLive.pairs (0::r))).getD []
def advanceTable (old cand:Table):Table:=if old<+:cand then cand else old
def archive (h:List ℚ):Table:=
 ((List.range (h.length+1)).map (fun n=>offered (h.take n))).foldl advanceTable []
theorem atGood (h ext:List ℚ) {ws:Table} (ok:snap (h++ext)=some ws):offered h<+:ws:=by
 unfold offered
 cases eq:(rawAt h ((observed h).length-3)).map (fun r=>Scratch.WF1M9RevLive.pairs (0::r)) with
 | none=>exact List.nil_prefix
 | some row=>exact rawGood eq ok
theorem offeredGood {h g:List ℚ} (pre:h<+:g) {ws:Table} (ok:snap g=some ws):offered h<+:ws:=by
 obtain ⟨t,rfl⟩:=pre;exact atGood _ _ ok
theorem advanceMono (a b:Table):a<+:advanceTable a b:=by unfold advanceTable;split <;> simp_all
theorem archiveSnoc (h:List ℚ) (v:ℚ):archive (h++[v])=advanceTable (archive h) (offered (h++[v])) :=by
 unfold archive;rw [show (h++[v]).length=h.length+1 by simp,List.range_succ,List.map_append,List.foldl_append]
 have es:((List.range (h.length+1)).map fun n=>offered ((h++[v]).take n))=
     ((List.range (h.length+1)).map fun n=>offered (h.take n)):=by
   apply List.map_congr_left;intro n hn;rw [List.take_append_of_le_length (by have:=List.mem_range.mp hn;omega)]
 rw [es];simp [List.take_of_length_le (by simp : (h++[v]).length≤h.length+1)]
theorem archiveMono (h tail:List ℚ):archive h<+:archive (h++tail):=by
 induction tail using List.reverseRecOn with
 | nil=>simp
 | append_singleton t a ih=>rw [←List.append_assoc,archiveSnoc];exact ih.trans (advanceMono _ _)
theorem archiveGood (h g:List ℚ) (pre:h<+:g) {ws:Table} (now:snap g=some ws):archive h<+:ws:=by
 induction h using List.reverseRecOn with
 | nil=>rw [show archive []=[] by decide +kernel];exact List.nil_prefix
 | append_singleton t a ih=>
   rw [archiveSnoc];unfold advanceTable;split
   · exact offeredGood pre now
   · exact ih ((List.prefix_append _ _).trans pre)
theorem latestIn {h:List ℚ} {ws:Table} (ok:snap h=some ws):offered h<+:archive h:=by
 induction h using List.reverseRecOn with
 | nil=>rw [show offered []=[] by decide +kernel];exact List.nil_prefix
 | append_singleton t a ih=>
   rw [archiveSnoc];unfold advanceTable
   have lhs:=archiveGood t (t++[a]) (List.prefix_append _ _) ok
   have rhs:=offeredGood (List.prefix_refl _) ok
   split
   · exact List.prefix_refl _
   · rename_i bad
     rcases List.prefix_or_prefix_of_prefix lhs rhs with y|y
     · contradiction
     · exact y
end R2.Delayed
namespace R2.Delayed
theorem endLength (i n:Nat):(allEnd i n).length=n:=by
 induction n generalizing i with | zero=>rfl | succ k ih=>simp [allEnd,ih]
theorem continuous (m:Nat):
 m+1≤(archive (prefixOf x (clock 0 (m+2)))).length :=by
 let t:=clock 0 (m+2)
 let h:=prefixOf x t
 let s:=Stage.bottom (base t)
 obtain ⟨fs,_,len,_,_,mks,_,_,_⟩:=stageRow 0 (m+2) 1 0 (by omega) (by decide)
 have ms:observed h= R2.CanonDeep.marks (m+2) 9:=by
   change R2.Whole.marks _ _ s.items=_
   rw [show s=st (edge 0) (9*(m+2)) 1 from bottomAt 0 (m+2)]
   exact mks
 have wall:(observed h).length-3=m:=by rw [ms];simp [R2.CanonDeep.marks]
 have p:=unboundedAt m
 change publishAt (Stage.bottom (closedTicks h)) 0 m=_ at p
 obtain ⟨⟨z,ws⟩,res⟩:=Option.isSome_iff_exists.mp (healthyEvery t)
 have snaps:snap h=some (ws.map (fun b=>(b.first,b.stop))):=by change (result 0 (Stage.bottom (base t))).map _=_;rw [res];rfl
 have inc:=(latestIn snaps).length_le
 have o:(offered h).length=m+1:=by
   unfold offered rawAt;rw [wall,p]
   simp [Scratch.WF1M9RevLive.pairs,endLength]
 exact o ▸ inc
#print axioms archiveMono
#print axioms archiveGood
#print axioms continuous
end R2.Delayed
