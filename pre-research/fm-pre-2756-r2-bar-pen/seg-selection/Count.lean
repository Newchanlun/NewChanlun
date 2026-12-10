import Sixteen
import Shape
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec Chan.Proofs.KlineBasics Chan.Proofs.PenInvariantsBase Chan.Proofs.PenBridge Chan.Proofs.PenSublist
namespace R2.Binary
theorem gap5 (pol:InitIncludePolicy) (h:List B) (a b:Fr) (ma:a∈scanLocalFractals (Normal pol h)) (mb:b∈scanLocalFractals (Normal pol h)) (e:ValidPenPair oldPenRule (Normal pol h) a b):
 a.first+5≤b.first:=by
 have ⟨ne,ge⟩:=(binaryEdge pol h a b ma mb).mp e
 have np:=mt (parity _ (klineNormalize_adjacent_strict pol h) a b ma mb).2 ne
 omega
theorem firstIndex (pol:InitIncludePolicy) (h:List B) (i:Nat) (hi:i<(scanLocalFractals (Normal pol h)).length):
 ((scanLocalFractals (Normal pol h))[i]).first=i:=by
 have e:=indices 0 _ (klineNormalize_adjacent_strict pol h)
 change (scanLocalFractals (Normal pol h)).map LocalFractal.first=_ at e
 have len:=congrArg List.length e;simp only [List.length_map,List.length_range'] at len
 have atI:=congrArg (fun (l:List Nat)=>l[i]?) e
 simp only [List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some] at atI
 simpa [←len,hi] using atI
theorem suff (pol:InitIncludePolicy) (h:List B) (tie:PenTiePolicy) (bound:18≤(Normal pol h).length):
 4≤(penPivots oldPenRule (Normal pol h) tie).length:=by
 let bs:=Normal pol h
 let data:=scanLocalFractals bs
 let ed:=fun (a b:Fr)=>decide (ValidPenPair oldPenRule bs a b)
 have idx:=indices 0 bs (klineNormalize_adjacent_strict pol h)
 have len:=congrArg List.length idx
 change (data.map LocalFractal.first).length= _ at len
 simp only [List.length_map,List.length_range'] at len
 have long:16≤data.length:=by change 18≤bs.length at bound;omega
 let f:=fun q:Fin 16=>data[q.val]'(by have:=q.isLt;omega)
 have mf (q:Fin 16):f q∈data:=List.getElem_mem _
 have ix (q:Fin 16):(f q).first=q.val:=firstIndex pol h _ _
 have kEq (i j:Fin 16):(f i).kind=(f j).kind ↔ i.val%2=j.val%2:=by
   rw [←ix i,←ix j];exact parity bs (klineNormalize_adjacent_strict pol h) _ _ (mf _) (mf _)
 have edEq (i j:Fin 16):ed (f i) (f j)=decide (i.val%2≠j.val%2 ∧ i.val+4≤j.val):=by
   dsimp only [ed,bs]
   simp only [binaryEdge pol h _ _ (mf i) (mf j),ne_eq,kEq,ix]
 have ini:=first16 f ed kEq edEq
 change ((List.ofFn f).foldl (penPivots.stepPivots ed) []).length=4 at ini
 have ep:data.take 16=List.ofFn f:=by
   apply List.ext_get
   · simp [Nat.min_eq_left long]
   · intro i ha hb;change (data.take 16)[i]'ha=(List.ofFn f)[i]'hb;rw [List.getElem_take,List.getElem_ofFn]
 let cut:=(data.take 16).foldl (penPivots.stepPivots ed) []
 have lenCut:cut.length=4:=by dsimp only [cut];rw [ep];exact ini
 have fromStart:=reach ed [] (data.take 16) (by trivial)
 have res:=reach ed cut (data.drop 16) fromStart.1
 have full:data.foldl (penPivots.stepPivots ed) []=(data.drop 16).foldl (penPivots.stepPivots ed) cut:=by
   dsimp [cut];rw [←List.foldl_append,List.take_append_drop]
 let st:=data.foldl (penPivots.stepPivots ed) []
 have large:4≤st.length:=by change 4≤(data.foldl _ []).length;rw [full,←lenCut];exact res.2
 have w:Well st:=by dsimp [st];rw [full];exact res.1
 have ss:=R2.Wipe.satLen tie ed data (2*data.length^2+1) (R2.Wipe.anchor st)
 exact (large.trans_eq (anchorLen st w).symm).trans ss
theorem necess (pol:InitIncludePolicy) (h:List B) (tie:PenTiePolicy) (size:4≤(penPivots oldPenRule (Normal pol h) tie).length):
 18≤(Normal pol h).length:=by
 let bs:=Normal pol h
 let ps:=penPivots oldPenRule bs tie
 have m:=penPivots_subset_scanLocalFractals oldPenRule bs tie
 have c:=penPivots_isChain_validPenPair oldPenRule bs tie
 change 4≤ps.length at size
 have b4:(3:Nat)<ps.length:=by omega
 let atP (i:Fin 4):Fr:=ps[i.val]'(by have:=i.isLt;omega)
 have hit (i:Fin 4):atP i∈scanLocalFractals bs:=m (List.getElem_mem _)
 have ed (i j:Fin 4) (eq:j.val=i.val+1):ValidPenPair oldPenRule bs (atP i) (atP j):=by
   have step:=List.isChain_iff_getElem.mp c i.val (by change i.val+1<ps.length;have:=j.isLt;omega)
   simpa [atP,eq] using step
 have g0:=gap5 pol h _ _ (hit 0) (hit 1) (ed 0 1 rfl)
 have g1:=gap5 pol h _ _ (hit 1) (hit 2) (ed 1 2 rfl)
 have g2:=gap5 pol h _ _ (hit 2) (hit 3) (ed 2 3 rfl)
 have last:= (List.getElem?_eq_some_iff.mp (scanLocalFractals_bars_getElem? bs (hit 3)).2.2).1
 change 18≤bs.length;omega
theorem exact18 (pol:InitIncludePolicy) (h:List B) (tie:PenTiePolicy):
 ¬ (segmentTrace .main (parsePens oldPenRule (Normal pol h) tie) 0=[] ) ↔ 18≤(Normal pol h).length:=by
 have eq:=R2.SegEmpty.finTwoBatch oldPenRule (Normal pol h) tie
 dsimp only at eq
 refine eq.trans ?_
 rw [parsePens_length_eq _ _ tie]
 constructor
 · intro len;apply necess pol h tie;omega
 · intro len;have:=suff pol h tie len;omega
#print axioms exact18
end R2.Binary
