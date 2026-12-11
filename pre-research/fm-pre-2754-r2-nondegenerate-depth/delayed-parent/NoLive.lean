import UniversalFork
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws
open R2.Whole R2.WholeDeep R2.CanonDeep R2.StreamDepth R2.IncrementalTicks R2.RowZero
namespace R2.Delayed
set_option linter.unusedSimpArgs false
-- 有新确认时，真的多了一条已封段，且本次是当前段列末端，不是事后回填旧切点。
theorem lastAtChange (h:List ℚ) (v:ℚ) (changed:observed h≠observed (h++[v])):
 (closedTicks (h++[v])).items≠(closedTicks h).items ∧
 (closedTicks (h++[v])).items.length∈observed (h++[v]) :=by
 let xs:=(closedTicks h).items
 let ys:=(closedTicks (h++[v])).items
 let m:=machine h
 let o:=point v h.length
 have ey:ys=xs++(emit m.tail o).2.toList:=by
   rw [show ys=closedList (machine (h++[v])) from (machineEq _).symm,runMore]
   change closedList (put m o)=_
   rw [eventLaw,machineEq]
 have diff:ys≠xs:=by
   intro e;apply changed;change marks rule 0 xs=marks rule 0 ys;rw [e]
 refine ⟨diff,?_⟩
 cases ev:(emit m.tail o).2 with
 | none=>simp [ev] at ey;contradiction
 | some s=>
  have app:ys=xs++[s]:=by simpa [ev] using ey
  have row (t:List (Seg ℚ)):marksOf (scan none t)=marks rule 0 t:=correct none _ (by intro L e;contradiction)
  let q:=scan none xs
  have upd:marksOf (feed none q s)=marks rule 0 ys:=by
    rw [←row,app];simp [q,scan,List.foldl_append]
  have neq:marksOf q≠marksOf (feed none q s):=by
    rw [upd];change marksOf (scan none xs)≠_;rw [row];exact changed
  have valid:Valid xs xs q:=by
    have lic:Licensing none xs:=by intro L e;contradiction
    simpa [q,scan] using consume (used:=[]) xs lic (by simp) (beginOK xs)
  change ys.length∈marks rule 0 ys
  rw [←upd]
  cases pend:q.pending with
  | none=>simp [feed,pend] at neq
  | some pair=>
   rcases pair with ⟨buf,seed⟩
   obtain ⟨pre,ep,off,_⟩:∃ pre,xs=pre++buf ∧ q.off=pre.length ∧ _ := by simpa [pend] using valid.2.2
   unfold feed at neq ⊢
   simp only [pend] at neq ⊢
   split
   · simp [marksOf,app,ep,off,Nat.add_assoc]
   · rename_i no;simp [no,marksOf] at neq
theorem zeroEmpty (b:ℚ):observed []=observed [b]:=rfl

theorem ruinAtChange (l:List ℚ) (v:ℚ) (ch:observed l≠observed (l++[v])):
 ∃ extra:List ℚ,extra.length=10 ∧ snap ((l++[v])++extra)=none :=by
 induction l using List.reverseRecOn with
 | nil=>exact (ch (zeroEmpty _)).elim
 | append_singleton h a ih=>
   obtain ⟨hit,endMark⟩:=lastAtChange _ v ch
   exact fork (h:=h) (a:=a) (b:=v) _ rfl hit endMark

theorem afterPubNoChange {h:List ℚ} {p:Nat×Nat} (sound:Settled h p) (tail:List ℚ) :
 observed (h++tail)=observed h :=by
 induction tail using List.reverseRecOn with
 | nil=>simp
 | append_singleton t a ih=>
   have no:observed (h++t)=observed ((h++t)++[a]):=by
     by_contra ne
     obtain ⟨ext,_,bad⟩:=ruinAtChange (h++t) a ne
     have empty:=sound ((t++[a])++ext)
     rw [←List.append_assoc,←List.append_assoc,bad] at empty
     contradiction
   rw [←List.append_assoc,←no,ih]
#print axioms afterPubNoChange
end R2.Delayed
namespace R2.Delayed
theorem witness_ends {xs:List (Seg ℚ)} {ms:List Nat} {i:Nat} {js:List Nat} {ws:List (Finished xs)}
 (ev:Witness xs ms i js ws) : ∀ p∈ws.map (fun g=>(g.first,g.stop)),p.1∈ms ∧ p.2∈ms :=by
 induction ev with
 | nil=>simp
 | @step i j ps w fs a b _ tail ih=>
   intro p hp
   rcases List.mem_cons.mp hp with rfl|hm
   · exact ⟨List.mem_of_getElem? a,List.mem_of_getElem? b⟩
   · exact ih _ hm
theorem snapEnds (h:List ℚ) {p:Nat×Nat} (mem:p∈(snap h).getD []):p.1∈observed h ∧ p.2∈observed h :=by
 let s:=Stage.bottom (closedTicks h)
 let ms:=observed h
 change p∈((result 0 s).map _).getD [] at mem
 cases e:netBank s.items ms with
 | none=>have rr:result 0 s=none:=by change (netBank s.items ms).bind _=_;rw [e];rfl
         simp [rr] at mem
 | some fs=>
   cases e2:decompose (fixedF s.items ms fs) (ms.length-1) with
   | none=>have rr:result 0 s=none:=by change (netBank s.items ms).bind _=_;rw [e];exact e2
           simp [rr] at mem
   | some val=>
     obtain ⟨path,ws⟩:=val
     have rr:result 0 s=some (path,ws):=by change (netBank s.items ms).bind _=_;rw [e];exact e2
     simp only [rr,Option.map_some,Option.getD_some] at mem
     exact witness_ends (recovered e2).2 p mem
/-- 严格 sound 首次能读非空后，所有后续父身份在一张固定的有限积内。 -/
theorem finiteFuture {h:List ℚ} {p:Nat×Nat} (stable:Settled h p) (tail:List ℚ) {q:Nat×Nat}
 (visible:q∈(snap (h++tail)).getD []):q∈(observed h).product (observed h):=by
 have both:=snapEnds _ visible
 rw [afterPubNoChange stable tail] at both
 exact List.mem_product.mpr both
#print axioms finiteFuture
end R2.Delayed
