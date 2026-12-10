import CallReplication.Signed
open R2.CallTree
namespace R2.CallReplication
noncomputable section
set_option maxRecDepth 10000
private theorem quoteFromPay (gs:List Leg)(t:Time)(w:Leaf):
 CallTree.cond t w (fun v=>payout gs (terminalStock v))=quote gs t w:=by
 induction gs with
 | nil=>
   change CallTree.cond t w (fun _=>0)=0
   simpa using condLinear t w (fun _=>1) (fun _=>1) 0 0
 | cons g gs ih=>
   have h:=condLinear t w (terminal g.strike) (fun v=>payout gs (terminalStock v)) (qty g) 1
   simpa [quote,payout,legPay,terminal,price,ih] using h
theorem bookFromPay (b:Book)(t:Time)(w:Leaf):
 CallTree.cond t w (fun v=>finalAt b (terminalStock v))=marked b t w:=by
 have a:=condLinear t w (fun _=>1) terminalStock b.cash b.shares
 have b':=condLinear t w (fun v=>b.cash+b.shares*terminalStock v)
                          (fun v=>payout b.calls (terminalStock v)) 1 1
 simp only [mul_one,condOne,allStock] at a
 simpa only [one_mul,a,quoteFromPay,finalAt,marked] using b'
theorem fairDynamic {W:Time→Leaf→ℝ}(sw:CanTrade W):expectation (W 81)=W 0 none:=by
 apply uncondEval (live:=fun i=>W i none)
 refine ⟨rfl,?_⟩
 intro t
 obtain ⟨b,h⟩:=sw t none
 have ee:= (allBackward (fun v=>finalAt b (terminalStock v))).2 t
 dsimp only at ee
 rw [bookFromPay,bookFromPay,←h.1,←h.2 none rfl] at ee
 have E (z:Side):finalAt b (terminalStock (some (t,z)))=W 81 (some (t,z)):=(immediateExit sw t h z).symm
 simpa only [E] using ee
theorem extendedNoArbitrage {W:Time→Leaf→ℝ}(sw:CanTrade W)(h0:W 0 none=0)(hn:∀v,0≤W 81 v):
 ¬∃v,0<W 81 v:=by
 rintro ⟨v,hv⟩
 have h:0<expectation (W 81):=Finset.sum_pos' (fun w _=>mul_nonneg (massPos w).le (hn w))
   ⟨v,Finset.mem_univ _,mul_pos (massPos _) hv⟩
 rw [fairDynamic sw,h0] at h;exact lt_irrefl _ h
#print axioms extendedNoArbitrage
end
end R2.CallReplication
