import CallTree.Atoms
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level ChanLab.Tower R2.CanonDeep R2.Vertices R2.SurfaceTowers
namespace R2.CallTree
noncomputable section
set_option maxRecDepth 10000
def value (live:Time→ℝ) (side:Side→ℝ) (t:Time) (w:Leaf):ℝ:=
 match seen t w with | none=>live t | some j=>side j.2
def stock := value stockR underlying
def call := value actual sideCall
def terminalStock : Leaf→ℝ | none=>stockR 81 | some j=>underlying j.2
def terminalCall (w:Leaf):ℝ:=payoff (terminalStock w)
theorem lastSeen (w:Leaf):seen 81 w=w:=by
 rcases w with _|⟨j,z⟩
 · rfl
 · exact ite_eq_left (show j.val<81 by omega)
theorem lastStock (w:Leaf):stock 81 w=terminalStock w:=by
 unfold stock value;rw [lastSeen];cases w <;> rfl
theorem pathExpiration : actual 81=payoff (stockR 81):=by
 rw [expiry.2.1,expiry.2.2];norm_num [payoff]
theorem lastCall (w:Leaf):call 81 w=payoff (stock 81 w):=by
 rw [lastStock];unfold call value;rw [lastSeen];cases w
 · exact pathExpiration
 · rfl
theorem allStock (t:Time)(w:Leaf):cond t w terminalStock=stock t w:=by
 exact atAllNodes (F:=terminalStock) (live:=stockR) ⟨rfl,stockStep⟩ t w
theorem allCall (t:Time)(w:Leaf):cond t w terminalCall=call t w:=by
 exact atAllNodes (F:=terminalCall) (live:=actual) ⟨pathExpiration,callStep⟩ t w

private theorem flatSum {t:Time}{F:Leaf→ℝ} (h:∀v,seen t v=none→F v=F none):
 spineSum t F=stay^t.val*F none:=by
 have he:atomSum t none F=atomSum t none (fun _=>1)*F none:=by
  simp only [atomSum,show seen t none=none from rfl,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro u _
  by_cases e:seen t u=none
  · simp [e,h u e]
  · simp [e]
 rw [liveAtom (w:=none) rfl,liveAtom (w:=none) rfl,spineEval oneBack] at he
 simpa using he
theorem onePeriod {live:Time→ℝ} {side:Side→ℝ} (t:Pre)
 (m:live t.castSucc=stay*live t.succ+∑z:Side,residual t z*side z) (w:Leaf):
 cond t.castSucc w (value live side t.succ)=value live side t.castSucc w:=by
 unfold cond
 cases e:seen t.castSucc w with
 | none=>
  have flat:∀v,seen t.succ v=none→value live side t.succ v=value live side t.succ none := by
   intro v ev;unfold value;rw [ev];rfl
  rw [liveAtom e,liveAtom e,spineSplit,flatSum flat,spineEval oneBack]
  have atExit (z:Side): value live side t.succ (some (t,z))=side z:=by simp [value,seen]
  simp_rw [atExit]
  change (stay^(t.val+1)*live t.succ+∑z:Side,(stay^t.val*residual t z)*side z)/
     (stay^t.val*1)=value live side t.castSucc w
  have ev:value live side t.castSucc w=live t.castSucc:=by simp [value,e]
  rw [ev,m];simp only [pow_succ,mul_assoc,←Finset.mul_sum,←mul_add,mul_one]
  field_simp [show (0:ℝ)<stay by norm_num [stay]]
 | some p=>
  obtain ⟨j,z⟩:=p
  have earlier:j.val<t.val ∧ w=some (j,z):=by
   rcases w with _|⟨a,b⟩
   · simp [seen] at e
   · simp only [seen] at e;split at e
     · obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj e);exact ⟨by assumption,rfl⟩
     · contradiction
  rw [sideAtom e,sideAtom e]
  have hp:=massPos (some (j,z))
  have es:seen t.succ (some (j,z))=some (j,z):=by exact ite_eq_left (show j.val<t.val+1 by omega)
  simp only [value,es,e,mul_one];field_simp

theorem allMartingales (t:Pre)(w:Leaf):
 cond t.castSucc w (stock t.succ)=stock t.castSucc w ∧
 cond t.castSucc w (call t.succ)=call t.castSucc w := ⟨onePeriod t (stockStep t) w,onePeriod t (callStep t) w⟩
/-- 仅按股票终值和固定行权价定价，不把前包报价当作路径输入。 -/
def pricedAlong (t:Time):ℝ:=cond t none (fun w=>payoff (stock 81 w))
theorem recovered : pricedAlong=actual := by
 funext t
 have hf:(fun w=>payoff (stock 81 w))=terminalCall:=by funext w;rw [lastStock];rfl
 change cond t none _=_;rw [hf,allCall];rfl
theorem sameStock : (fun t:Time=>stock t none)=stockR:=rfl
theorem pathMass : mass none=(1/200:ℝ)^81 ∧ 0<mass none := ⟨rfl,massPos _⟩
#print axioms allCall
#print axioms allMartingales
#print axioms recovered
end
end R2.CallTree
