import CallTree.Replay
open R2.CallTree R2.SurfaceTowers
namespace R2.CallReplication
noncomputable section
set_option maxRecDepth 10000
def intrinsic (k s:ℝ):ℝ:=max (s-k) 0
def terminal (k:ℝ) (w:Leaf):ℝ:=intrinsic k (terminalStock w)
def price (k:ℝ) (t:Time) (w:Leaf):ℝ:=cond t w (terminal k)
theorem stockNonneg (w:Leaf) : 0≤terminalStock w:=by
 rcases w with _|⟨_,z⟩
 · change 0≤stockR 81;rw [expiry.2.1];norm_num
 · fin_cases z <;> norm_num [terminalStock,underlying]
theorem condSide {t:Time}{w:Leaf}{j:Pre}{z:Side} (h:seen t w=some (j,z)) (F:Leaf→ℝ):
 cond t w F=F (some (j,z)):=by
 unfold CallTree.cond;rw [sideAtom h,sideAtom h];have hp:=massPos (some (j,z));field_simp
theorem spineQuote (F:Leaf→ℝ)(t:Time):spineSum t F=stay^t.val*cond t none F:=by
 unfold CallTree.cond;rw [liveAtom (w:=none) rfl,spineMass]
 have h:0<stay^t.val:=pow_pos (by norm_num [stay]) _;field_simp
theorem allBackward (F:Leaf→ℝ):Backward F (fun t=>cond t none F):=by
 constructor
 · have q:=spineQuote F (81:Time);rw [spineLast] at q
   change stay^81*F none=stay^81*cond 81 none F at q
   exact (mul_left_cancel₀ (pow_pos (by norm_num [stay]) 81).ne' q).symm
 · intro t
   have q:=spineSplit t F;rw [spineQuote,spineQuote] at q
   change stay^t.val*cond t.castSucc none F=stay^(t.val+1)*cond t.succ none F+
      ∑ z:Side,(stay^t.val*residual t z)*F (some (t,z)) at q
   simp only [pow_succ,mul_assoc,←Finset.mul_sum,←mul_add] at q
   exact mul_left_cancel₀ (pow_pos (by norm_num [stay]) t.val).ne' q
theorem priceValue (k:ℝ) :
 price k=value (fun t=>cond t none (terminal k)) (fun z=>intrinsic k (underlying z)) := by
 funext t w;rw [price,atAllNodes (allBackward _)];rfl
theorem priceMartingale (k:ℝ) (t:Pre)(w:Leaf):
 cond t.castSucc w (price k t.succ)=price k t.castSucc w:=by
 rw [priceValue]
 exact onePeriod t ((allBackward (terminal k)).2 t) w
theorem priceExpires (k:ℝ)(w:Leaf):price k 81 w=terminal k w:=by
 rw [price,atAllNodes (allBackward _),lastSeen];cases w
 · exact (allBackward _).1
 · rfl
theorem atomPositive (t:Time)(w:Leaf):0<atomSum t w (fun _=>1):=by
 cases h:seen t w with
 | none=>rw [liveAtom h,spineEval oneBack,mul_one];exact pow_pos (by norm_num [stay]) _
 | some p=>obtain ⟨j,z⟩:=p;rw [sideAtom h,mul_one];exact massPos _
theorem condMono (t:Time)(w:Leaf){F G:Leaf→ℝ} (h:∀v,F v≤G v):cond t w F≤cond t w G:=by
 apply div_le_div_of_nonneg_right _ (atomPositive _ _).le
 apply Finset.sum_le_sum;intro v _;split
 · exact mul_le_mul_of_nonneg_left (h v) (massPos v).le
 · rfl
theorem atomLinear (t:Time)(w:Leaf)(F G:Leaf→ℝ)(a b:ℝ):
 atomSum t w (fun v=>a*F v+b*G v)=a*atomSum t w F+b*atomSum t w G:=by
 unfold atomSum
 rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl;intro v _;split <;> ring
theorem condLinear (t:Time)(w:Leaf)(F G:Leaf→ℝ)(a b:ℝ):
 cond t w (fun v=>a*F v+b*G v)=a*cond t w F+b*cond t w G:=by
 unfold CallTree.cond;rw [atomLinear];ring
theorem condOne (t:Time)(w:Leaf):cond t w (fun _=>1)=1:=by
 unfold CallTree.cond;exact div_self (atomPositive t w).ne'
#print axioms priceMartingale
end
end R2.CallReplication
