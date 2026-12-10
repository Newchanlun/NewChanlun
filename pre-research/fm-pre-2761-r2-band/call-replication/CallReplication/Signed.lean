import CallReplication.Dynamic
open R2.CallTree R2.SurfaceTowers
namespace R2.CallReplication
noncomputable section
set_option maxRecDepth 10000
/-- 支持的四种终端股价；当前活节点的市价不是在此处套用到期公式。 -/
theorem terminalCombo (w:Leaf):2*terminal 450 w-terminal 900 w=terminalStock w:=by
 cases w with
 | none => change 2*intrinsic 450 (stockR 81)-intrinsic 900 (stockR 81)=stockR 81
           rw [expiry.2.1];norm_num [intrinsic]
 | some p=>obtain ⟨_,z⟩:=p;fin_cases z <;> norm_num [terminal,terminalStock,underlying,intrinsic]
theorem syntheticStock (t:Time)(w:Leaf):
 2*price 450 t w-price 900 t w=stock t w:=by
 have E:(fun v=>2*terminal 450 v+(-1)*terminal 900 v)=terminalStock:=by
   funext v;linarith [terminalCombo v]
 have h:=condLinear t w (terminal 450) (terminal 900) 2 (-1)
 rw [E,allStock] at h
 unfold price;linarith
theorem staticFunds (b:Book)(t:Pre)(w:Leaf):Funds (marked b) t w b:=⟨rfl,fun _ _=>rfl⟩
theorem staticTrade (b:Book):CanTrade (marked b):=fun t w=>⟨b,staticFunds b t w⟩
def shareBook (B Q:ℝ):Book:=⟨B,Q,[]⟩
def callBook (B Q:ℝ):Book:=⟨B,0,[
 ⟨450,by norm_num,2*Q,1,by norm_num⟩,⟨900,by norm_num,-Q,1,by norm_num⟩]⟩
/-- 常数持仓：两张执行价 450 的多头减一张 900 合约，替一股，不额外注资。 -/
theorem signedReplica (B Q:ℝ):marked (callBook B Q)=marked (shareBook B Q):=by
 funext t w;simp only [callBook,shareBook,marked,quote,zero_mul,add_zero,qty,mul_one]
 rw [←syntheticStock t w];ring
/-- 两重各实际持 100、200 股；标准每张 100 股，六张多、三张空。 -/
def twoBook (B:ℝ):Book:=⟨B,0,[⟨450,by norm_num,6,100,by norm_num⟩,
                         ⟨900,by norm_num,-3,100,by norm_num⟩]⟩
theorem twoTranches (B:ℝ):marked (twoBook B)=marked (shareBook B (100+200)) ∧
 CanTrade (marked (twoBook B)) ∧ ¬Pure (twoBook B).calls:=by
 refine ⟨?_,staticTrade _,?_⟩
 · funext t w;simp only [twoBook,shareBook,marked,quote,zero_mul,add_zero,qty]
   rw [←syntheticStock t w];ring
 · intro h
   let leg:Leg:=⟨900,by norm_num,-3,100,by norm_num⟩
   have hm:leg∈(twoBook B).calls:=by simp [twoBook,leg]
   have hl:=h leg hm
   change (0:ℝ)≤ -3 at hl;linarith
theorem positiveTwoCounterpart (B:ℝ)(t:Pre){W:Time→Leaf→ℝ}(sw:CanTrade W)
 (b:Book)(hb:Funds W t none b)(h0:b.shares=0)(hp:Pure b.calls):
 ∃z:Side, 0<mass (some (t,z))/atomSum t.castSucc none (fun _=>1) ∧
 W 81 (some (t,z))≠marked (shareBook B (100+200)) 81 (some (t,z)):=by
 exact positiveMiss sw (staticTrade _) t B (100+200) (by norm_num)
   (staticFunds (shareBook B (100+200)) t none) b hb h0 hp
#print axioms signedReplica
#print axioms twoTranches
#print axioms positiveTwoCounterpart
end
end R2.CallReplication
