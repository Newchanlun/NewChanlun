import Window
open Joint FundFills
namespace Switch
def offered (i : Fin 3) : Pair Lane :=
  let x:=start (reserve i) (some ad) 1
  ⟨prepare 1106 (prices 1106) x.fast,prepare 1106 (prices 1106) x.slow⟩
private theorem issuedFast (i : Fin 3) : Offer ad (prices 1106) (offered i).fast := by
  constructor <;> revert i <;> decide +kernel
private theorem issuedSlow (i : Fin 3) : Offer ad (prices 1106) (offered i).slow := by
  constructor <;> revert i <;> decide +kernel
theorem preciseDepth (i : Fin 3) (askOld bidNew : Nat) :
    fullTrace 1107 (prices 1106) (prices 1107) (depths 2 askOld 0 0) (depths 2 2 bidNew 0) (offered i) ↔
    2≤askOld ∧ 2≤bidNew ∧ 117≤reserve i := by
  rw [window_iff _ ad _ _ _ _ _ (issuedFast i) (issuedSlow i) (by decide) (by decide) (by decide +kernel) (by decide +kernel)]
  have f : (offered i).fast.now.state.book.cash=147 := by revert i;decide +kernel
  have s : (offered i).slow.now.state.book.cash=reserve i+3 := by revert i;decide +kernel
  have op : prices 1106 ad.src=139 := by decide +kernel
  have np : prices 1107 ad.dst=259 := by decide +kernel
  rw [f,s,op,np]
  change (2≤askOld ∧ 2≤bidNew ∧ (259:ℚ)≤147+139 ∧ 259≤reserve i+3+139) ↔ _
  constructor <;> intro h <;> rcases h with ⟨a,b,h⟩
  · exact ⟨a,b,by linarith [h.2]⟩
  · exact ⟨a,b,by norm_num,by linarith⟩

-- 入口先取旧回执与实际候选；第二次也从已买入的证券再请求，不输入叶标签或预填股票。
def returning (v : Pair Lane) : Pair Lane :=
  let f:=request v.fast.now.name (hist 1109) true
  let l:=request v.slow.now.name (hist 1109) true
  let a:=step 1109 (prices 1109) ample ⟨accept 1109 f v.fast,accept 1109 l v.slow⟩
  step 1111 (prices 1111) ample (step 1110 (prices 1110) ample a)
def toSecond (c : ℚ) :=
  (actualStart c true 1).map (fun v=>
    let a:=step 1106 (prices 1106) (depths 2 2 0 0) v
    step 1108 (prices 1108) ample (step 1107 (prices 1107) (depths 2 2 2 0) a))
def routeChain (c : ℚ) := (toSecond c).map returning
theorem onPath :
    toSecond 142=some resident ∧ bothAt .d resident ∧
    ∃ v, routeChain 142=some v ∧ bothAt .a v ∧
      audit v.fast=(.a,147,1,0,none) ∧ audit v.slow=(.a,145,1,0,none) := by
  have forward : toSecond 142=some resident := by unfold toSecond;rw [beginActual];rfl
  refine ⟨forward,by decide +kernel,backBuy (some da),?_,?_⟩
  · unfold routeChain;rw [forward];change some (returning resident)=_
    have f:resident.fast.now.name=.d := by decide +kernel
    have l:resident.slow.now.name=.d := by decide +kernel
    unfold returning;rw [f,l]
    simp only [request,ite_true,secondPermit.2];rfl
  · decide +kernel
#print axioms preciseDepth
#print axioms onPath
end Switch
