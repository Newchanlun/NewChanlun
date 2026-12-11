import Capital
open Joint FundFills
namespace Verify
set_option maxRecDepth 4096
def ending (t : ℚ) (b : Held) : Prop :=
  b.state.fast.book.shares=1 ∧ b.state.slow.book.shares=1 ∧
  b.state.fast.live=none ∧ b.state.slow.live=none ∧ t≤b.state.fast.book.cash
instance (t : ℚ) (b : Held) : Decidable (ending t b) := by unfold ending; infer_instance
def worst (m : Move) := decide (m=.trimFast)
def floorCash (m : Move) : ℚ := if m=.stay then 150 else 147

-- 即使每叶自行选两条不同的末命令，也不得超过这个首单的最差叶现金。
theorem byMove (m : Move) (t : ℚ) :
    (∀ z, ∃ k, ending t (advance (carried m 142) (forkPrice z) k)) ↔ t≤floorCash m := by
  constructor
  · intro h
    obtain ⟨k,one,_,_,_,cash⟩:=h (worst m)
    have v := advanceValue (carried m 142) (forkPrice (worst m)) k
    have mark : value (forkPrice (worst m)) (carried m 142).state.fast.book =
        floorCash m + forkPrice (worst m) := by cases m <;> decide +kernel
    rw [mark] at v
    unfold value at v
    rw [one] at v
    push_cast at v
    linarith
  · intro le z
    let p:=forkPrice z
    let b:=advance (carried m 142) p ⟨.reverse p,.reverse p⟩
    have h : ending (floorCash m) b := by cases m <;> cases z <;> decide +kernel
    exact ⟨_,h.1,h.2.1,h.2.2.1,h.2.2.2.1,le.trans h.2.2.2.2⟩

theorem sharp (t : ℚ) :
    (∃ (π : Rule) (σ : Later), ∀ z, ∃ b, play π σ z 142=some b ∧ ending t b) ↔ t≤150 := by
  rw [twoStage 142 (fun _ => ending t)]
  constructor
  · rintro ⟨m,h⟩
    exact ((byMove m t).mp h).trans (by cases m <;> decide)
  · intro h
    exact ⟨.stay,(byMove .stay t).mpr (by simpa [floorCash] using h)⟩
#print axioms sharp

attribute [local irreducible] history paths dispatch follow instructions rhythm Joint.tape
-- 账户证券随实仓传来；本函数不接收候选名。两重读筛中那只股自己的发布。
def picked (h : History) (old : Stock × Pair Book) (names : List Stock) := do
  let [s] := names | none
  if old.1 != s then none else
    dispatch (fun x _ => asMove (instructions x s)) h s old.2
def fromScreen (h : History) (old : Stock × Pair Book) := picked h old (paths h)
def desk (z : Bool) :=
  (fromScreen (history z 1104) (.a,initial z 142)).bind
    (fun (r,b) => (follow (history z 1105) b).map (fun b' => (r,b')))
private theorem hitA (h : History) (b : Pair Book) (eq : paths h=[.a]) :
    fromScreen h (.a,b)=dispatch rhythm h .a b := by
  calc
    _ = picked h (.a,b) [.a] := congrArg (picked h (.a,b)) eq
    _ = _ := by unfold rhythm; rfl
theorem dynamicEq (z : Bool) : desk z=liveDesk z :=
  congrArg (fun x : Option (InstrumentReceipt × Held) =>
    x.bind (fun (r,b) => (follow (history z 1105) b).map (fun b' => (r,b'))))
    (hitA _ _ (onlyPath z))
theorem changed : paths (history false 1105)=[.d] ∧
    (desk false).map (fun (r,b) => (r,b.stock,rows b)) =
      some (.rejectLotUseStock,.a,((147,1,1,1,none),(145,1,1,1,none))) :=
  ⟨nextPaths false, (congrArg (Option.map (fun (x : InstrumentReceipt × Held) =>
    (x.1,x.2.stock,rows x.2))) (dynamicEq false)).trans (consumer false).2.2⟩
def books (b : Held) : Pair Book := ⟨b.state.fast.book,b.state.slow.book⟩
theorem guarded : fromScreen (history false 1105) (.a,books (carried .addFast 142))=none := by
  exact congrArg (picked (history false 1105) (.a,books (carried .addFast 142))) (nextPaths false)
-- 对照：抹去证券后，裸 dispatch 无从知道这两本账持的是甲，竟可按丁以259成交。
theorem erased :
    (dispatch (fixed .trimFast) (history false 1105) .d (books (carried .addFast 142))).map
      (fun (_,b) => (b.stock,b.state.fast.book.cash,b.state.slow.book.cash))=some (.d,267,25) := by
  have p : (history false 1105 (.single .d)).getLast?=some 259 :=
    (lastQuote false (.single .d) 1104).trans (by decide +kernel)
  have path : paths (history false 1105)=[.d] := nextPaths false
  rw [dispatchWhen (fixed .trimFast) _ .d (books (carried .addFast 142)) path p rfl]
  decide +kernel
-- 同两叶的实际快慢现金增量正好是 lotNecessary 所比较的逐账目标。
theorem sameLeafPay (z : Bool) :
    let s:=unwind (carried .addFast 142).state (tape z (.single .a) 1104)
    (s.fast.book.cash-150,s.slow.book.cash-142)=(profitTarget 1 z,profitTarget (-1) z) := by
  cases z <;> decide +kernel
#eval [true,false].map fun z =>
  (follow (history z 1105) (carried .addFast 142)).map (fun b => (b.stock,rows b))
-- 同侧只剩一股时，排头没钱不会占量；两人有钱也不能让后一重重复吃掉它。
#eval [0,100].map fun c =>
  let s:=matchBook 100 (cap 1 0) ⟨ticket (fresh c) .buy 100,ticket (fresh 100) .buy 100⟩
  (s.fast.book.shares,s.slow.book.shares)
#print axioms changed
#print axioms erased
#print axioms sameLeafPay
end Verify
