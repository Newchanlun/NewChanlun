import G11.Controls

-- 独立调用：金额与价格可传有理数，Venue 可换整手与逐笔费用。
open G11 G11.Controls
def bought := enter unitVenue "新重" 330 3 110 ⟨110,3⟩
def risk : Permit := ⟨"sim:risk/新重/7","新重",100,0⟩
def trade := execute unitVenue bought (some risk) [⟨102,8⟩,⟨100,1⟩,⟨199/2,2⟩]
example : trade.sales.book.cash = 299 ∧ trade.sales.book.shares = 0 ∧
    realized? trade = some 31 := by decide +kernel
#print axioms G11.same_live_order
#print axioms G11.kept_iff
#print axioms G11.kept_cash_iff
#print axioms G11.each_fill_suffices
#print axioms G11.next_quote_on_path
#print axioms G11.guaranteed_locked_iff
#print axioms G11.Controls.gap_any_depth
#print axioms G11.Controls.thin_actual
#print axioms G11.Controls.exists_not_forall
