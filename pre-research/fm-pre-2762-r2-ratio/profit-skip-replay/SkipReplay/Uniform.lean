import SkipReplay.Bridge

namespace SkipReplay

/-- 每一个原机会都预留完整买款、买费、卖费，不指望其他回合赚出本金。 -/
def escrow : List Slot → ℤ
  | [] => 0
  | x::xs => debit x + x.leave.fee + escrow xs

theorem escrow_append (a b : List Slot) : escrow (a++b) = escrow a + escrow b := by
  induction a with
  | nil => simp [escrow]
  | cons x xs ih => simp [escrow,ih,add_assoc]

theorem escrow_bounds (a : List Slot) :
    0 ≤ escrow a ∧ reserve a ≤ escrow a ∧ -(escrow a) ≤ gains a := by
  induction a with
  | nil => simp [escrow,reserve,gains]
  | cons x xs ih =>
    have d : 0 ≤ debit x := by unfold debit cost; positivity
    have g : -(debit x + x.leave.fee) ≤ gain x := by
      change -(debit x + (x.leave.fee : ℤ)) ≤ (↑(qty x*x.leave.price) - x.leave.fee) - debit x
      omega
    change 0 ≤ debit x + x.leave.fee + escrow xs ∧
      max (debit x) (reserve xs - gain x) ≤ debit x + x.leave.fee + escrow xs ∧
      -(debit x + x.leave.fee + escrow xs) ≤ gain x + gains xs
    omega

/-- 在全额预留、不复投的固定数量策略族中，不仅找到了抽象的低速记录，
    也真有一条“开盘前固定序号、只跳一次”的适应策略在这条路径上严格改善读数。 -/
theorem funded_exists_win (u : UnitOfProfit) (ss : List Slot) (c : ℤ)
    (ordered : orderedFrom 0 ss)
    (M : ∀ s ∈ ss, executableMarket s) (capital : escrow ss ≤ c)
    (n : 2 ≤ ss.length)
    (diff : ∃ a ∈ rows u ss, ∃ b ∈ rows u ss, a.profit/a.time ≠ b.profit/b.time) :
    ∃ k < ss.length, ∃ old new : ℚ,
      measure u (run fixed (flat c) (all ss)).2 = some old ∧
      measure u (run fixed (flat c) (skipAt k ss)).2 = some new ∧ old < new := by
  have two : 2 ≤ (rows u ss).length := by simpa [rows] using n
  have pos : ∀ x ∈ rows u ss, 0 < x.time := by
    intro x hx
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp hx
    have lt := (M s mem).2.2.2.1
    change 0 < ((s.leave.time - s.enter.time : ℕ) : ℚ)
    exact_mod_cast Nat.sub_pos_of_lt lt
  obtain ⟨A,y,B,part,old,new,orig,res,lt⟩ := exists_strict_drop _ two pos diff
  obtain ⟨pre,suffix,eq1,ap,suf⟩ := List.map_eq_append_iff.mp part
  obtain ⟨x,tail,eq2,xy,tb⟩ := List.map_eq_cons_iff.mp suf
  subst suffix
  subst ss
  have rc := (escrow_bounds (pre++x::tail)).2.1.trans capital
  have head := escrow_bounds pre
  have rest := escrow_bounds tail
  have d : 0 ≤ debit x := by unfold debit cost; positivity
  rw [escrow_append] at capital
  change escrow pre + (debit x + ↑x.leave.fee + escrow tail) ≤ c at capital
  have pc : reserve pre ≤ c := by omega
  have tc : reserve tail ≤ c + gains pre := by omega
  have sc := skip_scores u pre tail x c M rc pc tc
  refine ⟨pre.length,by simp,old,new,sc.1.trans orig,?_,lt⟩
  rw [sc.2]
  simpa only [rows,List.map_append,ap,tb] using res

end SkipReplay
