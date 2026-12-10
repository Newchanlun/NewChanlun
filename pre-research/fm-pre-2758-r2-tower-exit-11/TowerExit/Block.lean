module
public import TowerExit.Alignment
/-! 完成块末枢的结论区分「已登记完成块」和只由价格能推出的出核条件。 -/
@[expose] public section
namespace R2.TowerExit
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.SignalBasics Chan.Proofs.RealEndpoints
universe u
variable {P : Type u} [LinearOrder P]
private theorem stop_ge (z : Center P) : z.start + 3 ≤ z.stop := by
  simp only [Center.stop, Center.cover, List.length_cons]; omega

private theorem last_eq_recent (d : Decomposition P) (b : Finished d.steps)
    (hb : b ∈ d.ledger.completed) (z : Center P) (hz : b.centers.getLast? = some z)
    (horig : d.origin ≤ z.start) (z' : Center P) (hr : d.recent d.origin (b.stop+1) = some z') :
    z' = z := by
  have hbmarks : b.stop ∈ d.marks := by
    have hmem : (b.first, b.stop) ∈ d.ledger.completed.map (fun b => (b.first, b.stop)) :=
      List.mem_map_of_mem hb
    rw [d.ledger.aligned] at hmem
    exact List.mem_of_mem_tail (List.of_mem_zip hmem).2
  have hzb : z ∈ b.centers := List.mem_of_getLast? hz
  obtain ⟨hzfirst, hzstop, _⟩ := b.inside z hzb
  have hacc := d.ledger.accounts b hb
  have hzled : z ∈ d.ledger.centers := by
    rw [← hacc] at hzb
    exact (List.mem_filter.mp hzb).1
  have hzs := stop_ge z
  obtain ⟨hz'led, hz'orig, hz'3, _, _⟩ := recent_spec d d.origin (b.stop + 1) z' hr
  have hz's := stop_ge z'
  have hmemf : z ∈ d.ledger.centers.filter fun w =>
      decide (d.origin ≤ w.start ∧ w.start + 3 ≤ b.stop + 1) := by
    rw [List.mem_filter]
    exact ⟨hzled, by simp only [decide_eq_true_eq]; omega⟩
  have hpw : (d.ledger.centers.filter fun w =>
      decide (d.origin ≤ w.start ∧ w.start + 3 ≤ b.stop + 1)).Pairwise
      (fun a b => a.stop ≤ b.start) :=
    d.ledger.chronological.sublist List.filter_sublist
  have hlast : z = z' ∨ z.stop ≤ z'.start := by
    obtain ⟨init, hinit⟩ := List.getLast?_eq_some_iff.mp hr
    rw [hinit] at hmemf hpw
    rw [List.mem_append, List.mem_singleton] at hmemf
    rcases hmemf with hi | rfl
    · exact Or.inr ((List.pairwise_append.mp hpw).2.2 z hi z' List.mem_cons_self)
    · exact Or.inl rfl
  rcases hlast with h | h
  · exact h.symm
  · exfalso
    rcases d.ledger.respectsCuts z' hz'led b.stop hbmarks with hc | hc
    · omega
    · have hz'b : z' ∈ b.centers := by
        rw [← hacc, List.mem_filter]
        exact ⟨hz'led, by simp only [decide_eq_true_eq]; omega⟩
      have hpwb := b.ordered
      obtain ⟨init, hinit⟩ := List.getLast?_eq_some_iff.mp hz
      rw [hinit] at hz'b hpwb
      rw [List.mem_append, List.mem_singleton] at hz'b
      rcases hz'b with hi | rfl
      · have := (List.pairwise_append.mp hpwb).2.2 z' hi z List.mem_cons_self
        omega
      · omega

/-- 用项目正式三买、三卖入口按一侧统一选择，不带替代分支。-/
def formalThird (d : Decomposition P) : Dir → Nat → Bool
  | .up => isThirdBuy d
  | .down => isThirdSell d

/-- 任一已提取塔层，块末一段恰为正式三类点的离开段时：实际被读取的枢就是该
完成块的末枢，真实离开末价严格出核。两侧同式。 -/
theorem finished_exit {r : BlockRule.{u}} {base : AltSeq P} {dir : CoarseDirPolicy}
    (t : LevelTower r dir base) (k : Nat)
    (cert : (xs : List (Seg P)) → (marks : List Nat) → Option (StageLedger r k xs marks))
    {d : Decomposition P} (hj : TrueJoined base.items)
    (he : Decomposition.ofTowerStage? t k cert = some d)
    (b : Finished d.steps) (hb : b ∈ d.ledger.completed)
    (z : Center P) (hz : b.centers.getLast? = some z) (horig : d.origin ≤ z.start)
    (side : Dir) (h3 : formalThird d side (b.stop+1) = true) :
    d.recent d.origin (b.stop+1) = some z ∧
    ∃ l back : Seg P, d.steps[b.stop-1]? = some l ∧ d.steps[b.stop]? = some back ∧
      l.exit = back.entry ∧ d.prices? (b.stop-1) = some (l.entry,l.exit) ∧
      firstExit z side l.exit = true := by
  have h3' : thirdPoint d side (b.stop+1) = true := by
    cases side <;> simp only [formalThird,isThirdBuy,isThirdSell,Bool.and_eq_true] at h3 <;> exact h3.2
  obtain ⟨_,z',l,back,hr,h1,h2,hj',hp,hx⟩ := third_exit_on_tower t k cert hj he side (b.stop+1) h3'
  obtain rfl := last_eq_recent d b hb z hz horig z' hr
  exact ⟨hr,l,back,by simpa only [show b.stop+1-2=b.stop-1 by omega] using h1,
    by simpa only [Nat.add_one_sub_one] using h2,hj',
    by simpa only [show b.stop+1-2=b.stop-1 by omega] using hp,hx⟩
end R2.TowerExit
#print axioms R2.TowerExit.finished_exit
