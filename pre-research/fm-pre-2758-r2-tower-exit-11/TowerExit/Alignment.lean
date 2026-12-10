module

public import Chan.Proofs.RealEndpoints
public import Chan.Proofs.SignalBasics
public import Chan.Proofs.CenterBasics

/-! 从合法账本认证的真实塔层读正式三类信号。只传递末价的结构出核门，
不传递一类信号或力度结论。 -/
@[expose] public section
namespace R2.TowerExit
open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.RealEndpoints Chan.Proofs.SignalBasics Chan.Proofs.CenterBasics

universe u
variable {P : Type u} [LinearOrder P]

/-- 把几何塔的全层真实端价共端定理送到实际成功提取的分解；含第零层和塔顶。 -/
theorem joined_of_extract {r : BlockRule.{u}} {base : AltSeq P} {dir : CoarseDirPolicy}
    (t : LevelTower r dir base) (k : Nat)
    (cert : (xs : List (Seg P)) → (marks : List Nat) → Option (StageLedger r k xs marks))
    {d : Decomposition P} (hj : TrueJoined base.items)
    (he : Decomposition.ofTowerStage? t k cert = some d) : TrueJoined d.steps := by
  cases dir
  unfold Decomposition.ofTowerStage? at he
  split at he <;> try contradiction
  rename_i ls top hs
  split at he <;> try contradiction
  rename_i st ms hm
  split at he <;> try contradiction
  cases he
  apply tower_allStages_trueJoined hj t hs st
  split at hm
  · cases hm; simp
  · have hmem := List.mem_of_getElem? hm
    exact List.mem_append_left _ (List.mem_map_of_mem (f:=Prod.fst) hmem)

private theorem exit_of_shape {d : Decomposition P} (hj : TrueJoined d.steps)
    {z : Center P} {side : Dir} {i : Nat} (ht : z.thirdAt side d.steps i = true) :
    ∃ (l b : Seg P), d.steps[i]? = some l ∧ d.steps[i+1]? = some b ∧
      l.exit = b.entry ∧ d.prices? i = some (l.entry, l.exit) ∧ firstExit z side l.exit = true := by
  have hg := thirdAt_imp_thirdShapeAt ht
  have pack (l b : Seg P) (hl : d.steps[i]? = some l) (hb : d.steps[i+1]? = some b) :
      l.exit = b.entry ∧ d.prices? i = some (l.entry, l.exit) := by
    obtain ⟨hi, hli⟩ := List.getElem?_eq_some_iff.mp hl
    obtain ⟨hi', hbi⟩ := List.getElem?_eq_some_iff.mp hb
    refine ⟨by simpa [hli, hbi] using List.isChain_iff_getElem.mp hj i hi', ?_⟩
    obtain ⟨⟨en,ex⟩, hpe⟩ := Option.isSome_iff_exists.mp ((prices?_isSome_iff d _).2 hi)
    obtain ⟨s, hs, hen, hex, _⟩ := prices?_eq_some_spec d _ _ _ hpe
    rw [hl] at hs
    cases hs; simpa [hen, hex] using hpe
  cases side with
  | down =>
    obtain ⟨_,l,b,hl,hb,_,hev⟩ := (thirdShapeAt_down_iff _ _ _).mp hg
    obtain ⟨eq,pr⟩ := pack l b hl hb
    refine ⟨l,b,hl,hb,eq,pr,?_⟩
    simpa [firstExit,ahead,edge,eq] using lt_of_le_of_lt b.entryInside.2 hev.2.2
  | up =>
    obtain ⟨_,l,b,hl,hb,_,hev⟩ := (thirdShapeAt_up_iff _ _ _).mp hg
    obtain ⟨eq,pr⟩ := pack l b hl hb
    refine ⟨l,b,hl,hb,eq,pr,?_⟩
    simpa [firstExit,ahead,edge,eq] using lt_of_lt_of_le hev.2.2 b.entryInside.1

/-- 任意可提取层上，正式三类几何的离开段实际出口价满足相应严格出核门。 -/
theorem third_exit_on_tower {r : BlockRule.{u}} {base : AltSeq P} {dir : CoarseDirPolicy}
    (t : LevelTower r dir base) (k : Nat)
    (cert : (xs : List (Seg P)) → (marks : List Nat) → Option (StageLedger r k xs marks))
    {d : Decomposition P} (hj : TrueJoined base.items)
    (he : Decomposition.ofTowerStage? t k cert = some d) (side : Dir) (cut : Nat)
    (h3 : thirdPoint d side cut = true) :
    2 ≤ cut ∧ ∃ (z : Center P) (l b : Seg P), d.recent d.origin cut = some z ∧
      d.steps[cut-2]? = some l ∧ d.steps[cut-1]? = some b ∧
      l.exit = b.entry ∧ d.prices? (cut-2) = some (l.entry, l.exit) ∧
      firstExit z side l.exit = true := by
  obtain ⟨hk,_,_,z,hz,ht⟩ := thirdPoint_implies_thirdAt d side cut h3
  obtain ⟨l,b,hl,hb,eq,pr,ex⟩ := exit_of_shape (joined_of_extract t k cert hj he) ht
  exact ⟨hk,z,l,b,hz,hl,by simpa only [show cut-2+1=cut-1 by omega] using hb,eq,pr,ex⟩
end R2.TowerExit
#print axioms R2.TowerExit.joined_of_extract
#print axioms R2.TowerExit.third_exit_on_tower
