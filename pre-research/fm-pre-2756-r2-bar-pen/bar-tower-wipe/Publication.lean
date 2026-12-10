import BarTower
import WF1E61RevDefs
import Chan.Proofs.CanonicalTowerExistence
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Base Chan.Exec ChanLab.Tower
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws
namespace R2.BarTower
abbrev rule := carryNineRule CarryNineParams.default
abbrev feed := segmentFeed (P := Int) ⟨.up⟩ oldPenRule 0 .main
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000
theorem freshEmpty : (base (b 5)).items = [] := by decide +kernel
theorem oldTen : (base old).items.length = 10 := by decide +kernel
theorem canonEmpty : canonicalCuts rule .firstSegment (base (b 5)) = [] := by
  unfold canonicalCuts
  rw [freshEmpty]; rfl

/-- 对这一个真实前缀，原完成块流接口的 sound 已经迫使每层读空。
    这并非声称所有 K 线历史都可抹空。 -/
theorem safeMustWait (S : CompletedBlockStreamOn rule .firstSegment feed) (k : Nat) :
    S.read old k = [] := by
  cases hr : S.read old k with
  | nil => rfl
  | cons a rest =>
    exfalso
    have ha : a ∈ S.read old k := by rw [hr]; exact List.mem_cons_self
    have noEnds : rule.ends 0 (base (b 5)).items [] 0 = [] := by rw [freshEmpty]; rfl
    obtain ⟨t, hc, _⟩ := emptyTower_unique (dir := .firstSegment) noEnds
    have pref : old <+: b 5 := history.2 ▸ List.prefix_append old [extra]
    have hb := S.sound old k a ha (b 5) pref t
    change InCanonRow t.val.cuts a at hb
    obtain ⟨row, hrow, _⟩ := hb
    rw [hc] at hrow
    simp at hrow

#print axioms safeMustWait
end R2.BarTower
