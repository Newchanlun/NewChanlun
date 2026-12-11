import ReversalInput
namespace Reversal
open Chan.Defs Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal
open ChanLab.Tower ChanLab.Signal Chan.Proofs.CanonicalTower
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def row : List Nat := [0,9,18,27,34,43,52,61,71,80,89,98,105,114,123,132,141]
def rows := [row,[0,71,141]]

theorem tickRead :
    tape.length = 143 ∧ tape.map Tick.time = List.range 143 ∧ tape.map Tick.price = history ∧
    (∀ q ∈ tape, 0 < q.price ∧ (q.time ≠ 71 → 2 < q.price)) ∧
    tape.extract 70 73 = [⟨70,6⟩,⟨71,2⟩,⟨72,16⟩] ∧
    base.items.length = 141 ∧ (tickBase.build ⟨tape,clockOK⟩).seq.items.length = 142 ∧
    (∀ q ∈ base.items.zipIdx,
       q.1.source.first = q.2 ∧ q.1.source.last = q.2+1 ∧
       history[q.2]? = some q.1.entry ∧ history[q.2+1]? = some q.1.exit ∧
       q.1.entry = q.1.zigStart ∧ q.1.exit = q.1.zigEnd ∧ q.1.entry ≠ q.1.exit) ∧
    (∀ p ∈ base.items.zip base.items.tail, p.1.zigEnd = p.2.zigStart) := by decide +kernel

def zig : Zigzag ℚ := ⟨base,tickRead.2.2.2.2.2.2.2.2⟩
theorem strictTape : (history.zip history.tail).all (fun x => decide (x.1 ≠ x.2)) = true ∧
    (history.zip history.tail).IsChain (fun x y => (x.1 < x.2) ≠ (y.1 < y.2)) := by decide +kernel

#time theorem computed : canonicalCuts R dir base = rows := by decide +kernel

-- 先给定同一行的实塔再用 canonicalCuts 与构造器等式识别，供各个观察起点共用。
def t : LevelTower R dir base := ⟨⟨[⟨row,by decide +kernel,by decide +kernel,by decide +kernel⟩,
    ⟨[0,71,141],by decide +kernel,by decide +kernel,by decide +kernel⟩],by decide +kernel⟩,
    by decide +kernel, by decide +kernel⟩

theorem actual : canonicalTower? R dir base = some t := by
  obtain ⟨w,hw,_,hc⟩ := canonicalTower?_isSome R dir carry_det carry_minThree base
  have eq : w = t := levelTower_eq_of_sameCuts (hc.trans computed : w.cuts = t.cuts)
  exact eq ▸ hw

theorem valid : ValidDecomp t = true ∧ IsLocalCanonical t = true := by
  obtain ⟨w,h,hc,-⟩ := canonicalTower?_isSome R dir carry_det carry_minThree base
  rw [actual] at h
  cases h
  exact ⟨validDecomp_of_localCanonical _ hc,hc⟩

#time theorem confirmations : confirmedCuts R dir base = rows := by decide +kernel
abbrev book (m o : Nat) := Decomposition.ofTowerStage? t m (certifyStage pol R m o)
theorem readBook (m o : Nat) : dec m o = book m o := by simp [decompAtDepth?,actual]
end Reversal
