import X46.Stream
namespace X46
/-- F 可包含原始 K 全历史、其他层、账本与力度等在线信息。该条件不要求 (a) 只读本层的摘要。 -/
theorem other_exit_on_full_frame {F : Type} (view : F → Reading) (a : F → Bool) (pre rest : List F) (hit : F)
    (need : ∀ f, a f = true → (view f).following.isSome = true)
    (noLeg : ∀ f ∈ pre, (view f).following = none)
    (noNew : ∀ f ∈ pre, (view f).newCenter.isSome = false)
    (hitNew : (view hit).newCenter.isSome = true) :
    earliest (fun f => a f || (view f).newCenter.isSome) (pre++hit::rest) = some hit := by
  rw [first_exit_union a (fun f : F => (view f).newCenter.isSome) pre rest hit noNew hitNew]
  have h : earliest a pre = none := by
    unfold earliest
    apply List.find?_eq_none.mpr
    intro f mem yes
    have bad := need f yes
    simp [noLeg f mem] at bad
  rw [h]
#print axioms other_exit_on_full_frame
end X46
