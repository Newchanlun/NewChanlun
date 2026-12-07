module
@[expose] public section
private theorem helper (n : Nat) : n = n := rfl
private def hidden := 4
def visible : Fin 2 := ⟨0, by have := helper 1; decide⟩
def visProof (n : Nat) : { x : Nat // x = n } := ⟨n, helper n⟩
def visData := hidden
