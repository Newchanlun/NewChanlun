module

namespace ChanLabTools.DropSamplesRemoved

theorem A : 0 = 0 := rfl

theorem B : 0 = 0 := A

theorem C : 0 = 0 := B

theorem D (h : True) : 0 = 0 ∧ True := ⟨A, h⟩

end ChanLabTools.DropSamplesRemoved
