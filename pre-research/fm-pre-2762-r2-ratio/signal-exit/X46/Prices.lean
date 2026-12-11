import X46.Reader
namespace X46
open Chan.Defs.Order R2.TopCase
def reflect (m : Int) (h : H) : H := h.map fun b => ⟨m-b.hi,m-b.lo,by have := b.ordered; omega⟩
def series (m : Int) (lag : Nat) : H :=
  let v := reflect m big
  List.replicate lag (v.headD ⟨1,1,le_rfl⟩) ++ v
def a := series 30000 0
def b := series 24000 180
end X46
