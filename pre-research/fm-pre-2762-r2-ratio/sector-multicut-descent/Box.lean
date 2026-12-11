import Market
namespace Multi
def boxTape (a b : ℚ) := quote (1/2) a b
def grid : List ℚ := [32-2/16,32-1/16,32,32+1/16,32+2/16]
def baseHigh := boxTape (32+1/16) (32+1/16)
def baseLow := boxTape (32-1/16) (32+2/16)
def cls (a b : ℚ) : Bool := decide (32<a ∧ 32<b)
def template (a b : ℚ) := if cls a b then sig baseHigh else sig baseLow
def testGrid := grid.all fun a => grid.all fun b => sig (boxTape a b) == template a b
end Multi
