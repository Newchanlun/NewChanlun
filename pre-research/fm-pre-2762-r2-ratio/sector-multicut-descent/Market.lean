import Input
namespace Multi
/-- Keep the 242 synchronous ticks of Xidx world A; only the two named terminal lows are replaced. -/
def quote (w a b : ℚ) : Tape := fun i => if i=180 then a else if i=228 then b else tape w i
def mid (u v : Tape) : Tape := fun i => (u i+v i)/2
def p₁ := quote (7/20) 31 36
def q₁ := quote (3/5) 33 36
end Multi
