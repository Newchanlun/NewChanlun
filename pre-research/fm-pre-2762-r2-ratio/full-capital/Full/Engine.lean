import Full.Book
namespace Cap
open X46 Chan.Exec

def capacity : Rat := 2000000

def plans : List Plan := do
  let c ← [100000,7860000,25291805000]
  let mode ← [.fractional,.lotMax 1,.lotMax 100,.lotExact 100]
  let exit ← [.book,.lowerOrBook]
  let act ← [true,false]
  return ⟨mode,exit,act,c⟩

structure System where
  mA : M.State := M.init
  mB : M.State := M.init
  n : Nat := 0
  everA : Bool := false
  everB : Bool := false
  accounts : List (Plan × Book) := plans.map fun p => (p, {cash:=p.initial})

def advance (s : System) (iab : X46.Input) : System × Tick :=
  let a := M.step s.mA iab.a
  let b := M.step s.mB iab.b
  let f := read a
  let g := read b
  let t : Tick := ⟨s.n+1,f,g,(iab.a.lo : Rat),(iab.b.lo : Rat),capacity,
    !s.everA && f.rd.third,!s.everB && g.rd.third⟩
  (⟨a,b,t.n,s.everA || f.rd.third,s.everB || g.rd.third,s.accounts.map fun (p,acc) => (p,step p acc t)⟩,t)

/-- 两个比较账户面对的市场报价为单价 bar，双方共享相同当前和既往信息。
这里只从原对象取两根 bar，容量单独由上面预设，绝不沿用上游固定一股的容量字段。 -/
def execute (h : List X46.Input) := h.foldl (fun s x => (advance s x).1) {}
theorem resumeRun (h k : List X46.Input) :
  execute (h++k) = k.foldl (fun s x => (advance s x).1) (execute h) := by simp [execute]
#print axioms trueRead
#print axioms trueLower
#print axioms resumeRun
end Cap
