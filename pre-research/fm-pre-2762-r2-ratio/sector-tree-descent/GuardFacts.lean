import Worlds
open QSC QSC.Markets
namespace SectorTree.Worlds
/-- Frozen executable plan export; replay checks the entire ordered list against its producer. -/
def observedGuards : List (Atom Tick) := [
  .lt 1 0, .lt 0 25, .lt 25 2, .lt 2 49, .lt 49 9,
  .lt 9 24, .lt 24 26, .lt 26 8, .lt 8 48, .lt 48 33,
  .lt 33 10, .lt 10 41, .lt 41 18, .lt 18 16, .lt 16 50,
  .lt 50 4, .lt 4 42, .lt 42 6, .lt 6 34, .lt 34 22,
  .lt 22 57, .lt 57 40, .lt 40 20, .lt 20 5, .lt 5 28,
  .lt 28 46, .lt 46 21, .lt 21 12, .lt 12 30, .lt 30 14,
  .lt 14 44, .lt 44 56, .lt 56 29, .lt 29 45, .lt 45 58,
  .lt 58 13, .lt 13 36, .lt 36 38, .lt 38 52, .lt 52 37,
  .lt 37 97, .lt 97 54, .lt 54 73, .lt 73 72, .lt 72 96,
  .lt 96 65, .lt 65 98, .lt 98 74, .lt 74 53, .lt 53 66,
  .lt 66 89, .lt 81 64, .lt 64 60, .lt 60 90, .lt 90 70,
  .lt 70 80, .lt 80 68, .lt 68 82, .lt 82 106, .lt 106 69,
  .lt 69 62, .lt 62 94, .lt 94 76, .lt 76 92, .lt 92 78,
  .lt 78 100, .lt 100 61, .lt 61 102, .lt 102 93, .lt 93 77,
  .lt 77 86, .lt 86 84, .lt 84 101, .lt 101 108, .lt 108 85,
  .lt 85 110, .lt 110 109, .eq 17 8, .eq 32 4, .eq 88 68,
  .eq 104 68, .eq 105 81, .lt 66 81, .lt 89 64]
set_option maxRecDepth 200000
set_option maxHeartbeats 12000000
theorem twinGuardValues : [World.mixed,.swap].all (fun w => [Stock.a,.b,.c,.d].all
    (fun name => observedGuards.all (Atom.test (feed w name)))) = true := by decide +kernel
end SectorTree.Worlds
def main : IO Unit := do
  let some c := boundary? | throw (IO.userError "冻结分界票未就绪")
  unless c.2.guards == SectorTree.Worlds.observedGuards do throw (IO.userError "84 守卫与冻件不符")
  IO.println s!"冻件实出 {c.2.guards.length} 条背景原子；列表逐项等于内核证明的输入。"
