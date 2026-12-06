import Chan.Defs.Base.Instance
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
private def sig (p : Pen Int) : Nat × Nat × Int × Int × Nat × Nat := (p.start.pivot.first, p.stop.pivot.first, p.start.pivot.extreme, p.stop.pivot.extreme, p.start.pivot.extremeAt, p.stop.pivot.extremeAt)
private def input0 : List (Bar Int) := [⟨1, 1, by decide⟩, ⟨0, 0, by decide⟩, ⟨0, 0, by decide⟩, ⟨0, 0, by decide⟩, ⟨0, 0, by decide⟩, ⟨0, 0, by decide⟩, ⟨0, 0, by decide⟩, ⟨1, 1, by decide⟩, ⟨2, 2, by decide⟩, ⟨3, 3, by decide⟩, ⟨4, 4, by decide⟩, ⟨5, 5, by decide⟩, ⟨4, 4, by decide⟩, ⟨3, 3, by decide⟩, ⟨2, 2, by decide⟩, ⟨1, 1, by decide⟩, ⟨0, 0, by decide⟩, ⟨1, 1, by decide⟩, ⟨2, 2, by decide⟩, ⟨3, 3, by decide⟩, ⟨4, 4, by decide⟩, ⟨5, 5, by decide⟩, ⟨4, 4, by decide⟩]
example : (parsePens oldPenRule (klineNormalize ⟨.up⟩ input0) .preferEarlier).map sig = [(0, 5, 0, 5, 1, 11), (5, 10, 5, 0, 11, 16), (10, 15, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens oldPenRule (klineNormalize ⟨.up⟩ input0) .preferLater).map sig = [(0, 5, 0, 5, 1, 11), (5, 10, 5, 0, 11, 16), (10, 15, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens newPenRule (klineNormalize ⟨.up⟩ input0) .preferEarlier).map sig = [(0, 5, 0, 5, 1, 11), (5, 10, 5, 0, 11, 16), (10, 15, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens newPenRule (klineNormalize ⟨.up⟩ input0) .preferLater).map sig = [(0, 5, 0, 5, 1, 11), (5, 10, 5, 0, 11, 16), (10, 15, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens sixBarPenRule (klineNormalize ⟨.up⟩ input0) .preferEarlier).map sig = [(0, 5, 0, 5, 1, 11), (5, 10, 5, 0, 11, 16), (10, 15, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens sixBarPenRule (klineNormalize ⟨.up⟩ input0) .preferLater).map sig = [(0, 5, 0, 5, 1, 11), (5, 10, 5, 0, 11, 16), (10, 15, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens (disjointFractalPenRule newPenRule) (klineNormalize ⟨.up⟩ input0) .preferEarlier).map sig = [(0, 5, 0, 5, 1, 11), (5, 10, 5, 0, 11, 16), (10, 15, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens (disjointFractalPenRule newPenRule) (klineNormalize ⟨.up⟩ input0) .preferLater).map sig = [(0, 5, 0, 5, 1, 11), (5, 10, 5, 0, 11, 16), (10, 15, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (klineNormalize ⟨.up⟩ input0) .preferEarlier).map sig = [(0, 5, 0, 5, 1, 11), (5, 10, 5, 0, 11, 16), (10, 15, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (klineNormalize ⟨.up⟩ input0) .preferLater).map sig = [(0, 5, 0, 5, 1, 11), (5, 10, 5, 0, 11, 16), (10, 15, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens oldPenRule (klineNormalize ⟨.down⟩ input0) .preferEarlier).map sig = [(0, 5, 0, 5, 1, 11), (5, 10, 5, 0, 11, 16), (10, 15, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens oldPenRule (klineNormalize ⟨.down⟩ input0) .preferLater).map sig = [(0, 5, 0, 5, 1, 11), (5, 10, 5, 0, 11, 16), (10, 15, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens newPenRule (klineNormalize ⟨.down⟩ input0) .preferEarlier).map sig = [(0, 5, 0, 5, 1, 11), (5, 10, 5, 0, 11, 16), (10, 15, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens newPenRule (klineNormalize ⟨.down⟩ input0) .preferLater).map sig = [(0, 5, 0, 5, 1, 11), (5, 10, 5, 0, 11, 16), (10, 15, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens sixBarPenRule (klineNormalize ⟨.down⟩ input0) .preferEarlier).map sig = [(0, 5, 0, 5, 1, 11), (5, 10, 5, 0, 11, 16), (10, 15, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens sixBarPenRule (klineNormalize ⟨.down⟩ input0) .preferLater).map sig = [(0, 5, 0, 5, 1, 11), (5, 10, 5, 0, 11, 16), (10, 15, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens (disjointFractalPenRule newPenRule) (klineNormalize ⟨.down⟩ input0) .preferEarlier).map sig = [(0, 5, 0, 5, 1, 11), (5, 10, 5, 0, 11, 16), (10, 15, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens (disjointFractalPenRule newPenRule) (klineNormalize ⟨.down⟩ input0) .preferLater).map sig = [(0, 5, 0, 5, 1, 11), (5, 10, 5, 0, 11, 16), (10, 15, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (klineNormalize ⟨.down⟩ input0) .preferEarlier).map sig = [(0, 5, 0, 5, 1, 11), (5, 10, 5, 0, 11, 16), (10, 15, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (klineNormalize ⟨.down⟩ input0) .preferLater).map sig = [(0, 5, 0, 5, 1, 11), (5, 10, 5, 0, 11, 16), (10, 15, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens oldPenRule (input0.mapIdx fun i b => MergedBar.singleton b i) .preferEarlier).map sig = [(10, 15, 5, 0, 11, 16), (15, 20, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens oldPenRule (input0.mapIdx fun i b => MergedBar.singleton b i) .preferLater).map sig = [(10, 15, 5, 0, 11, 16), (15, 20, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens newPenRule (input0.mapIdx fun i b => MergedBar.singleton b i) .preferEarlier).map sig = [(10, 15, 5, 0, 11, 16), (15, 20, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens newPenRule (input0.mapIdx fun i b => MergedBar.singleton b i) .preferLater).map sig = [(10, 15, 5, 0, 11, 16), (15, 20, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens sixBarPenRule (input0.mapIdx fun i b => MergedBar.singleton b i) .preferEarlier).map sig = [(10, 15, 5, 0, 11, 16), (15, 20, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens sixBarPenRule (input0.mapIdx fun i b => MergedBar.singleton b i) .preferLater).map sig = [(10, 15, 5, 0, 11, 16), (15, 20, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens (disjointFractalPenRule newPenRule) (input0.mapIdx fun i b => MergedBar.singleton b i) .preferEarlier).map sig = [(10, 15, 5, 0, 11, 16), (15, 20, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens (disjointFractalPenRule newPenRule) (input0.mapIdx fun i b => MergedBar.singleton b i) .preferLater).map sig = [(10, 15, 5, 0, 11, 16), (15, 20, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (input0.mapIdx fun i b => MergedBar.singleton b i) .preferEarlier).map sig = [(10, 15, 5, 0, 11, 16), (15, 20, 0, 5, 16, 21)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (input0.mapIdx fun i b => MergedBar.singleton b i) .preferLater).map sig = [(10, 15, 5, 0, 11, 16), (15, 20, 0, 5, 16, 21)] := by decide +kernel
private def input1 : List (Bar Int) := [⟨2, 6, by decide⟩, ⟨3, 5, by decide⟩, ⟨0, 0, by decide⟩, ⟨6, 7, by decide⟩, ⟨(-4), (-1), by decide⟩, ⟨(-4), (-2), by decide⟩, ⟨3, 4, by decide⟩, ⟨7, 11, by decide⟩, ⟨5, 8, by decide⟩, ⟨6, 9, by decide⟩, ⟨(-3), (-3), by decide⟩, ⟨6, 10, by decide⟩, ⟨(-4), (-4), by decide⟩, ⟨1, 1, by decide⟩, ⟨(-3), 0, by decide⟩, ⟨0, 0, by decide⟩, ⟨4, 8, by decide⟩, ⟨1, 3, by decide⟩, ⟨(-2), 2, by decide⟩, ⟨6, 8, by decide⟩, ⟨5, 8, by decide⟩, ⟨(-2), 1, by decide⟩, ⟨6, 8, by decide⟩, ⟨5, 8, by decide⟩, ⟨6, 6, by decide⟩, ⟨1, 2, by decide⟩, ⟨1, 3, by decide⟩, ⟨5, 6, by decide⟩]
example : (parsePens oldPenRule (klineNormalize ⟨.up⟩ input1) .preferEarlier).map sig = [(4, 9, 11, -4, 7, 12), (9, 15, -4, 8, 12, 19)] := by decide +kernel
example : (parsePens oldPenRule (klineNormalize ⟨.up⟩ input1) .preferLater).map sig = [(4, 9, 11, -4, 7, 12), (9, 17, -4, 8, 12, 22)] := by decide +kernel
example : (parsePens newPenRule (klineNormalize ⟨.up⟩ input1) .preferEarlier).map sig = [(4, 9, 11, -4, 7, 12), (9, 12, -4, 8, 12, 16), (12, 16, 8, -2, 16, 21)] := by decide +kernel
example : (parsePens newPenRule (klineNormalize ⟨.up⟩ input1) .preferLater).map sig = [(4, 9, 11, -4, 7, 12), (9, 12, -4, 8, 12, 16), (12, 16, 8, -2, 16, 21)] := by decide +kernel
example : (parsePens sixBarPenRule (klineNormalize ⟨.up⟩ input1) .preferEarlier).map sig = [(4, 9, 11, -4, 7, 12), (9, 15, -4, 8, 12, 19)] := by decide +kernel
example : (parsePens sixBarPenRule (klineNormalize ⟨.up⟩ input1) .preferLater).map sig = [(4, 9, 11, -4, 7, 12), (9, 17, -4, 8, 12, 22)] := by decide +kernel
example : (parsePens oldPenRule (klineNormalize ⟨.down⟩ input1) .preferEarlier).map sig = [(4, 9, 11, -4, 7, 12), (9, 15, -4, 8, 12, 19)] := by decide +kernel
example : (parsePens oldPenRule (klineNormalize ⟨.down⟩ input1) .preferLater).map sig = [(4, 9, 11, -4, 7, 12), (9, 17, -4, 8, 12, 22)] := by decide +kernel
example : (parsePens newPenRule (klineNormalize ⟨.down⟩ input1) .preferEarlier).map sig = [(4, 9, 11, -4, 7, 12), (9, 12, -4, 8, 12, 16), (12, 16, 8, -2, 16, 21)] := by decide +kernel
example : (parsePens newPenRule (klineNormalize ⟨.down⟩ input1) .preferLater).map sig = [(4, 9, 11, -4, 7, 12), (9, 12, -4, 8, 12, 16), (12, 16, 8, -2, 16, 21)] := by decide +kernel
example : (parsePens sixBarPenRule (klineNormalize ⟨.down⟩ input1) .preferEarlier).map sig = [(4, 9, 11, -4, 7, 12), (9, 15, -4, 8, 12, 19)] := by decide +kernel
example : (parsePens sixBarPenRule (klineNormalize ⟨.down⟩ input1) .preferLater).map sig = [(4, 9, 11, -4, 7, 12), (9, 17, -4, 8, 12, 22)] := by decide +kernel
example : (parsePens oldPenRule (input1.mapIdx fun i b => MergedBar.singleton b i) .preferEarlier).map sig = [(6, 11, 11, -4, 7, 12), (11, 15, -4, 8, 12, 16), (15, 20, 8, -2, 16, 21)] := by decide +kernel
example : (parsePens oldPenRule (input1.mapIdx fun i b => MergedBar.singleton b i) .preferLater).map sig = [(6, 11, 11, -4, 7, 12), (11, 15, -4, 8, 12, 16), (15, 20, 8, -2, 16, 21)] := by decide +kernel
example : (parsePens newPenRule (input1.mapIdx fun i b => MergedBar.singleton b i) .preferEarlier).map sig = [(6, 11, 11, -4, 7, 12), (11, 15, -4, 8, 12, 16), (15, 20, 8, -2, 16, 21)] := by decide +kernel
example : (parsePens newPenRule (input1.mapIdx fun i b => MergedBar.singleton b i) .preferLater).map sig = [(6, 11, 11, -4, 7, 12), (11, 15, -4, 8, 12, 16), (15, 20, 8, -2, 16, 21)] := by decide +kernel
private def input2 : List (Bar Int) := [⟨0, 3, by decide⟩, ⟨(-2), 0, by decide⟩, ⟨3, 4, by decide⟩, ⟨5, 9, by decide⟩, ⟨0, 2, by decide⟩, ⟨7, 8, by decide⟩, ⟨1, 1, by decide⟩, ⟨7, 10, by decide⟩, ⟨(-3), (-2), by decide⟩, ⟨5, 5, by decide⟩, ⟨(-2), (-2), by decide⟩, ⟨4, 6, by decide⟩, ⟨3, 5, by decide⟩, ⟨7, 8, by decide⟩, ⟨0, 0, by decide⟩, ⟨5, 8, by decide⟩, ⟨2, 4, by decide⟩, ⟨2, 3, by decide⟩, ⟨2, 3, by decide⟩, ⟨(-2), 0, by decide⟩, ⟨(-4), (-3), by decide⟩, ⟨(-2), 1, by decide⟩, ⟨0, 2, by decide⟩, ⟨(-1), 3, by decide⟩, ⟨(-3), (-2), by decide⟩, ⟨4, 6, by decide⟩, ⟨7, 8, by decide⟩]
example : (parsePens sixBarPenRule (input2.mapIdx fun i b => MergedBar.singleton b i) .preferEarlier).map sig = [(7, 12, -3, 8, 8, 13), (12, 19, 8, -4, 13, 20)] := by decide +kernel
example : (parsePens sixBarPenRule (input2.mapIdx fun i b => MergedBar.singleton b i) .preferLater).map sig = [(7, 14, -3, 8, 8, 15), (14, 19, 8, -4, 15, 20)] := by decide +kernel
private def input3 : List (Bar Int) := [⟨5, 5, by decide⟩, ⟨6, 10, by decide⟩, ⟨7, 8, by decide⟩, ⟨6, 7, by decide⟩, ⟨(-2), 2, by decide⟩, ⟨7, 11, by decide⟩, ⟨(-1), 2, by decide⟩, ⟨7, 10, by decide⟩, ⟨0, 0, by decide⟩, ⟨(-4), (-4), by decide⟩, ⟨4, 8, by decide⟩, ⟨1, 4, by decide⟩, ⟨4, 5, by decide⟩, ⟨5, 9, by decide⟩, ⟨0, 1, by decide⟩, ⟨(-4), (-2), by decide⟩, ⟨4, 6, by decide⟩, ⟨4, 6, by decide⟩, ⟨(-2), (-2), by decide⟩, ⟨1, 3, by decide⟩, ⟨6, 6, by decide⟩]
example : (parsePens (disjointFractalPenRule newPenRule) (klineNormalize ⟨.up⟩ input3) .preferEarlier).map sig = [(3, 7, 11, -4, 5, 9), (7, 11, -4, 9, 9, 13)] := by decide +kernel
example : (parsePens (disjointFractalPenRule newPenRule) (klineNormalize ⟨.up⟩ input3) .preferLater).map sig = [(3, 7, 11, -4, 5, 9), (7, 11, -4, 9, 9, 13)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (klineNormalize ⟨.up⟩ input3) .preferEarlier).map sig = [(3, 7, 11, -4, 5, 9), (7, 11, -4, 9, 9, 13)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (klineNormalize ⟨.up⟩ input3) .preferLater).map sig = [(3, 7, 11, -4, 5, 9), (7, 11, -4, 9, 9, 13)] := by decide +kernel
example : (parsePens (disjointFractalPenRule newPenRule) (klineNormalize ⟨.down⟩ input3) .preferEarlier).map sig = [(3, 7, 11, -4, 5, 9), (7, 11, -4, 9, 9, 13)] := by decide +kernel
example : (parsePens (disjointFractalPenRule newPenRule) (klineNormalize ⟨.down⟩ input3) .preferLater).map sig = [(3, 7, 11, -4, 5, 9), (7, 11, -4, 9, 9, 13)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (klineNormalize ⟨.down⟩ input3) .preferEarlier).map sig = [(3, 7, 11, -4, 5, 9), (7, 11, -4, 9, 9, 13)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (klineNormalize ⟨.down⟩ input3) .preferLater).map sig = [(3, 7, 11, -4, 5, 9), (7, 11, -4, 9, 9, 13)] := by decide +kernel
example : (parsePens (disjointFractalPenRule newPenRule) (input3.mapIdx fun i b => MergedBar.singleton b i) .preferEarlier).map sig = [(4, 8, 11, -4, 5, 9), (8, 12, -4, 9, 9, 13)] := by decide +kernel
example : (parsePens (disjointFractalPenRule newPenRule) (input3.mapIdx fun i b => MergedBar.singleton b i) .preferLater).map sig = [(4, 8, 11, -4, 5, 9), (8, 12, -4, 9, 9, 13)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (input3.mapIdx fun i b => MergedBar.singleton b i) .preferEarlier).map sig = [(4, 8, 11, -4, 5, 9), (8, 12, -4, 9, 9, 13)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (input3.mapIdx fun i b => MergedBar.singleton b i) .preferLater).map sig = [(4, 8, 11, -4, 5, 9), (8, 12, -4, 9, 9, 13)] := by decide +kernel
private def input4 : List (Bar Int) := [⟨1, 1, by decide⟩, ⟨0, 0, by decide⟩, ⟨1, 1, by decide⟩, ⟨2, 2, by decide⟩, ⟨3, 3, by decide⟩, ⟨4, 4, by decide⟩, ⟨3, 3, by decide⟩]
example : (parsePens oldPenRule (klineNormalize ⟨.up⟩ input4) .preferEarlier).map sig = [(0, 4, 0, 4, 1, 5)] := by decide +kernel
example : (parsePens oldPenRule (klineNormalize ⟨.up⟩ input4) .preferLater).map sig = [(0, 4, 0, 4, 1, 5)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (klineNormalize ⟨.up⟩ input4) .preferEarlier).map sig = [(0, 4, 0, 4, 1, 5)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (klineNormalize ⟨.up⟩ input4) .preferLater).map sig = [(0, 4, 0, 4, 1, 5)] := by decide +kernel
example : (parsePens oldPenRule (klineNormalize ⟨.down⟩ input4) .preferEarlier).map sig = [(0, 4, 0, 4, 1, 5)] := by decide +kernel
example : (parsePens oldPenRule (klineNormalize ⟨.down⟩ input4) .preferLater).map sig = [(0, 4, 0, 4, 1, 5)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (klineNormalize ⟨.down⟩ input4) .preferEarlier).map sig = [(0, 4, 0, 4, 1, 5)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (klineNormalize ⟨.down⟩ input4) .preferLater).map sig = [(0, 4, 0, 4, 1, 5)] := by decide +kernel
private def input5 : List (Bar Int) := [⟨1, 1, by decide⟩, ⟨0, 0, by decide⟩, ⟨1, 1, by decide⟩, ⟨2, 2, by decide⟩, ⟨3, 3, by decide⟩, ⟨4, 4, by decide⟩, ⟨3, 3, by decide⟩, ⟨5, 5, by decide⟩, ⟨4, 4, by decide⟩]
example : (parsePens oldPenRule (klineNormalize ⟨.up⟩ input5) .preferEarlier).map sig = [(0, 6, 0, 5, 1, 7)] := by decide +kernel
example : (parsePens oldPenRule (klineNormalize ⟨.up⟩ input5) .preferLater).map sig = [(0, 6, 0, 5, 1, 7)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (klineNormalize ⟨.up⟩ input5) .preferEarlier).map sig = [(0, 6, 0, 5, 1, 7)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (klineNormalize ⟨.up⟩ input5) .preferLater).map sig = [(0, 6, 0, 5, 1, 7)] := by decide +kernel
example : (parsePens oldPenRule (klineNormalize ⟨.down⟩ input5) .preferEarlier).map sig = [(0, 6, 0, 5, 1, 7)] := by decide +kernel
example : (parsePens oldPenRule (klineNormalize ⟨.down⟩ input5) .preferLater).map sig = [(0, 6, 0, 5, 1, 7)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (klineNormalize ⟨.down⟩ input5) .preferEarlier).map sig = [(0, 6, 0, 5, 1, 7)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (klineNormalize ⟨.down⟩ input5) .preferLater).map sig = [(0, 6, 0, 5, 1, 7)] := by decide +kernel
private def input6 : List (Bar Int) := [⟨1, 1, by decide⟩, ⟨0, 0, by decide⟩, ⟨1, 1, by decide⟩, ⟨2, 2, by decide⟩, ⟨3, 3, by decide⟩, ⟨4, 4, by decide⟩, ⟨3, 3, by decide⟩, ⟨4, 4, by decide⟩, ⟨3, 3, by decide⟩]
example : (parsePens oldPenRule (klineNormalize ⟨.up⟩ input6) .preferEarlier).map sig = [(0, 4, 0, 4, 1, 5)] := by decide +kernel
example : (parsePens oldPenRule (klineNormalize ⟨.up⟩ input6) .preferLater).map sig = [(0, 6, 0, 4, 1, 7)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (klineNormalize ⟨.up⟩ input6) .preferEarlier).map sig = [(0, 4, 0, 4, 1, 5)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (klineNormalize ⟨.up⟩ input6) .preferLater).map sig = [(0, 6, 0, 4, 1, 7)] := by decide +kernel
example : (parsePens oldPenRule (klineNormalize ⟨.down⟩ input6) .preferEarlier).map sig = [(0, 4, 0, 4, 1, 5)] := by decide +kernel
example : (parsePens oldPenRule (klineNormalize ⟨.down⟩ input6) .preferLater).map sig = [(0, 6, 0, 4, 1, 7)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (klineNormalize ⟨.down⟩ input6) .preferEarlier).map sig = [(0, 4, 0, 4, 1, 5)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (klineNormalize ⟨.down⟩ input6) .preferLater).map sig = [(0, 6, 0, 4, 1, 7)] := by decide +kernel
private def input7 : List (Bar Int) := [⟨5, 5, by decide⟩, ⟨4, 4, by decide⟩, ⟨3, 3, by decide⟩, ⟨2, 2, by decide⟩, ⟨1, 1, by decide⟩, ⟨0, 0, by decide⟩, ⟨1, 1, by decide⟩, ⟨2, 2, by decide⟩, ⟨3, 3, by decide⟩, ⟨4, 4, by decide⟩, ⟨5, 5, by decide⟩, ⟨4, 4, by decide⟩, ⟨3, 3, by decide⟩, ⟨2, 2, by decide⟩, ⟨1, 1, by decide⟩, ⟨0, 0, by decide⟩, ⟨1, 1, by decide⟩]
example : (parsePens oldPenRule (klineNormalize ⟨.up⟩ input7) .preferEarlier).map sig = [(4, 9, 0, 5, 5, 10), (9, 14, 5, 0, 10, 15)] := by decide +kernel
example : (parsePens oldPenRule (klineNormalize ⟨.up⟩ input7) .preferLater).map sig = [(4, 9, 0, 5, 5, 10), (9, 14, 5, 0, 10, 15)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (klineNormalize ⟨.up⟩ input7) .preferEarlier).map sig = [(4, 9, 0, 5, 5, 10), (9, 14, 5, 0, 10, 15)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (klineNormalize ⟨.up⟩ input7) .preferLater).map sig = [(4, 9, 0, 5, 5, 10), (9, 14, 5, 0, 10, 15)] := by decide +kernel
example : (parsePens oldPenRule (klineNormalize ⟨.down⟩ input7) .preferEarlier).map sig = [(4, 9, 0, 5, 5, 10), (9, 14, 5, 0, 10, 15)] := by decide +kernel
example : (parsePens oldPenRule (klineNormalize ⟨.down⟩ input7) .preferLater).map sig = [(4, 9, 0, 5, 5, 10), (9, 14, 5, 0, 10, 15)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (klineNormalize ⟨.down⟩ input7) .preferEarlier).map sig = [(4, 9, 0, 5, 5, 10), (9, 14, 5, 0, 10, 15)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (klineNormalize ⟨.down⟩ input7) .preferLater).map sig = [(4, 9, 0, 5, 5, 10), (9, 14, 5, 0, 10, 15)] := by decide +kernel
private def input8 : List (Bar Int) := [⟨2, 4, by decide⟩, ⟨3, 3, by decide⟩, ⟨1, 1, by decide⟩, ⟨2, 2, by decide⟩, ⟨3, 3, by decide⟩, ⟨4, 4, by decide⟩, ⟨5, 5, by decide⟩, ⟨4, 4, by decide⟩]
example : (parsePens oldPenRule (klineNormalize ⟨.up⟩ input8) .preferEarlier).map sig = [(0, 4, 1, 5, 2, 6)] := by decide +kernel
example : (parsePens oldPenRule (klineNormalize ⟨.up⟩ input8) .preferLater).map sig = [(0, 4, 1, 5, 2, 6)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (klineNormalize ⟨.up⟩ input8) .preferEarlier).map sig = [(0, 4, 1, 5, 2, 6)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (klineNormalize ⟨.up⟩ input8) .preferLater).map sig = [(0, 4, 1, 5, 2, 6)] := by decide +kernel
example : (parsePens oldPenRule (klineNormalize ⟨.down⟩ input8) .preferEarlier).map sig = [(0, 4, 1, 5, 2, 6)] := by decide +kernel
example : (parsePens oldPenRule (klineNormalize ⟨.down⟩ input8) .preferLater).map sig = [(0, 4, 1, 5, 2, 6)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (klineNormalize ⟨.down⟩ input8) .preferEarlier).map sig = [(0, 4, 1, 5, 2, 6)] := by decide +kernel
example : (parsePens (disjointFractalPenRule oldPenRule) (klineNormalize ⟨.down⟩ input8) .preferLater).map sig = [(0, 4, 1, 5, 2, 6)] := by decide +kernel
#eval IO.println "内核对拍通过：100 组全笔位置与极值"
