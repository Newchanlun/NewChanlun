
import ChanTest.Fm2555StructureWitnesses
import ChanTest.Fm2555OscReachabilityWitnesses
import ChanTest.Fm2555TrendReachabilityWitnesses
import ChanTest.Fm2555CasesWitnesses
import ChanTest.Fm2555CouplingWitnesses
import ChanTest.Fm2555MatrixAndExtraWitnesses
import ChanTest.Fm2555BridgeFramesWitnesses
import ChanTest.Fm2555JoinedFrameWitnesses

open Chan.Defs.Center Chan.Proofs.DirectionReadersDefs
open ChanTest.Fm2555StructureWitnesses ChanTest.Fm2555OscReachabilityWitnesses
open ChanTest.Fm2555TrendReachabilityWitnesses ChanTest.Fm2555CasesWitnesses
open ChanTest.Fm2555CouplingWitnesses ChanTest.Fm2555MatrixAndExtraWitnesses

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

example : (odd5OppStage.2.items[0]?.map (fun s => (s.entry, s.exit))) = some (20, 18) := by decide
example : (xs054_d1[3]?.map (fun s => (s.entry, s.exit))) = some (165, 148) := by decide
example : seeded37DecT.steps[3]?.map (fun s => s.entry) = some 1276 ∧
          seeded37DecT.steps[4]?.map (fun s => s.exit) = some 1300 := by decide +kernel
example : base033_d1.items.length = 28 := by decide
example : baseCB.items.length = 11 := by decide
example : baseOscBlock.items.length = 18 ∧ baseOscConfirm.items.length = 18 := by decide
example : baseOscNext23.items.length = 23 := by decide
example : seeded37Base.items.length = 37 := by decide
example : hPol.length = 56 := by decide
-- Verify 49-seg centers & connectors
example : dConnOpenOnly.ledger.centers.map (fun z => (z.start, z.stop)) = [(0, 4), (6, 9)] := by decide +kernel
-- Verify 33-seg centers
example : dFP33_def.ledger.centers.map (fun z => (z.start, z.stop)) = [(0, 3), (5, 8)] := by decide +kernel
