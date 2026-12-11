import SectorIndex.Fixed
import SectorIndex.Counter
import SectorIndex.Raw
import SectorIndex.Windows
namespace R2.SectorIndex
open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Level ChanLab.Tower ChanLab.Signal
-- 同价不准静默删段：P0a 的 segsOfPts 保留向下平段及同一来源。
example : (poly tiedRef).map (fun s => (s.dir,s.source.first,s.source.last)) =
    [(.down,0,1),(.up,1,2)] ∧
    (poly (basket unit tiedMarket)).map (fun s => (s.dir,s.source.first,s.source.last)) =
    [(.down,0,1),(.up,1,2)] := by decide +kernel

#print axioms universal
#print axioms allMembers
#print axioms fixed
#print axioms normalized
#print axioms commonOrder
#print axioms structures
#print axioms towers
#print axioms sharedSegmentBase
#print axioms rawRead
#print axioms windowOrder
#print axioms windowCuts
#print axioms fixedMayWork
#print axioms notAll
#print axioms tiesMatter
#print axioms strictNeedsOne
#print axioms partsFlatten
#print axioms fullIso
#print axioms readTwo
#print axioms rawPositive
#print axioms rawResults
end R2.SectorIndex
