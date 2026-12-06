from pathlib import Path
price=[list(map(int,s.split())) for s in Path('data/btc-segs.txt').read_text().splitlines()]
t='''import Chan.Defs.Level.Canonical
import Chan.Defs.Level.CarryNine
namespace AuditSmallMarket
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Level
set_option maxRecDepth 200000
set_option maxHeartbeats 40000000
def xs : List (Seg Nat) := ['''
t+=',\n'.join(f'⟨.{("up" if d==1 else "down")},⟨{lo},{hi},by decide⟩,⟨{4*i},{4*i+3},by decide⟩,{en},{ex}⟩' for i,(en,ex,lo,hi,d) in enumerate(price))+']\n'
t+='def altBTC : AltSeq Nat := ⟨xs, by decide +kernel⟩\n'
b=Path('research/Dual2493/PartB1DivFrame.lean').read_text()
t+=b[b.index('def mkTwoRowTower'):b.index('/-! ### 独审见证 A6')].replace('.dualTrack','.firstSegment')
b=Path('research/Dual2493/PartB1MarketWitness.lean').read_text()
t+=b[b.index('def c0BTC :'):b.index('def c0BTCQ :')].replace('[0, 87]', '[0, 79, 103]').replace('.dualTrack','.firstSegment')
t+='''theorem priceRead_not_opening_direction :
 ValidDecomp towerBTC = true ∧ IsLocalCanonical towerBTC = true ∧
 (towerBTC.stages?.bind (fun q => q.1[1]?.bind (fun row =>
  row.1.items[0]?.map (fun s => (s.dir,s.priceDir,s.entry,s.exit))))) = some (.up,.down,110,107) := by
 decide +kernel
#print axioms priceRead_not_opening_direction
end AuditSmallMarket
'''
Path('small/AuditSmallMarket.lean').write_text(t)
