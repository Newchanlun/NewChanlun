from pathlib import Path
rows=[tuple(map(int,x.split())) for x in Path('logs/btc-segs.txt').read_text().splitlines()]
assert all((b-a)*d>0 and l<=min(a,b)<=max(a,b)<=h for a,b,l,h,d in rows)
out=Path('formal_math/AuditMarket.lean').open('w')
print('''import ChanExplore.Measure2493.CrossCheck
open Chan.Defs Chan.Defs.Level Chan.Defs.Alt
open Chan.Proofs.CanonicalTower
open ChanExplore.Measure2493 ChanExplore.Measure2493.CrossCheck
def market : List (Seg Nat) := [''',file=out)
print(',\n'.join(f'⟨.{("up" if d>0 else "down")},⟨{l},{h},by decide⟩,⟨{i},{i+1},by decide⟩⟩' for i,(a,b,l,h,d) in enumerate(rows)),']',file=out)
for n,k in [('entry',0),('ex',1)]:
 print(f'def {n} : List Nat := {[v[k] for v in rows]}',file=out)
print('''def observedMarket := Id.run do
  let cuts := walkRow rCarryNine 0 market (market.length+1) [] 0
  let rev := (cuts.zip cuts.tail).filter fun (i,j) =>
     match market[i]?,entry[i]?,ex[j-1]? with
     | some s,some a,some b => if s.dir == .up then b < a else a < b
     | _,_,_ => false
  return (cuts,rev)
#eval observedMarket
#eval show IO Unit from do
  unless observedMarket.1.length == 16 && observedMarket.2.length == 5 do throw <| IO.userError "行情计数不符"''',file=out)
