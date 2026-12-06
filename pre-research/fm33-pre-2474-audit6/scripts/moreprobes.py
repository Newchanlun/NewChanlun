from pathlib import Path as P
p=P('scripts/Counter.lean');s=p.read_text().split('#eval rows.map')[0]
p.write_text(s+'''example : ¬ ps.IsChain (fun x y => x.stop.pivot = y.start.pivot) := by decide +kernel
example : (parseSegments .main ps 0).items.map Seg.dir = [.down,.up] := by decide +kernel
#eval rows.map fun s => (s.firstPen,s.firstPen + 3 + s.more.length,s.a.dir == .up)
end Seam2474
''')
p=P('scripts/Clock.lean');s=P('scripts/Grid.lean').read_text().split('#eval')[0]
p.write_text(s+'''
def chain := pensOfRat [0,1,0,2,1,2,0,1,0]
def key (n : Nat) := (atTimeMain (chain.take n)).map fun w => (w.1,w.2.2.1)
example : key 6 = some (3,2) ∧ key 8 = some (3,4) := by decide +kernel
end AuditGrid
''')
