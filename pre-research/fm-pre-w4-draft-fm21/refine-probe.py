from pathlib import Path
p = Path(__file__).with_name('Probe.lean')
s = p.read_text()
s = s.replace('    for i in List.range s.items.length do\n      let here := r.ends k s.items [] i\n      for j in List.range i do\n        if !here.isEmpty && (r.ends k s.items [] j).isEmpty then', '''    let present := (List.range s.items.length).map (fun i => !(r.ends k s.items [] i).isEmpty)
    for (here,i) in present.zipIdx do
      for (earlier,j) in (present.take i).zipIdx do
        if here && !earlier then''')
s = s.replace('  let configs :', '  let configs :')
s = s.replace('     ("NoCap",noCapRule,fun _ => noCapRule)]', '''     ("SameLevel 0 NoCap",sameLevelRule 0 noCapRule,fun k => if k == 0 then sameLevelRule 0 noCapRule else silentRule),
     ("NoCap",noCapRule,fun _ => noCapRule)]''')
s = s.replace('    [("CarryNine', '    [("CarryNine')
s = s.replace('let special := [[0,4,2,5,3,6,5,7,5], List.range 29 |>.map (· % 2),\n                 List.range 83 |>.map (· % 2)]', '''let special := [[0,4,2,5,3,6,5,7,5], List.range 29 |>.map (· % 2)]''')
s = s.replace('List.range 250','List.range 35')
s = s.replace('IO.println', 'IO.eprintln')
s = s.replace('    let mut a : Count := {}', '''    let mut quick : Count := {}
    for p in special do quick ← inspect r shift (prices p) p quick
    IO.eprintln s!"固定样本 {name}: {repr quick}"
    let mut a : Count := {}''')
s = s.replace('    for p in special do c ← inspect r shift (prices p) p c\n', '')
s = s.replace('    IO.eprintln s!"长桥接样本', '''    if name == "CarryNine 默认" then
      let p := (List.range 82).map (· % 2)
      c ← inspect r shift (prices p) p c
    IO.eprintln s!"长桥接样本''')
p.write_text(s)
