from pathlib import Path
s=Path('NEW4/ChanTest/Combo2474Enum.lean').read_text()
x=s.index('structure LenStat')
s=s[:x]+'''abbrev Hit := List Int × Nat × Nat
structure Ends where
  total : Nat := 0
  bad : Nat := 0
  start : Nat := 0
  stop : Nat := 0
  both : Nat := 0
  fstStart : Option Hit := none
  fstStop : Option Hit := none
  fstBoth : Option Hit := none
  deriving Inhabited, Repr

def Ends.merge (a b : Ends) : Ends :=
  ⟨a.total + b.total, a.bad + b.bad, a.start + b.start, a.stop + b.stop, a.both + b.both,
   a.fstStart <|> b.fstStart, a.fstStop <|> b.fstStop, a.fstBoth <|> b.fstBoth⟩

def recordVertices (xs : List Int) (rows : List SegRow) (base : Nat) (counts : Array Ends) : Array Ends := Id.run do
  let mut out := counts
  for ((i, j, k), ix) in rows.zipIdx do
    if k.isNone then continue
    let span := (xs.drop i).take (j+1-i)
    if !(i < j && j < xs.length) then panic! "无效原始跨度"
    let up := xs[i]! < xs[i+1]!
    let a := span.any fun v => if up then v < xs[i]! else xs[i]! < v
    let b := span.any fun v => if up then xs[j]! < v else v < xs[j]!
    let slot := base + (if ix == 0 then 0 else 1)
    let h := out[slot]!
    let w := some (xs,i,j)
    out := out.set! slot ⟨h.total+1, h.bad+(a||b).toNat, h.start+a.toNat, h.stop+b.toNat,
      h.both+(a&&b).toNat, h.fstStart <|> (if a then w else none),
      h.fstStop <|> (if b then w else none), h.fstBoth <|> (if a && b then w else none)⟩
  return out

abbrev Rows := List (Row Int)
abbrev RwHit := List Int × Nat
''' +s[x:]
s=s.replace('structure LenStat where','''structure LenStat where
  corners : Array Ends := Array.replicate 6 {}
  rws : Array Nat := #[0,0,0,0]
  exs : Array (Option RwHit) := Array.replicate 4 none''')
s=s.replace('{ total := a.total + b.total','''{ corners := Array.zipWith Ends.merge a.corners b.corners
    rws := Array.zipWith (· + ·) a.rws b.rws
    exs := Array.zipWith (fun x y => x <|> y) a.exs b.exs
    total := a.total + b.total''')
s=s.replace('(parentConf : List (Row Int))','(parentConf : Array Rows)').replace('LenStat × List (Row Int) := Id.run','LenStat × Array Rows := Id.run')
s=s.replace('!isPrefixList parentConf confC','!isPrefixList parentConf[0]! confC').replace('projRows parentConf,','projRows parentConf[0]!,')
s=s.replace('  return (\u0073t\', confC)', '''  let confs := #[confC,confirmedRows r1,confirmedRows r2,confirmedRows r3]
  let cs := recordVertices xs sc 0 st'.corners
  let cs := recordVertices xs (FM33.Table2474.runC1 ps 0) 2 cs
  let cs := recordVertices xs (FM33.Table2474.runC8b ps 0) 4 cs
  let mut cnt := st'.rws
  let mut ex := st'.exs
  for i in [:4] do
    if !isPrefixList parentConf[i]! confs[i]! then
      cnt := cnt.set! i (cnt[i]!+1)
      ex := ex.set! i (ex[i]! <|> some (xs, xs.length-2))
  return ({st' with corners := cs, rws := cnt, exs := ex}, confs)''')
s=s.replace('Int.ofNat y] [] st1', 'Int.ofNat y] (Array.replicate 4 []) st1')
a=s.index('      let mut rewritten := false'); b=s.index('      let psArr',a)
s=s[:a]+'''      let ds := #[traceB81 (P := Int), traceD1, traceD2, traceD3]
      let full := ds.map fun tr => confirmedRows (tr ps 0)
      let mut rw := stN.rws
      let mut ex := stN.exs
      for j in [:4] do
        let mut bad := false
        for k in [1 : ps.length] do
          let old := confirmedRows (ds[j]! (ps.take k) 0)
          if !isPrefixList old full[j]! then
            if !bad then rw := rw.set! j (rw[j]!+1)
            bad := true
            ex := ex.set! j (ex[j]! <|> some (xs,k))
      stN := {stN with total := stN.total+1, rws := rw, exs := ex, rewrites := rw[0]!}
'''+s[b:]
s=s.replace('    IO.println s!"[n={n}]','''    IO.println s!"长度 {n} 改写 {repr b.rws} 见证 {repr b.exs}"
    for i in [:6] do
      IO.println s!"端点 {n} {i}: {repr b.corners[i]!}"
    IO.println s!"[n={n}]''')
s=s.replace('    IO.println s!"[RND n={n}]','''    IO.println s!"长样本 {n} 改写 {repr stN.rws} 见证 {repr stN.exs}"
    IO.println s!"[RND n={n}]''')
s=s.replace('  showExt "Confirmed" grand.confExt','''  IO.println s!"改写合计 {repr grand.rws} 见证 {repr grand.exs}"
  for i in [:6] do
    IO.println s!"端点合计 {i}: {repr grand.corners[i]!}"
  showExt "Confirmed" grand.confExt''')
s=s.replace('  runRandomSamples 2500 8 11 18','  if maxN == 10 then runRandomSamples 2500 8 11 18')
Path('drafts/Enum.lean').write_text(s)
