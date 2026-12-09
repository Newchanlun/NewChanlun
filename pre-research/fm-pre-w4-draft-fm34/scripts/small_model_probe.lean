import Chan.Defs.Base.Instance
import Chan.Defs.Alt.Zigzag
import Chan.Defs.Level.CarryNine
import Chan.Defs.Level.CleanSplit
import Chan.Proxy.Macd

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level Chan.Defs.Path Chan.Proxy

def allBars (n : Nat) : List (Bar Int) :=
  (List.range n).flatMap fun lo =>
    (List.range (n - lo)).map fun d =>
      let hi := lo + d
      ⟨(lo : Int), (hi : Int), by omega⟩

def genLists {α : Type} (elems : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 =>
    let sub := genLists elems k
    elems.flatMap fun e => sub.map (e :: ·)

def checkPriceDirMatches {P : Type} [LinearOrder P] (xs : List (Seg P)) : Bool :=
  xs.all fun s => decide (s.priceDir? = some s.dir)

def checkZigJoined {P : Type} [LinearOrder P] (xs : List (Seg P)) : Bool :=
  (xs.zip xs.tail).all fun p => decide (p.1.zigEnd = p.2.zigStart)

def checkEndpointsJoined {P : Type} [LinearOrder P] (xs : List (Seg P)) : Bool :=
  (xs.zip xs.tail).all fun p => decide (p.1.exit = p.2.entry)

def checkSourceDisjoint {P : Type} [LinearOrder P] (xs : List (Seg P)) : Bool :=
  (xs.zip xs.tail).all fun p => decide (p.1.source.last ≤ p.2.source.first)

def showBar (b : Bar Int) : String := s!"[{b.lo},{b.hi}]"
def showSeg (s : Seg Int) : String :=
  let d := match s.dir with | .up => "U" | .down => "D"
  s!"({d},{s.range.lo}..{s.range.hi},en={s.entry},ex={s.exit},sp={s.source.first}..{s.source.last})"

def nonLinEmb : OrderEmb Int Int where
  apply x := if x ≤ 0 then x else 2 * x
  le_iff a b := by
    split_ifs <;> omega

def checkMirrorBars (f : InitIncludePolicy → List (Bar Int) → AltSeq Int)
    (fD : InitIncludePolicy → List (Bar (OrderDual Int)) → AltSeq (OrderDual Int))
    (xs : List (Bar Int)) : Bool :=
  let o := f ⟨.up⟩ xs
  let m := fD ⟨.down⟩ (xs.map dualBar)
  decide (m.items = o.items.map dualSeg)

def checkEmbBars (f : InitIncludePolicy → List (Bar Int) → AltSeq Int)
    (xs : List (Bar Int)) : Bool :=
  let o := f ⟨.up⟩ xs
  let e := f ⟨.up⟩ (xs.map (mapBarEmb nonLinEmb))
  decide (e.items = o.items.map (Seg.mapEmb nonLinEmb))

def mkTicksAux : Nat → List Int → List (Tick Int)
  | _, [] => []
  | t, p :: ps => ⟨t, p⟩ :: mkTicksAux (t + 1) ps

theorem mkTicksAux_chain (t : Nat) (ps : List Int) :
    (mkTicksAux t ps).IsChain (fun a b => a.time < b.time) := by
  induction ps generalizing t with
  | nil => exact .nil
  | cons p ps ih =>
    cases ps with
    | nil => exact List.isChain_singleton _
    | cons q qs =>
      simp only [mkTicksAux, List.isChain_cons_cons]
      exact ⟨Nat.lt_succ_self t, ih (t + 1)⟩

def mkTickInput (ps : List Int) : (tickBase (P := Int)).Input :=
  ⟨mkTicksAux 0 ps, mkTicksAux_chain 0 ps⟩

def mkTicksDualAux : Nat → List Int → List (Tick (OrderDual Int))
  | _, [] => []
  | t, p :: ps => ⟨t, OrderDual.toDual p⟩ :: mkTicksDualAux (t + 1) ps

theorem mkTicksDualAux_chain (t : Nat) (ps : List Int) :
    (mkTicksDualAux t ps).IsChain (fun a b => a.time < b.time) := by
  induction ps generalizing t with
  | nil => exact .nil
  | cons p ps ih =>
    cases ps with
    | nil => exact List.isChain_singleton _
    | cons q qs =>
      simp only [mkTicksDualAux, List.isChain_cons_cons]
      exact ⟨Nat.lt_succ_self t, ih (t + 1)⟩

def probeWideBars (maxVal maxLen : Nat) : IO Unit := do
  let bs := allBars maxVal
  let mut total := 0
  let mut fdNonEmpty := 0
  let mut fdLen2 := 0
  let mut fdPriceFail : Option (List (Bar Int) × List (Seg Int)) := none
  let mut fdZigFail : Option (List (Bar Int) × List (Seg Int)) := none
  let mut fdEndFail : Option (List (Bar Int) × List (Seg Int)) := none
  let mut fdMirrorFail : Option (List (Bar Int)) := none
  let mut fdEmbFail : Option (List (Bar Int)) := none
  let mut fdSrcFail : Option (List (Bar Int) × List (Seg Int)) := none
  let mut koNonEmpty := 0
  let mut koLen2 := 0
  let mut koPriceFail : Option (List (Bar Int) × List (Seg Int)) := none
  let mut koZigFail : Option (List (Bar Int) × List (Seg Int)) := none
  let mut koEndFail : Option (List (Bar Int) × List (Seg Int)) := none
  let mut koMirrorFail : Option (List (Bar Int)) := none
  let mut koEmbFail : Option (List (Bar Int)) := none
  let mut koSrcFail : Option (List (Bar Int) × List (Seg Int)) := none
  let mut rawPriceRunsZigFail : Option (List (Bar Int) × List (Seg Int)) := none
  let mut rawPriceRunsPriceFail : Option (List (Bar Int) × List (Seg Int)) := none
  for len in List.range (maxLen + 1) do
    for xs in genLists bs len do
      total := total + 1
      let fd := ((fractalDirectBase (P := Int) ⟨.up⟩).build xs).seq.items
      if !fd.isEmpty then fdNonEmpty := fdNonEmpty + 1
      if fd.length ≥ 2 then fdLen2 := fdLen2 + 1
      if fdPriceFail.isNone && !checkPriceDirMatches fd then fdPriceFail := some (xs, fd)
      if fdZigFail.isNone && !checkZigJoined fd then fdZigFail := some (xs, fd)
      if fdEndFail.isNone && !checkEndpointsJoined fd then fdEndFail := some (xs, fd)
      if fdSrcFail.isNone && !checkSourceDisjoint fd then fdSrcFail := some (xs, fd)
      if fdMirrorFail.isNone && !checkMirrorBars (fun p l => ((fractalDirectBase p).build l).seq) (fun p l => ((fractalDirectBase p).build l).seq) xs then
        fdMirrorFail := some xs
      if fdEmbFail.isNone && !checkEmbBars (fun p l => ((fractalDirectBase p).build l).seq) xs then
        fdEmbFail := some xs

      let ko := ((klineOverlapBase (P := Int) ⟨.up⟩).build xs).seq.items
      if !ko.isEmpty then koNonEmpty := koNonEmpty + 1
      if ko.length ≥ 2 then koLen2 := koLen2 + 1
      if koPriceFail.isNone && !checkPriceDirMatches ko then koPriceFail := some (xs, ko)
      if koZigFail.isNone && !checkZigJoined ko then koZigFail := some (xs, ko)
      if koEndFail.isNone && !checkEndpointsJoined ko then koEndFail := some (xs, ko)
      if koSrcFail.isNone && !checkSourceDisjoint ko then koSrcFail := some (xs, ko)
      if koMirrorFail.isNone && !checkMirrorBars (fun p l => ((klineOverlapBase p).build l).seq) (fun p l => ((klineOverlapBase p).build l).seq) xs then
        koMirrorFail := some xs
      if koEmbFail.isNone && !checkEmbBars (fun p l => ((klineOverlapBase p).build l).seq) xs then
        koEmbFail := some xs

      let raw := (priceRuns (xs.zipIdx.map fun (b, i) => (b, ⟨i, i, Nat.le_refl _⟩))).items
      if rawPriceRunsZigFail.isNone && !checkZigJoined raw then rawPriceRunsZigFail := some (xs, raw)
      if rawPriceRunsPriceFail.isNone && !checkPriceDirMatches raw then rawPriceRunsPriceFail := some (xs, raw)

  IO.println s!"WideBars maxVal={maxVal} maxLen={maxLen} total={total}"
  IO.println s!"  fractalDirect: nonEmpty={fdNonEmpty}, len>=2={fdLen2}, priceFail={fdPriceFail.isSome}, zigFail={fdZigFail.isSome}, endFail={fdEndFail.isSome}, srcFail={fdSrcFail.isSome}, mirrorFail={fdMirrorFail.isSome}, embFail={fdEmbFail.isSome}"
  if let some (xs, segs) := fdPriceFail then
    IO.println s!"    fdPriceFail xs={xs.map showBar} => {segs.map showSeg}"
  if let some (xs, segs) := fdZigFail then
    IO.println s!"    fdZigFail xs={xs.map showBar} => {segs.map showSeg}"
  if let some (xs, segs) := fdSrcFail then
    IO.println s!"    fdSrcFail xs={xs.map showBar} => {segs.map showSeg}"
  if let some xs := fdMirrorFail then
    IO.println s!"    fdMirrorFail xs={xs.map showBar}"
  if let some xs := fdEmbFail then
    IO.println s!"    fdEmbFail xs={xs.map showBar}"

  IO.println s!"  klineOverlap:  nonEmpty={koNonEmpty}, len>=2={koLen2}, priceFail={koPriceFail.isSome}, zigFail={koZigFail.isSome}, endFail={koEndFail.isSome}, srcFail={koSrcFail.isSome}, mirrorFail={koMirrorFail.isSome}, embFail={koEmbFail.isSome}"
  if let some (xs, segs) := koPriceFail then
    IO.println s!"    koPriceFail xs={xs.map showBar} => {segs.map showSeg}"
  if let some (xs, segs) := koZigFail then
    IO.println s!"    koZigFail xs={xs.map showBar} => {segs.map showSeg}"
  if let some (xs, segs) := koSrcFail then
    IO.println s!"    koSrcFail xs={xs.map showBar} => {segs.map showSeg}"
  if let some xs := koMirrorFail then
    IO.println s!"    koMirrorFail xs={xs.map showBar}"
  if let some xs := koEmbFail then
    IO.println s!"    koEmbFail xs={xs.map showBar}"

  IO.println s!"  rawPriceRuns:  priceFail={rawPriceRunsPriceFail.isSome}, zigFail={rawPriceRunsZigFail.isSome}"
  if let some (xs, segs) := rawPriceRunsPriceFail then
    IO.println s!"    rawPriceFail xs={xs.map showBar} => {segs.map showSeg}"
  if let some (xs, segs) := rawPriceRunsZigFail then
    IO.println s!"    rawZigFail xs={xs.map showBar} => {segs.map showSeg}"

def probePointAndTicks (maxVal maxLen : Nat) : IO Unit := do
  let vals : List Int := (List.range maxVal).map Int.ofNat
  let mut total := 0
  let mut fdNonEmpty := 0
  let mut fdLen2 := 0
  let mut fdPriceFail : Option (List Int × List (Seg Int)) := none
  let mut fdZigFail : Option (List Int × List (Seg Int)) := none
  let mut tkNonEmpty := 0
  let mut tkLen2 := 0
  let mut tkPriceFail : Option (List Int × List (Seg Int)) := none
  let mut tkZigFail : Option (List Int × List (Seg Int)) := none
  let mut tkEndFail : Option (List Int × List (Seg Int)) := none
  let mut tkSrcFail : Option (List Int × List (Seg Int)) := none
  let mut tkMirrorFail : Option (List Int) := none
  let mut tkEmbFail : Option (List Int) := none
  for len in List.range (maxLen + 1) do
    for ps in genLists vals len do
      total := total + 1
      let pbars : List (Bar Int) := ps.map fun p => ⟨p, p, le_rfl⟩
      let fd := ((fractalDirectBase (P := Int) ⟨.up⟩).build pbars).seq.items
      if !fd.isEmpty then fdNonEmpty := fdNonEmpty + 1
      if fd.length ≥ 2 then fdLen2 := fdLen2 + 1
      if fdPriceFail.isNone && !checkPriceDirMatches fd then fdPriceFail := some (ps, fd)
      if fdZigFail.isNone && !checkZigJoined fd then fdZigFail := some (ps, fd)

      let tk := ((tickBase (P := Int)).build (mkTickInput ps)).seq.items
      let tkD := ((tickBase (P := OrderDual Int)).build ⟨mkTicksDualAux 0 ps, mkTicksDualAux_chain 0 ps⟩).seq.items
      let tkE := ((tickBase (P := Int)).build (mkTickInput (ps.map nonLinEmb.apply))).seq.items
      if !tk.isEmpty then tkNonEmpty := tkNonEmpty + 1
      if tk.length ≥ 2 then tkLen2 := tkLen2 + 1
      if tkPriceFail.isNone && !checkPriceDirMatches tk then tkPriceFail := some (ps, tk)
      if tkZigFail.isNone && !checkZigJoined tk then tkZigFail := some (ps, tk)
      if tkEndFail.isNone && !checkEndpointsJoined tk then tkEndFail := some (ps, tk)
      if tkSrcFail.isNone && !checkSourceDisjoint tk then tkSrcFail := some (ps, tk)
      if tkMirrorFail.isNone && !decide (tkD = tk.map dualSeg) then tkMirrorFail := some ps
      if tkEmbFail.isNone && !decide (tkE = tk.map (Seg.mapEmb nonLinEmb)) then tkEmbFail := some ps

  IO.println s!"PointAndTicks maxVal={maxVal} maxLen={maxLen} total={total}"
  IO.println s!"  fractalDirect(point): nonEmpty={fdNonEmpty}, len>=2={fdLen2}, priceFail={fdPriceFail.isSome}, zigFail={fdZigFail.isSome}"
  IO.println s!"  tickBase: nonEmpty={tkNonEmpty}, len>=2={tkLen2}, priceFail={tkPriceFail.isSome}, zigFail={tkZigFail.isSome}, endFail={tkEndFail.isSome}, srcFail={tkSrcFail.isSome}, mirrorFail={tkMirrorFail.isSome}, embFail={tkEmbFail.isSome}"

def probeWideBars5 : IO Unit := do
  let bs : List (Bar Int) := [
    ⟨0, 1, by omega⟩, ⟨0, 3, by omega⟩, ⟨1, 2, by omega⟩,
    ⟨1, 3, by omega⟩, ⟨2, 3, by omega⟩, ⟨0, 2, by omega⟩
  ]
  let mut total := 0
  let mut fdLen2 := 0
  let mut fdPriceFail : Option (List (Bar Int) × List (Seg Int)) := none
  let mut fdZigFail : Option (List (Bar Int) × List (Seg Int)) := none
  let mut fdSrcFail : Option (List (Bar Int) × List (Seg Int)) := none
  let mut fdMirrorFail : Option (List (Bar Int)) := none
  let mut fdEmbFail : Option (List (Bar Int)) := none
  let mut koZigFail : Option (List (Bar Int) × List (Seg Int)) := none
  let mut koPriceFail : Option (List (Bar Int) × List (Seg Int)) := none
  let mut koSrcFail : Option (List (Bar Int) × List (Seg Int)) := none
  let mut koMirrorFail : Option (List (Bar Int)) := none
  let mut koEmbFail : Option (List (Bar Int)) := none
  for xs in genLists bs 5 do
    total := total + 1
    let fd := ((fractalDirectBase (P := Int) ⟨.up⟩).build xs).seq.items
    if fd.length ≥ 2 then fdLen2 := fdLen2 + 1
    if fdPriceFail.isNone && !checkPriceDirMatches fd then fdPriceFail := some (xs, fd)
    if fdZigFail.isNone && !checkZigJoined fd then fdZigFail := some (xs, fd)
    if fdSrcFail.isNone && !checkSourceDisjoint fd then fdSrcFail := some (xs, fd)
    if fdMirrorFail.isNone && !checkMirrorBars (fun p l => ((fractalDirectBase p).build l).seq) (fun p l => ((fractalDirectBase p).build l).seq) xs then
      fdMirrorFail := some xs
    if fdEmbFail.isNone && !checkEmbBars (fun p l => ((fractalDirectBase p).build l).seq) xs then
      fdEmbFail := some xs
    let ko := ((klineOverlapBase (P := Int) ⟨.up⟩).build xs).seq.items
    if koPriceFail.isNone && !checkPriceDirMatches ko then koPriceFail := some (xs, ko)
    if koZigFail.isNone && !checkZigJoined ko then koZigFail := some (xs, ko)
    if koSrcFail.isNone && !checkSourceDisjoint ko then koSrcFail := some (xs, ko)
    if koMirrorFail.isNone && !checkMirrorBars (fun p l => ((klineOverlapBase p).build l).seq) (fun p l => ((klineOverlapBase p).build l).seq) xs then
      koMirrorFail := some xs
    if koEmbFail.isNone && !checkEmbBars (fun p l => ((klineOverlapBase p).build l).seq) xs then
      koEmbFail := some xs
  IO.println s!"WideBars5 (6 bars, len=5) total={total}, fdLen>=2={fdLen2}"
  IO.println s!"  fd: priceFail={fdPriceFail.isSome}, zigFail={fdZigFail.isSome}, srcFail={fdSrcFail.isSome}, mirrorFail={fdMirrorFail.isSome}, embFail={fdEmbFail.isSome}"
  if let some (xs, segs) := fdSrcFail then
    IO.println s!"    fdSrcFail xs={xs.map showBar} => {segs.map showSeg}"
  IO.println s!"  ko: priceFail={koPriceFail.isSome}, zigFail={koZigFail.isSome}, srcFail={koSrcFail.isSome}, mirrorFail={koMirrorFail.isSome}, embFail={koEmbFail.isSome}"
  if let some (xs, segs) := koSrcFail then
    IO.println s!"    koSrcFail xs={xs.map showBar} => {segs.map showSeg}"

#eval probeWideBars 3 4
#eval probeWideBars5
#eval probePointAndTicks 3 7
