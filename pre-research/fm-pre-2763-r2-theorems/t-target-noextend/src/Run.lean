import Live
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal Chan.Proofs.CanonicalTower
open ChanLab.Tower ChanLab.Signal CutBridge Target038
open Chan.Audit.Separation.Fm82SecondBuy (sampleRule)

private def demand (ok : Bool) (what : String) : IO Unit := unless ok do throw (IO.userError what)
private def tag : Policy → String | .anchor => "A" | .lead => "B"
private def rawBottom : List Nat := [0,8,17,28,32,36,44,50,57,67,75,85,94,102,111,120,130,139,147,157,165,175]
private def rawAim : Policy → List Nat | .anchor => [0,28] | .lead => [0,28,50,85,111,139,165]
private def shortList (a : List Nat) := String.intercalate "," (a.map toString)
private def rws (a : List (List Nat)) := String.intercalate " / " (a.map shortList)

def main : IO Unit := do
  let d0 := B.items
  for p in [Policy.anchor,.lead] do
    let a := tag p
    let fixedR := rule p 1 sampleRule
    let rr := rule p 1 sub
    let ends0 := fixedR.ends 0 d0 [] 0
    let win := winners fixedR 0 d0 [] 0
    demand (ends0.map Prod.fst == win && win.take 2 == [9,11] && win.length == 57) "FM82 首步"
    let some ft := canonicalTower? fixedR .firstSegment B | throw (IO.userError "FM82 build")
    let fc := confirmedCuts fixedR .firstSegment B
    demand (ft.cuts.isEmpty && fc.isEmpty && ValidDecomp ft && !IsLocalCanonical ft &&
      (decompAtDepth1? .maxExt fixedR .firstSegment 0 B).isNone) "FM82 空行/无深一账"
    IO.println s!"{a} FM82; t181; winners(n={win.length})={shortList win}; selected=[], confirmed=[]; empty tower Valid=true LocalCanonical=false; depth1=None"
    let xs := steps .wide
    let wrow := walkRow fixedR 1 xs [] 0
    let e := match p with | .anchor => [3,6] | .lead => [3,6,10,13,16,19]
    demand (wrow == e && confirmedRow fixedR 1 xs == e) "条件行（旧底行）"
    IO.println s!"{a} conditional old lower row; target-local={shortList (0::wrow)}; target-raw={shortList ((0::wrow).map (9*·))}; firstSeedAfter6={repr (firstSeedFrom xs 6)}"
    let some t := canonicalTower? rr .firstSegment B | throw (IO.userError "default tower")
    let c := confirmedCuts rr .firstSegment B
    demand (t.cuts == [rawBottom,rawAim p] && ValidDecomp t && IsLocalCanonical t) "实际规范塔"
    demand (c == emitRows && c == (settled p).cuts) "实际发行"
    demand ((atRaw? t 180).isNone && (atRaw? (settled p) 180).isNone) "源端点匹配"
    demand (winners rr 0 d0 [] 0 == [8] && winners rr 0 d0 [17,8,0] 28 == [32] &&
      !rr.confirmed 0 d0 [17,8,0] 28 32) "首界与未发界"
    IO.println s!"{a} default; t181; selected={rws t.cuts}; confirmed={rws c}; from0-winner=8; from28-winner=32, confirmed=false; raw180 selected=None confirmed=None"
    for i in (rawAim p).tail do
      let some (k,blocks,px,signal) := brief t i | throw (IO.userError "实际规范账")
      demand (!signal) "规范账一买"
      IO.println s!"{a} selected raw={i}, local={k}, close={px}, terminalBlock={repr blocks}, firstBuy={signal}"
    let s := settled p
    let some (k,blocks,px,sig) := brief s 28 | throw (IO.userError "实际确认账")
    IO.println s!"{a} confirmed raw=28, local={k}, close={px}, terminalBlock={repr blocks}, firstBuy={sig}"
    let seen := (List.range 30).filter fun i =>
      ((confirmedCuts rr .firstSegment (buildBase (prices.take (i+1))))[1]?.getD []).contains 28
    demand (seen == [29]) "28首次确认"
    IO.println s!"{a} first confirmation of target raw28: t={repr seen}; old origin raw180 price14, confirm t181 price15"
  for t in [9,10,11,12] do
    let b := buildBase (prices.take (t+1))
    let r := rule .anchor 1 sampleRule
    IO.println s!"FM82 prefix t{t}, swings={b.items.length}, winners0={shortList (winners r 0 b.items [] 0)}, confirmed={rws (confirmedCuts r .firstSegment b)}"
  IO.println s!"old compared prices 63/72/171/180={repr oldPriceWindows}; force 18 then 5; this comparison does not create a target block."
