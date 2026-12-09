import Chan.Proofs.SegmentBasics
import ChanTest.SegmentBasicsWitnesses

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path
open Chan.Proofs.PenBridge Chan.Proofs.SegmentBasics ChanTest.SegmentBasicsWitnesses

namespace RevItem2

/-- 核实 `compactConfirmedRaw27` 在逐根前缀 `0..27` 上既没有笔撤销，也没有已确认段撤销（完全单调递增），
然而三条被删读数在 `i = 0, k = 0`（全部 4 种配置下）均被「读数起初不存在、计数只增」直接否证。 -/
def isPrefixOf [BEq α] (xs ys : List α) : Bool :=
  ys.take xs.length == xs

def cfgName (cfg : SegRuleConfig) : String :=
  match cfg.breakConfirm, cfg.pivot with
  | .thirdPenBreaksFirst, .eachTurningPoint => "main"
  | .thirdPenBreaksFirst, .extremeVertex => "tpf-ext"
  | .anyThreePens, .eachTurningPoint => "any-each"
  | .anyThreePens, .extremeVertex => "any-ext"

def checkMonotonicity : IO Unit := do
  let m := mkMergedPtsInt compactConfirmedRaw27
  let rw := mkRawPtsInt compactConfirmedRaw27
  let mut penRevocations : Nat := 0
  let mut segRevocationsMain : Nat := 0
  let mut segRevocationsAllCfg : Nat := 0
  for n in [0:m.length] do
    let p1 := parsePens oldPenRule (m.take n) .preferEarlier
    let p2 := parsePens oldPenRule (m.take (n + 1)) .preferEarlier
    if !isPrefixOf p1 p2 then
      penRevocations := penRevocations + 1
    let c1 := (segmentTrace .main p1 0).filter (·.endedBy.isSome)
    let c2 := (segmentTrace .main p2 0).filter (·.endedBy.isSome)
    if !isPrefixOf c1 c2 then
      segRevocationsMain := segRevocationsMain + 1
    for cfg in allCfgs do
      let s1 := (segmentTrace cfg p1 0).filter (·.endedBy.isSome)
      let s2 := (segmentTrace cfg p2 0).filter (·.endedBy.isSome)
      if !isPrefixOf s1 s2 then
        segRevocationsAllCfg := segRevocationsAllCfg + 1
  IO.println s!"compactConfirmedRaw27 len={m.length}: penRevocations={penRevocations}, segRevocationsMain={segRevocationsMain}, segRevocationsAllCfg={segRevocationsAllCfg}"
  -- Also verify raw klineNormalize = m (inclusion-free)
  let normUp := klineNormalize ⟨.up⟩ rw
  let normDn := klineNormalize ⟨.down⟩ rw
  IO.println s!"klineNormalize up==m: {normUp == m}, down==m: {normDn == m}"
  -- Check all 3 deleted readouts at i=0, k=0 across ALL 4 configs
  for cfg in allCfgs do
    let cnt0 := fm33MergedConfirmedCount cfg oldPenRule .preferEarlier 0 (m.take 1) 0
    let cntFull := fm33MergedConfirmedCount cfg oldPenRule .preferEarlier 0 m 0
    let nth0 := (fm33MergedConfirmedNth cfg oldPenRule .preferEarlier 0 (m.take 1) 0).isSome
    let nthFull := (fm33MergedConfirmedNth cfg oldPenRule .preferEarlier 0 m 0).isSome
    let base0 := (fm33RawBaseSegAt ⟨.up⟩ oldPenRule 0 cfg (rw.take 1) 0).isSome
    let baseFull := (fm33RawBaseSegAt ⟨.up⟩ oldPenRule 0 cfg rw 0).isSome
    IO.println s!"cfg={cfgName cfg}: cnt({cnt0}->{cntFull}) nth({nth0}->{nthFull}) base({base0}->{baseFull})"

#eval checkMonotonicity

/-- 内核见证：在全部 4 种配置下，`compactConfirmedRaw27`（完全无笔撤销与段撤销）在 `k = 0` 即否证三条被删读数。 -/
theorem deleted_three_fail_without_revocation_all_cfgs :
    let m := mkMergedPtsInt compactConfirmedRaw27
    let rw := mkRawPtsInt compactConfirmedRaw27
    let monoPens := (List.range m.length).all fun n =>
      let p1 := parsePens oldPenRule (m.take n) .preferEarlier
      let p2 := parsePens oldPenRule (m.take (n + 1)) .preferEarlier
      p2.take p1.length == p1
    let monoSegs := (List.range m.length).all fun n =>
      let p1 := parsePens oldPenRule (m.take n) .preferEarlier
      let p2 := parsePens oldPenRule (m.take (n + 1)) .preferEarlier
      allCfgs.all fun cfg =>
        let s1 := (segmentTrace cfg p1 0).filter (·.endedBy.isSome)
        let s2 := (segmentTrace cfg p2 0).filter (·.endedBy.isSome)
        s2.take s1.length == s1
    monoPens = true ∧
    monoSegs = true ∧
    allCfgs.all (fun cfg =>
      fm33MergedConfirmedCount cfg oldPenRule .preferEarlier 0 (m.take 1) 0 == 0 &&
      fm33MergedConfirmedCount cfg oldPenRule .preferEarlier 0 m 0 == 1 &&
      (fm33MergedConfirmedNth cfg oldPenRule .preferEarlier 0 (m.take 1) 0).isNone &&
      (fm33MergedConfirmedNth cfg oldPenRule .preferEarlier 0 m 0).isSome &&
      (fm33RawBaseSegAt ⟨.up⟩ oldPenRule 0 cfg (rw.take 1) 0).isNone &&
      (fm33RawBaseSegAt ⟨.up⟩ oldPenRule 0 cfg rw 0).isSome) = true := by
  decide +kernel

#print axioms deleted_three_fail_without_revocation_all_cfgs

end RevItem2
