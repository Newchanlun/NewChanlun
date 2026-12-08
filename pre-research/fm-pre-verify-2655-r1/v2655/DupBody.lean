
open Lean Meta Elab Command

/-! 对本 PR 的每条公开定理，在主干（其余 Chan、ChanTest 模块）的公开定理中找同一陈述：
1. 类型 alpha 等价（Expr 的 `==`，忽略约束名与约束标注）；
2. 去掉全部前提后结论 alpha 等价，且前提类型多重集相同（按前提个数与各前提 `==`）；
3. 前提个数相同且所用常量集合相同（只作候选，供人工看）。 -/

partial def v2655Telescope (e : Expr) : MetaM (Array Expr × Expr) :=
  forallTelescopeReducing e fun xs b => do
    let tys ← xs.mapM fun x => do instantiateMVars (← inferType x)
    -- 把前提类型与结论里的自由变量按出现顺序抽象回去，便于跨定理比较
    let tys' := tys.mapIdx fun i t => (t.abstract (xs.extract 0 i))
    return (tys', b.abstract xs)

run_cmd do
  let env ← getEnv
  let newMods := [`Chan.Proofs.LevelTowerBasics, `ChanTest.LevelTowerWitnesses,
    `Chan.Proofs.FractalBasics, `ChanTest.FractalBasicsWitnesses,
    `Chan.Proofs.ForceSpecBasics, `ChanTest.ForceSpecWitnesses,
    `ChanTest.ForceSpecOnlineWitness]
  let newIdx := newMods.filterMap env.getModuleIdx?
  let mut news : Array (Name × Expr) := #[]
  let mut olds : Array (Name × Expr) := #[]
  for (n, ci) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[i.toNat]!
    let isChan := (`Chan).isPrefixOf modName || (`ChanTest).isPrefixOf modName
    unless isChan do continue
    unless ci matches .thmInfo _ do continue
    if isPrivateName n || n.isInternalDetail then continue
    let s := n.toString
    if (s.splitOn "congr_simp").length > 1 then continue
    if newIdx.contains i then news := news.push (n, ci.type)
    else olds := olds.push (n, ci.type)
  logInfo m!"新定理 {news.size} 条，主干公开定理 {olds.size} 条"
  let mut out : Array String := #[]
  for (n, t) in news do
    let (hs, c) ← liftTermElabM <| v2655Telescope t
    let nc := (c.getUsedConstants.toList.map toString).toArray.qsort (· < ·)
    for (m, u) in olds do
      if t == u then
        out := out.push s!"EXACT\t{n}\t{m}"
        continue
      let (hs', c') ← liftTermElabM <| v2655Telescope u
      if c == c' then
        let same := hs.size == hs'.size && hs.all (fun h => hs'.contains h) && hs'.all (fun h => hs.contains h)
        out := out.push s!"{if same then "SAMEPREM_CONCL" else "CONCL"}\t{n}\t{m}\tprem={hs.size}/{hs'.size}"
        continue
      if hs.size == hs'.size then
        let mc := (c'.getUsedConstants.toList.map toString).toArray.qsort (· < ·)
        if nc == mc && nc.size > 2 then
          out := out.push s!"CONSTS\t{n}\t{m}"
  IO.FS.writeFile "/var/tmp/fm-pre-verify-2655-r1/dup.tsv" (String.intercalate "\n" out.toList ++ "\n")
  logInfo m!"候选 {out.size} 条"
