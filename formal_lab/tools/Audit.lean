module

public import Lean
import all Lean.Util.CollectAxioms
import Lean.Meta.Constructions.CtorIdx

open Lean Meta Elab

private def row (tag : String) (fields : List Json) : Json :=
  .arr (#[toJson tag] ++ fields.toArray)

private def emit (pfx tag : String) (fields : List Json) : IO Unit :=
  IO.println (pfx ++ (row tag fields).compress)

private def red (pfx code object detail : String) : IO Unit :=
  emit pfx "red" [toJson code, toJson object, toJson detail]

private def readPrefix : IO String := do
  let line ← (← IO.getStdin).getLine
  let pfx := String.ofList (line.toList.filter fun c => c != '\n' && c != '\r')
  if pfx.isEmpty then
    throw (IO.userError "缺少审计输出前缀")
  return pfx

private def readJson (path : String) : IO Json := do
  let .ok data := Json.parse (← IO.FS.readFile path)
    | throw (IO.userError "无法解码审计输入")
  return data

-- 金融扩展层（#2748）：文件落在 ChanLab/<形态>/Fin/ 下，模块名形如 ChanLab.<形态>.Fin.…。
-- 只许扩展层导入结构层，不许反向；研究库不能导入工具库，所以直接边就足以保证单向。
private def finModule (m : Name) : Bool :=
  match m.components with
  | r :: _ :: f :: _ :: _ => r == `ChanLab && f == `Fin
  | _ => false

private def finPath (path : String) : Bool :=
  match path.splitOn "/" with
  | r :: _ :: f :: _ :: _ => r == "ChanLab" && f == "Fin"
  | _ => false

private def headers (pfx path : String) : IO Unit := do
  let .ok (files : Array (Array String)) := fromJson? (← readJson path)
    | throw (IO.userError "无法解码文件清单")
  for file in files do
    let #[lane, path] := file | throw (IO.userError "文件清单需要目录类别与路径")
    let ctx := Parser.mkInputContext (← IO.FS.readFile path) path
    let (raw, _, messages) ← Parser.parseHeader ctx
    let header : HeaderSyntax := raw
    unless lane == "main" do
      unless header.isModule do red pfx "MODULE_FIRST" path "第一条命令必须是 module"
      if messages.hasErrors then red pfx "HEADER_PARSE" path "Lean 无法解析模块头"
    for imp in header.imports false do
      let m := imp.module
      if lane == "study" && imp.isMeta then
        red pfx "META_IMPORT" path s!"定理库不得 meta import {m}，被 meta 导入的模块会在构建期执行"
      if lane != "main" && m == `Mathlib then
        red pfx "WHOLE_MATHLIB" path "请改为所需的 Mathlib 子模块"
      if (lane == "study" && [`ChanLabTools, `ChanExplore].contains m.getRoot) ||
          (lane == "main" && [`ChanLab, `ChanLabTools].contains m.getRoot) then
        red pfx "IMPORT_EDGE" path s!"不得导入 {m}"
      if lane == "study" && !finPath path && finModule m then
        red pfx "IMPORT_EDGE" path s!"扩展层之外的研究模块不得导入扩展层 {m}"
  emit pfx "done" [toJson files.size]

-- 与主线审计器同样按内核结构编码，不计绑定名与位置。这里只编码陈述表达式。
private def nameCode : Name → Json
  | .anonymous => .null
  | .str p s => row "str" [nameCode p, toJson s]
  | .num p n => row "num" [nameCode p, toJson n]

private def levelCode (params : List Name) : Level → Except String Json
  | .zero => pure (row "zero" [])
  | .succ a => return row "succ" [← levelCode params a]
  | .max a b => return row "max" [← levelCode params a, ← levelCode params b]
  | .imax a b => return row "imax" [← levelCode params a, ← levelCode params b]
  | .param n =>
    if params.contains n then pure (row "param" [toJson (params.idxOf n)])
    else .error s!"未声明的宇宙参数 {n}"
  | .mvar _ => .error "陈述含宇宙元变量"

private def binderCode : BinderInfo → Nat
  | .default => 0
  | .implicit => 1
  | .strictImplicit => 2
  | .instImplicit => 3

private def exprCode (params : List Name) : Expr → Except String Json
  | .bvar i => pure (row "bvar" [toJson i])
  | .fvar _ | .mvar _ => .error "陈述不是闭表达式"
  | .sort u => return row "sort" [← levelCode params u]
  | .const n us => return row "const" [nameCode n, toJson (← us.mapM (levelCode params))]
  | .app f a => return row "app" [← exprCode params f, ← exprCode params a]
  | .lam _ t b i => return row "lam" [toJson (binderCode i), ← exprCode params t, ← exprCode params b]
  | .forallE _ t b i =>
    return row "forall" [toJson (binderCode i), ← exprCode params t, ← exprCode params b]
  | .letE _ t v b nondep =>
    return row "let" [toJson nondep, ← exprCode params t, ← exprCode params v, ← exprCode params b]
  | .lit (.natVal n) => pure (row "nat" [toJson n])
  | .lit (.strVal s) => pure (row "string" [toJson s])
  | .mdata _ b => exprCode params b
  | .proj n i b => return row "proj" [nameCode n, toJson i, ← exprCode params b]

private def owner (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  env.header.moduleNames[idx.toNat]?

private def localRoot (n : Name) : Bool := [`ChanLab, `ChanLabTools].contains n.getRoot

private def sameModule (env : Environment) (a b : Name) : Bool :=
  (owner env a).isSome && owner env a == owner env b

-- Lean 为归纳类型生成运行期 ctorIdx；仅豁免重建后类型与两份实现均相同的产物。
private def ctorIdxImpl (decl impl : Name) : MetaM Bool := do
  let env ← getEnv
  let some ind := isCtorIdxCore? env decl | return false
  unless decl == mkCtorIdxName ind.name && impl == Name.mkStr decl "_impl" do return false
  unless !ind.isUnsafe && sameModule env ind.name decl && sameModule env decl impl do return false
  let some (.defnInfo d) := env.find? decl | return false
  let some (.defnInfo i) := env.find? impl | return false
  unless d.safety == .safe && i.safety == .unsafe && d.levelParams == ind.levelParams &&
      i.levelParams == ind.levelParams do return false
  if (← isPropFormerType ind.type) || ind.numCtors == 1 ||
      Compiler.LCNF.isRuntimeBuiltinType ind.name then return false
  let casesOn ← getConstInfo (mkCasesOnName ind.name)
  unless casesOn.levelParams.length > ind.levelParams.length do return false
  let us := ind.levelParams.map mkLevelParam
  forallBoundedTelescope ind.type (ind.numParams + ind.numIndices) fun xs _ => do
    withImplicitBinderInfos xs do
      let params : Array Expr := xs[:ind.numParams]
      let indices : Array Expr := xs[ind.numParams:]
      let ty := mkAppN (mkConst ind.name us) xs
      let declType ← mkForallFVars xs (← mkArrow ty (mkConst ``Nat))
      let value ← withLocalDeclD `x ty fun x => do
        -- casesOn 的动机取索引及归纳值，返回的是类型 Nat。
        let motive ← withLocalDeclD `y ty fun y => mkLambdaFVars (indices.push y) (mkConst ``Nat)
        let mut body := mkAppN (mkConst (mkCasesOnName ind.name) (Level.one :: us)) params
        body := mkApp (mkAppN (mkApp body motive) indices) x
        for c in ind.ctors do
          let cInfo ← getConstInfoCtor c
          let ctorTy ← instantiateForall cInfo.type params
          body := mkApp body (← forallBoundedTelescope ctorTy cInfo.numFields fun ys _ =>
            mkLambdaFVars ys (mkRawNatLit cInfo.cidx))
        mkLambdaFVars (xs.push x) body
      let implValue ← forallTelescope declType fun args _ => do
        let x := args[args.size - 1]!
        let t ← inferType x
        mkLambdaFVars args (mkApp2 (mkConst ``getObjTagNat [← getLevel t]) t x)
      return d.type == declType && d.value == value && i.type == declType && i.value == implValue

private def recursiveShadow (n : Name) (info : ConstantInfo) : MetaM Bool := do
  let env ← getEnv
  let some source := Compiler.isUnsafeRecName? n | return false
  let .defnInfo d := info | return false
  let some (.defnInfo s) := env.find? source | return false
  return sameModule env n source && s.safety == .safe && s.type == d.type &&
    s.levelParams == d.levelParams && (← isRecursiveDefinition source)

private structure Entry where
  name : Name
  mod : Name
  info : ConstantInfo

private def isStudy (e : Entry) : Bool := e.mod.getRoot == `ChanLab

private def isThm (e : Entry) : Bool := e.info matches .thmInfo _

private def propValue (e : Entry) : Option Expr := do
  let .defnInfo d := e.info | none
  guard (d.type == mkSort .zero)
  return d.value

private def sortNames (ns : Array Name) : Array String :=
  (ns.map Name.toString).qsort (· < ·)

private def collectMatchers (env : Environment) : NameHashSet := Id.run do
  let mut matchers : NameHashSet := {}
  for modIdx in 0...env.header.moduleNames.size do
    let mod := env.header.moduleNames[modIdx]!
    if localRoot mod || [`Chan, `ChanDyn].contains mod.getRoot then
      for e in Meta.Match.Extension.extension.getModuleEntries env modIdx do
        matchers := matchers.insert e.name
      for n in Meta.matcherLikeExt.getModuleEntries env modIdx do
        matchers := matchers.insert n
  return matchers

private def collectInitDecls (env : Environment) : Array Name := Id.run do
  let mut seen : NameHashSet := {}
  let mut result : Array Name := #[]
  for modIdx in 0...env.header.moduleNames.size do
    let mod := env.header.moduleNames[modIdx]!
    if mod.getRoot == `ChanLab then
      let all :=
        regularInitAttr.ext.getModuleEntries env modIdx ++
        regularInitAttr.ext.getModuleIREntries env modIdx ++
        builtinInitAttr.ext.getModuleEntries env modIdx ++
        builtinInitAttr.ext.getModuleIREntries env modIdx
      for (decl, _) in all do
        if !seen.contains decl then
          seen := seen.insert decl
          result := result.push decl
  return result

-- 研究模块里标成 meta 的声明会被编译成构建期可执行的代码，元程序、宏与展开器都走这一相位。
private def collectMetaDecls (env : Environment) : Array Name := Id.run do
  let mut result : Array Name := #[]
  for modIdx in 0...env.header.moduleNames.size do
    let mod := env.header.moduleNames[modIdx]!
    if mod.getRoot == `ChanLab then
      if let some data := env.header.moduleData[modIdx]? then
        for n in data.constNames do
          if isMarkedMeta env n then
            result := result.push n
  return result

private def metaImports (env : Environment) : Array (Name × Name) := Id.run do
  let mut result := #[]
  for modIdx in 0...env.header.moduleNames.size do
    let mod := env.header.moduleNames[modIdx]!
    if mod.getRoot == `ChanLab then
      if let some data := env.header.moduleData[modIdx]? then
        -- 模块系统隐式 meta import Init，其余 meta 导入都不需要。
        for imp in data.imports do
          if imp.isMeta && imp.module != `Init then
            result := result.push (mod, imp.module)
  return result

private def isCompilerAux (env : Environment) (matchers : NameHashSet) (n : Name) : MetaM Bool := do
  if matchers.contains n || Meta.isMatcherCore env n || Meta.isMatcherLikeCore env n then
    return true
  if env.isProjectionFn n || (env.getAuxParentProjectionInfo? n).isSome then
    return false
  if (← findDeclarationRangesCore? n).isSome then
    return false
  return (privateToUserName n).isInternalDetail

private def collectRefs (expr : Expr) (matchers : NameHashSet) (locks : Json) :
    MetaM (Array Name × Array Name × Array Name) := do
  let env ← getEnv
  let mut locked := #[]
  let mut unlocked := #[]
  let mut localRefs := #[]
  let mut visited : NameSet := {}
  let mut todo : Array Name := expr.getUsedConstants
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    if visited.contains n then
      continue
    visited := visited.insert n
    if (locks.getObjVal? n.toString).isOk then
      locked := locked.push n
    else if (owner env n).any localRoot || [`Chan, `ChanDyn].contains n.getRoot then
      if ← isCompilerAux env matchers n then
        if let some val := (env.find? n).bind (·.value? true) then
          for dep in val.getUsedConstants do
            if !visited.contains dep then
              todo := todo.push dep
          continue
      if (owner env n).any localRoot then
        localRefs := localRefs.push n
      else
        unlocked := unlocked.push n
  return (locked, unlocked, localRefs)

private def writeEntry (pfx : String) (matchers : NameHashSet) (e : Entry) (kind : String)
    (expr : Expr) (axioms : Array Name) (locks : Json) : MetaM Unit := do
  let .ok code := exprCode e.info.levelParams expr
    | throwError "无法编码陈述 {e.name}"
  let (locked, unlocked, localRefs) ← collectRefs expr matchers locks
  emit pfx "entry" [toJson e.name.toString, toJson kind, toJson e.mod.toString,
    row "ChanLab-statement-v1" [toJson e.info.levelParams.length, code],
    toJson (sortNames locked), toJson (sortNames unlocked), toJson (sortNames localRefs),
    toJson (sortNames axioms)]

private def matchesProof (body : Entry) (proof : Entry) (negated : Bool) : Bool := Id.run do
  let ty := proof.info.type.consumeMData
  if negated && !ty.isAppOfArity ``Not 1 then return false
  let actual := if negated then ty.appArg! else ty
  let .const n levels := actual.consumeMData | return false
  return n == body.name && levels.length == body.info.levelParams.length &&
    levels.eraseDups.length == levels.length && levels.all fun
      | .param u => proof.info.levelParams.contains u
      | _ => false

private def equivalentOpen (body : Entry) (proof : Entry) : MetaM Bool :=
  withoutModifyingState do
    let x ← mkConstWithFreshMVarLevels body.name
    let us ← proof.info.levelParams.mapM fun _ => mkFreshLevelMVar
    let ty := proof.info.type.instantiateLevelParams proof.info.levelParams us
    withTransparency .all <| isDefEq x ty

private def disallowedAxioms (axioms : Array Name) : Array Name :=
  axioms.filter fun n => ![`propext, `Classical.choice, `Quot.sound].contains n

private def audit (pfx : String) (entries : Array Entry) (locks : Json) : MetaM Unit := do
  let env ← getEnv
  let matchers := collectMatchers env
  for decl in collectInitDecls env do
    red pfx "ENV_INIT" decl.toString "定理库不允许初始化声明"
  for decl in collectMetaDecls env do
    red pfx "ENV_META" decl.toString "定理库不允许构建期执行的 meta 声明"
  for (mod, dep) in metaImports env do
    red pfx "ENV_META_IMPORT" mod.toString s!"定理库不得 meta import {dep}"
  let authoredEntries ← entries.filterM fun e => do
    -- 具名源码条目才入台账；自动生成的定理仍过公理门。
    return !env.isProjectionFn e.name && (env.getAuxParentProjectionInfo? e.name).isNone &&
      (← findDeclarationRangesCore? e.name).isSome
  let names := entries.map (·.name)
  let impls := entries.foldl (init := ({} : NameMap Name)) fun map e =>
    match Compiler.getImplementedBy? env e.name with
    | some impl => map.insert impl e.name
    | none => map
  let axiomSets := CollectAxioms.runM env <| names.mapM (CollectAxioms.collectAndGet (fun _ _ => none))
  let deps := (names.zip axiomSets).foldl (init := ({} : NameMap (Array Name))) fun m (n, ds) =>
    m.insert n ds
  let axioms (n : Name) : Array Name := (deps.find? n).getD #[]
  for e in entries do
    let n := e.name
    let object := n.toString
    let info := e.info
    if info.hasValue true && ((env.checked.get.find? n >>= (·.value? true)).isNone) then
      throwError "无法读取内核声明体 {n}"
    if info matches .axiomInfo _ then red pfx "ENV_AXIOM" object "库内不允许自定义公理"
    if isExtern env n then red pfx "ENV_EXTERN" object "库内不允许 extern"
    if info.isUnsafe then
      unless ← (match impls.find? n with
        | some src => ctorIdxImpl src n
        | none => pure false) do
        red pfx "ENV_UNSAFE" object "库内不允许 unsafe"
    if info.isPartial && !(← recursiveShadow n info) then
      red pfx "ENV_PARTIAL" object "库内不允许 partial"
    if let some imp := Compiler.getImplementedBy? env n then
      unless ← ctorIdxImpl n imp do
        red pfx "ENV_IMPLEMENTED_BY" object "库内不允许 implemented_by"
    for ax in disallowedAxioms (axioms n) do
      red pfx (if ax == `sorryAx then "ENV_SORRY" else "ENV_AXIOM_DEP") object
        s!"公理闭包含禁用公理 {ax}"
  let study := authoredEntries.filter isStudy
  let thms := study.filter isThm
  let mut paired : NameSet := {}
  for e in study do
    let some value := propValue e | continue
    let lane := (e.mod.toString.splitOn ".")[1]?.getD ""
    let proofName := e.name.appendAfter (if lane == "Refuted" then "_refuted" else "_proved")
    let proof := thms.find? fun p => p.name == proofName && p.mod == e.mod
    match lane with
    | "Open" =>
      for thm in thms do
        if thm.info.type.isConstOf e.name || (← equivalentOpen e thm) then
          red pfx "OPEN_PROOF" e.name.toString s!"已有定理 {thm.name} 证明该陈述"
      writeEntry pfx matchers e "open" value (axioms e.name) locks
    | "Proved" | "Refuted" =>
      if let some p := proof then
        paired := paired.insert p.name
        if matchesProof e p (lane == "Refuted") then
          writeEntry pfx matchers e (if lane == "Refuted" then "refuted" else "proved") value
            (axioms p.name) locks
        else
          red pfx "PROOF_TYPE" p.name.toString s!"类型不对应陈述 {e.name}"
      else
        red pfx "MISSING_PROOF" e.name.toString s!"同一模块需要定理 {proofName}"
    | _ => pure ()
  for e in study do
    let lane := (e.mod.toString.splitOn ".")[1]?.getD ""
    if lane == "Open" && (propValue e).isNone then
      red pfx "OPEN_SHAPE" e.name.toString "未决区只允许陈述定义"
    if lane == "Refuted" && (propValue e).isNone && !paired.contains e.name then
      red pfx "REFUTED_SHAPE" e.name.toString "已否证区只允许陈述定义及对应的否定定理"
    if lane == "Proved" && isThm e && !paired.contains e.name then
      writeEntry pfx matchers e "proved" e.info.type (axioms e.name) locks

private def blockedImport (env : Environment) (start : Name) : Option Name := Id.run do
  let mut todo := #[start]
  let mut seen : NameHashSet := {}
  let mut i := 0
  let byName := env.header.moduleNames.mapIdx (fun idx n => (n, idx))
  let idxs := byName.foldl (init := ({} : NameMap Nat)) fun m (n, idx) => m.insert n idx
  while h : i < todo.size do
    let n := todo[i]
    i := i + 1
    if seen.contains n then continue
    seen := seen.insert n
    if [`ChanLabTools, `ChanExplore].contains n.getRoot then return some n
    if let some idx := idxs.find? n then
      if let some data := env.header.moduleData[idx]? then
        todo := todo ++ data.imports.map (·.module)
  return none

private def impactScopeRoot (r : Name) : Bool :=
  [`Chan, `ChanDyn, `ChanLab, `ChanLabTools].contains r

private def inImpactScope (env : Environment) (n : Name) : Bool :=
  impactScopeRoot (privateToUserName n).getRoot ||
    (owner env n).any (fun m => impactScopeRoot m.getRoot)

private def projFieldName? (env : Environment) (structName : Name) (idx : Nat) : Option Name := do
  let some (.inductInfo ind) := env.find? structName | none
  let [ctorName] := ind.ctors | none
  let some (.ctorInfo ctor) := env.find? ctorName | none
  let rec go (ty : Expr) (skip remaining : Nat) : Option Name :=
    match ty with
    | .forallE binderName _ body _ =>
      if skip > 0 then
        go body (skip - 1) remaining
      else if remaining == 0 then
        let proj := structName ++ binderName
        if (env.find? proj).isSome then some proj else none
      else
        go body 0 (remaining - 1)
    | _ => none
  go ctor.type ctor.numParams idx

private def collectExprsConsts (env : Environment) (exprs : Array Expr) : Array Name :=
  let rec visit (e : Expr) : StateM (Std.HashSet Expr × NameHashSet × Array Name) Unit := do
    if (← get).1.contains e then return
    modify fun (es, ns, out) => (es.insert e, ns, out)
    let record (n : Name) : StateM (Std.HashSet Expr × NameHashSet × Array Name) Unit := do
      if !(← get).2.1.contains n then
        modify fun (es, ns, out) => (es, ns.insert n, out.push n)
    match e with
    | .const n _ => record n
    | .proj s i b =>
      record s
      if let some p := projFieldName? env s i then
        record p
      visit b
    | .app f a => visit f; visit a
    | .lam _ t b _ => visit t; visit b
    | .forallE _ t b _ => visit t; visit b
    | .letE _ t v b _ => visit t; visit v; visit b
    | .mdata _ b => visit b
    | _ => pure ()
  let run : StateM (Std.HashSet Expr × NameHashSet × Array Name) Unit := do
    for e in exprs do
      visit e
  (run.run ({}, {}, #[])).2.2.2

private def expandDeps (env : Environment) (includeProofs : Bool) (n : Name) : Array Name :=
  match env.find? n with
  | none => #[]
  | some (.defnInfo v) => collectExprsConsts env #[v.type, v.value]
  | some (.opaqueInfo v) => collectExprsConsts env #[v.type, v.value]
  | some (.thmInfo v) =>
    if includeProofs then collectExprsConsts env #[v.type, v.value]
    else collectExprsConsts env #[v.type]
  | some (.inductInfo v) => Id.run do
    let mut seen : NameHashSet := {}
    let mut out : Array Name := #[]
    for c in collectExprsConsts env #[v.type] do
      if !seen.contains c then
        seen := seen.insert c
        out := out.push c
    for ctor in v.ctors do
      if !seen.contains ctor then
        seen := seen.insert ctor
        out := out.push ctor
    return out
  | some (.ctorInfo v) =>
    let cs := collectExprsConsts env #[v.type]
    if cs.contains v.induct then cs else cs.push v.induct
  | some (.recInfo v) => Id.run do
    let mut seen : NameHashSet := {}
    let mut out : Array Name := #[]
    for c in collectExprsConsts env #[v.type] ++ v.all.toArray do
      if !seen.contains c then
        seen := seen.insert c
        out := out.push c
    return out
  | some (.axiomInfo v) => collectExprsConsts env #[v.type]
  | some (.quotInfo v) => collectExprsConsts env #[v.type]

private def directRefsForImpact (env : Environment) (matchers : NameHashSet)
    (entryName target : Name) (includeProofs : Bool) (exprs : Array Expr) : MetaM (Array Name) := do
  let mut visited : NameHashSet := {}
  let mut result : Array Name := #[]
  let mut todo : Array Name := collectExprsConsts env exprs
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    if visited.contains n then continue
    visited := visited.insert n
    if n == entryName && n != target then
      continue
    if n == target then
      result := result.push n
    else if inImpactScope env n then
      if ← isCompilerAux env matchers n then
        for dep in expandDeps env includeProofs n do
          if !visited.contains dep then
            todo := todo.push dep
        continue
      result := result.push n
  return result

private def entryExprsForImpact (env : Environment) (entryName : Name) (kind : String)
    (includeProofs : Bool) : Except String (Array Expr) := do
  let some info := env.find? entryName
    | .error "环境中不存在该台账条目"
  match info with
  | .thmInfo t =>
    return if includeProofs then #[t.type, t.value] else #[t.type]
  | .defnInfo d =>
    if d.type != mkSort .zero then
      .error "台账条目既不是定理也不是 Prop 定义"
    else if !includeProofs || kind == "open" then
      return #[d.value]
    else
      let suffix := if kind == "refuted" then "_refuted" else "_proved"
      let proofName := entryName.appendAfter suffix
      match env.find? proofName with
      | some (.thmInfo pt) => return #[d.value, pt.value]
      | _ => .error s!"缺少对应证明定理 {proofName}"
  | _ => .error "台账条目既不是定理也不是 Prop 定义"

private def impact (pfx : String) (specs : Array (String × String × String))
    (locks : Json) (targetStr : String) (includeProofs : Bool) : MetaM Unit := do
  let env ← getEnv
  let mut byName : Std.HashMap String Name := {}
  for (n, _) in env.constants.toList do
    byName := byName.insert n.toString n
  match byName[targetStr]? with
  | none =>
    if (locks.getObjVal? targetStr).isOk then
      for (nameStr, kind, _) in specs do
        match byName[nameStr]? with
        | none => red pfx "IMPACT_MISSING" nameStr "环境中不存在该台账条目"
        | some entryName =>
          match entryExprsForImpact env entryName kind includeProofs with
          | .error msg => red pfx "IMPACT_SHAPE" nameStr msg
          | .ok _ => emit pfx "impact" [toJson nameStr, toJson false, toJson (#[] : Array String)]
    else
      red pfx "IMPACT_UNKNOWN" targetStr "环境中不存在该常量"
  | some target =>
    let matchers := collectMatchers env
    let mut entryRefs : Array (String × Array Name) := #[]
    for (nameStr, kind, _) in specs do
      match byName[nameStr]? with
      | none => red pfx "IMPACT_MISSING" nameStr "环境中不存在该台账条目"
      | some entryName =>
        match entryExprsForImpact env entryName kind includeProofs with
        | .error msg => red pfx "IMPACT_SHAPE" nameStr msg
        | .ok exprs =>
          let refs ← directRefsForImpact env matchers entryName target includeProofs exprs
          entryRefs := entryRefs.push (nameStr, refs)
    let mut expanded : NameHashSet := {}
    let mut revAdj : Std.HashMap Name (Array Name) := {}
    let mut queue : Array Name := #[]
    for (_, refs) in entryRefs do
      for r in refs do
        if !expanded.contains r then
          queue := queue.push r
    let mut head := 0
    while h : head < queue.size do
      let u := queue[head]
      head := head + 1
      if expanded.contains u then continue
      expanded := expanded.insert u
      if inImpactScope env u then
        for v in expandDeps env includeProofs u do
          let prev := revAdj.getD v #[]
          revAdj := revAdj.insert v (prev.push u)
          if !expanded.contains v && inImpactScope env v then
            queue := queue.push v
    let mut reaches : NameHashSet := ({} : NameHashSet).insert target
    let mut revQueue : Array Name := #[target]
    let mut rhead := 0
    while h : rhead < revQueue.size do
      let cur := revQueue[rhead]
      rhead := rhead + 1
      for pred in revAdj.getD cur #[] do
        if !reaches.contains pred then
          reaches := reaches.insert pred
          revQueue := revQueue.push pred
    for (nameStr, refs) in entryRefs do
      let via := refs.filter reaches.contains
      emit pfx "impact" [toJson nameStr, toJson (!via.isEmpty), toJson (sortNames via)]

public unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | ["headers", path] =>
    let pfx ← readPrefix
    headers pfx path
    return 0
  | ["environment", path, lockPath] =>
    let .ok (files : Array String) := fromJson? (← readJson path)
      | throw (IO.userError "无法解码模块清单")
    let mods := files.map String.toName
    Lean.initSearchPath (← Lean.findSysroot)
    -- 显式 loadExts := false 且不启用初始化执行，避免被导入模块在审计进程内执行代码。
    let env := (← Lean.importModules (mods.map fun m => { module := m }) {}
      (loadExts := false) (level := .private)).setExporting false
    -- 在 importModules 完成之后才读取随机前缀并开始输出，隔离任何意外标准输出。
    let pfx ← readPrefix
    let entries := (env.constants.toList.filterMap fun (name, info) => do
      let mod ← owner env name
      if mods.contains mod || (`ChanLab).isPrefixOf (privateToUserName name) then
        some { name, mod, info }
      else none).toArray
    for mod in mods do
      if mod.getRoot == `ChanLab then
        if let some dep := blockedImport env mod then
          red pfx "IMPORT_CLOSURE" mod.toString s!"不得传递导入 {dep}"
    let locks ← readJson lockPath
    let options := maxRecDepth.set (maxHeartbeats.set {} 6000000) 1024
    discard <| (audit pfx entries locks).run'.toIO
      { fileName := "ChanLab 入库", fileMap := default, options } { env }
    emit pfx "done" [toJson mods.size]
    return 0
  | ["impact", entriesPath, modsPath, lockPath, targetStr, proofsFlag] =>
    let .ok (rawSpecs : Array (Array String)) := fromJson? (← readJson entriesPath)
      | throw (IO.userError "无法解码台账条目清单")
    let mut specs : Array (String × String × String) := #[]
    for s in rawSpecs do
      let #[nameStr, kind, modStr] := s
        | throw (IO.userError "台账条目清单每项需要名称、类型与模块")
      specs := specs.push (nameStr, kind, modStr)
    let .ok (modFiles : Array String) := fromJson? (← readJson modsPath)
      | throw (IO.userError "无法解码模块清单")
    let includeProofs := match proofsFlag with
      | "1" => true
      | "0" => false
      | _ => false
    if proofsFlag != "0" && proofsFlag != "1" then
      throw (IO.userError "证明开关须为 0 或 1")
    let mods := modFiles.map String.toName
    Lean.initSearchPath (← Lean.findSysroot)
    let env := (← Lean.importModules (mods.map fun m => { module := m }) {}
      (loadExts := false) (level := .private)).setExporting false
    let pfx ← readPrefix
    let locks ← readJson lockPath
    let options := maxRecDepth.set (maxHeartbeats.set {} 6000000) 1024
    discard <| (impact pfx specs locks targetStr includeProofs).run'.toIO
      { fileName := "ChanLab 影响查询", fileMap := default, options } { env }
    emit pfx "done" [toJson specs.size]
    return 0
  | _ =>
    IO.eprintln "审计程序需由 lab.py 调用"
    return 2
