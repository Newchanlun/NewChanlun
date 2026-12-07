module

public import Lean
public import Auditor.EnvGates
import Auditor.Headers

/-!
源码形状门（#2312 第四片）：只解析、不精化。诚实作者断言，规则与「不防什么」见 `runner/README.md`。

* `shape-plan <模块> <路径> ...`：只解析文件头，按 Lean 模块制的导入规则算出每个文件在真实构建里会加载的
  外部库模块集合（直接导入全部算；经被审模块传下来的只算 `public import`），供运行脚本按集合分组；
  若直接或经公开传递链导入了不在本轮清单内的包内模块，直接报 `SHAPE_IMPORT` 判红。
* `shape --verified <本轮核验清单> --manifest <分组清单>`：只加载这一组钉选库，不加载任何被审模块。
  逐条解析命令；只把作用域命令（`namespace`、`section`、`end`、`open`）交给 Lean 处理以维持解析状态，
  声明、项、战术一律不精化。每条命令的语法树过白名单与禁用清单。
-/

open Lean Elab Command

namespace FM.Shape

/-- 命令白名单（旧 `SourceGates.commandKinds` 原样）。 -/
private def commandKinds : Array Name :=
  #[`Lean.Parser.Command.moduleDoc, `Lean.Parser.Command.namespace, `Lean.Parser.Command.section,
    `Lean.Parser.Command.end, `Lean.Parser.Command.open, `Lean.Parser.Command.variable,
    `Lean.Parser.Command.universe, `Lean.Parser.Command.include, `Lean.Parser.Command.omit,
    `Lean.Parser.Command.in, `Lean.Parser.Command.declaration, `Lean.Parser.Command.mutual,
    `Lean.Parser.Command.set_option, `Lean.Parser.Command.check, `Lean.Parser.Command.attribute,
    `Lean.Parser.Command.deriving]

/-- 声明种类白名单（旧 `SourceGates.declarations` 原样）。 -/
private def declKinds : Array Name :=
  #[`Lean.Parser.Command.definition, `Lean.Parser.Command.theorem, `Lean.Parser.Command.abbrev,
    `Lean.Parser.Command.opaque, `Lean.Parser.Command.example, `Lean.Parser.Command.inductive,
    `Lean.Parser.Command.classInductive, `Lean.Parser.Command.structure,
    `Lean.Parser.Command.instance]

/--
修饰符白名单：`declModifiers` 各槽位里允许出现的语法种类。`meta`、`unsafe`、`partial` 不在名单里
（旧实现把它们列在禁用种类里；`partial` 在源码层一律不许，派生处理器生成的 `partial` 由环境层按证书豁免）。
-/
private def modifierKinds : Array Name :=
  #[`Lean.Parser.Command.docComment, `Lean.Parser.Term.attributes, `Lean.Parser.Command.private,
    `Lean.Parser.Command.public, `Lean.Parser.Command.protected, `Lean.Parser.Command.noncomputable,
    `Lean.Parser.Command.nonrec]

/--
属性白名单（旧 `SourceGates.attributeNames` 原样）。按 Lean `elabAttr` 的取名规则比对：`Attr.simple`
取标识符，其余取语法种类的末段。旧实现先展开属性宏再取名；本门只解析，不展开（见 README 出入表）。
-/
private def attributeNames : Array Name :=
  #[`simp, `ext, `instance, `reducible, `irreducible, `inline, `specialize, `expose, `no_expose,
    `grind, `norm_cast, `push_cast, `refl, `symm, `trans, `gcongrAttr, `mono, `congr, `elab_as_elim,
    `induction_eliminator, `cases_eliminator, `deprecated, `simps, `method_specs]

/-- 派生目标类白名单（旧 `SourceGates.derivingClasses` 原样），比对写出来的标识符（去掉 `_root_`）。 -/
private def derivingClasses : Array Name :=
  #[`DecidableEq, `BEq, `ReflBEq, `LawfulBEq, `Hashable, `Ord, `Repr, `Inhabited, `Nonempty]

/--
点名的禁用清单：给走捷径的作者看的提示，不是防线；漏一个的后果由沙箱与内核重放承担（见 README）。
按表层记号查：占位证明、精化期求值入口、求值命令。
-/
private def forbiddenAtoms : Array String :=
  #["sorry", "admit", "native_decide", "include_str", "eval%", "by_elab", "run_tac", "run_cmd", "run_meta",
    "run_elab", "sudo", "trace", "success_if_fail_with_msg", "#eval", "#eval!", "#exit"]

/-- 没有独有记号的禁用语法种类：项级 `unsafe`（它的记号与修饰符 `unsafe` 相同）。 -/
private def forbiddenKinds : Array Name := #[`Lean.Parser.Term.unsafe]

/-- 可信源码允许设置的普通选项（旧 `SourceGates.allowedOption` 原样）。 -/
private def allowedOption (key : Name) : Bool :=
  [`maxRecDepth, `maxHeartbeats, `synthInstance.maxHeartbeats, `synthInstance.maxSize,
    `match.ignoreUnusedAlts].contains key || (`pp).isPrefixOf key

/-- 受控选项（门 2 的源码部分）。 -/
private def controlledOption (key : Name) : Bool :=
  key == `autoImplicit || key == `relaxedAutoImplicit || (`linter).isPrefixOf key

private partial def idents (stx : Syntax) : Array Name :=
  if stx.isIdent then #[stx.getId.eraseMacroScopes] else stx.getArgs.flatMap idents

/--
凡是首个子节点为 `set_option` 关键字的语法节点都按选项设置处理，不按节点种类列名单：
命令、项、战术、`grind` 内都在此列（旧 `SourceGates.setting` 原样）。
-/
private def setting (stx : Syntax) : Option Name :=
  if stx.getNumArgs ≥ 2 && stx[0].isAtom && stx[0].getAtomVal.trimAscii.copy == "set_option" then
    some (idents stx[1] |>.foldl (· ++ ·) .anonymous)
  else none

private def stripRoot (n : Name) : Name := n.replacePrefix `_root_ .anonymous

/--
旧式配置子句，按记号形状查、不按语法种类列名单（同 `setting`）：节点的前三个子节点依次是记号 `(`、
一个名字以 `config` 结尾的记号或标识符、记号 `:=`。钉选库里实际存在的是核心 `Lean.Parser.Tactic.config`
（`(config := …)`，被 `plausible`、Batteries 的 `congr`／`rcongr` 等复用）、Aesop 的
`(config := …)`／`(simp_config := …)` 子句；前两类的取值在精化期经 `declare_config_elab` 编译求值（独审 r1
甲-1）。新式 `optConfig` 里键为 `config` 的 `valConfigItem` 形状相同，一并判红（上一版也查它）。返回子句名。
-/
private def legacyConfig (stx : Syntax) : Option String :=
  if stx.getNumArgs ≥ 3 && stx[0].isAtom && stx[0].getAtomVal.trimAscii.copy == "(" &&
      stx[2].isAtom && stx[2].getAtomVal.trimAscii.copy == ":=" then
    let key := if stx[1].isAtom then stx[1].getAtomVal.trimAscii.copy
      else if stx[1].isIdent then stx[1].getId.eraseMacroScopes.toString else ""
    if key.endsWith "config" then some key else none
  else none

private def attributeName (attr : Syntax) : Name :=
  if attr.getKind == ``Parser.Attr.simple then attr[0].getId.eraseMacroScopes
  else match attr.getKind with
    | .str _ s => .mkSimple s
    | _ => .anonymous

/-- 一条发现：(语法节点, 规则码, 说明)。 -/
abbrev Issue := Syntax × String × String

/-- Lean 4.36 的可选 docComment 在第 0 槽，原始正文是 commentBody 的首个 atom。
默认匹配把换行换成空格，所以同时检查逐行头和折叠成一行的 ` --- ` 消息分隔符。 -/
private def guardExpectsDiagnostic (stx : Syntax) : Bool :=
  let body := stx[0][0][1][0].getAtomVal
  let diagnostic (s : String) :=
    let line := s.trimAsciiStart.copy
    line.startsWith "warning:" || line.startsWith "error:"
  (body.splitOn "\n").any diagnostic ||
    ((body.replace "⏎\n" "\n" |>.replace "\n" " ").splitOn " --- ").any diagnostic

/--
对一条命令的语法树做白名单与禁用检查。`command` 为真时该节点处于命令位置（顶层、`in` 两侧、`mutual` 内、
`#guard_msgs` 内）；`guarded` 为真时处于 `#guard_msgs` 之内。
-/
private partial def inspect (mod : Name) (stx : Syntax) (command guarded : Bool) : Array Issue := Id.run do
  let kind := stx.getKind
  let final := (`Chan.Final).isPrefixOf mod
  let mut issues := #[]
  if command then
    let ok := commandKinds.contains kind ||
      (final && (kind == `Lean.guardMsgsCmd || kind == `Lean.Parser.Command.printAxioms))
    if !ok then issues := issues.push (stx, "SHAPE_COMMAND", s!"命令不在白名单：{kind}")
    if !guarded && kind == `Lean.Parser.Command.printAxioms then
      issues := issues.push (stx, "SHAPE_GUARD_MSGS", "#print axioms 只许出现在 #guard_msgs 内")
    if guarded && ![`Lean.Parser.Command.check, `Lean.Parser.Command.printAxioms].contains kind then
      issues := issues.push (stx, "SHAPE_GUARD_MSGS", s!"#guard_msgs 内只许 #check 与 #print axioms：{kind}")
  if kind == `Lean.guardMsgsCmd && !stx[2].isNone then
    issues := issues.push (stx, "SHAPE_GUARD_MSGS", "#guard_msgs 只许不带规格的精确匹配写法")
  if kind == `Lean.guardMsgsCmd && guardExpectsDiagnostic stx then
    issues := issues.push (stx, "SHAPE_GUARD_MSGS", "#guard_msgs 不得匹配 warning: 或 error: 消息")
  if kind == `Lean.Parser.Command.declaration && !declKinds.contains stx[1].getKind then
    issues := issues.push (stx[1], "SHAPE_DECL", s!"声明不在白名单：{stx[1].getKind}")
  if kind == `Lean.Parser.Command.declModifiers then
    for slot in stx.getArgs do
      unless slot.isNone do
        let k := if slot.getKind == nullKind then slot[0].getKind else slot.getKind
        unless modifierKinds.contains k do
          issues := issues.push (slot, "SHAPE_MODIFIER", s!"修饰符不在白名单：{k}")
  if kind == `Lean.Parser.Command.section && !stx[0][3].isNone then
    issues := issues.push (stx, "SHAPE_MODIFIER", "禁止 meta section")
  if forbiddenKinds.contains kind then
    issues := issues.push (stx, "SHAPE_FORBIDDEN", s!"禁用语法：{kind}")
  if stx.isAtom && forbiddenAtoms.contains stx.getAtomVal.trimAscii.copy then
    issues := issues.push (stx, "SHAPE_FORBIDDEN", s!"禁用记号：{stx.getAtomVal.trimAscii}")
  if stx.isIdent && stripRoot stx.getId.eraseMacroScopes == `sorryAx then
    issues := issues.push (stx, "SHAPE_FORBIDDEN", "禁用标识符：sorryAx")
  if let some key := setting stx then
    if controlledOption key then
      issues := issues.push (stx, "SHAPE_OPTION_CONTROLLED", s!"禁止设置受控选项 {key}")
    else if !allowedOption key then
      issues := issues.push (stx, "SHAPE_OPTION", s!"选项不在白名单：{key}")
  -- 战术配置：`+native`、`(native := …)` 不许；旧式配置子句见 `legacyConfig`。
  if let some key := legacyConfig stx then
    issues := issues.push (stx, "SHAPE_FORBIDDEN", s!"禁用旧式配置子句 ({key} := …)")
  match kind with
  | .str _ "posConfigItem" | .str _ "negConfigItem" =>
    if stx[1].getId.eraseMacroScopes == `native then
      issues := issues.push (stx, "SHAPE_FORBIDDEN", "禁用配置项 native")
  | .str _ "valConfigItem" =>
    if stx[1].getId.eraseMacroScopes == `native then
      issues := issues.push (stx, "SHAPE_FORBIDDEN", "禁用配置项 native")
  | _ => pure ()
  if kind == ``Parser.Term.attrInstance then
    let name := attributeName stx[1]
    unless attributeNames.contains name do
      issues := issues.push (stx, "SHAPE_ATTRIBUTE", s!"属性不在白名单：{name}")
  if kind == `Lean.Parser.Command.eraseAttr && !attributeNames.contains stx[1].getId.eraseMacroScopes then
    issues := issues.push (stx, "SHAPE_ATTRIBUTE", s!"属性不在白名单：{stx[1].getId}")
  if kind == `Lean.Parser.Command.derivingClass then
    let target := stx[1]
    unless target.isIdent && derivingClasses.contains (stripRoot target.getId.eraseMacroScopes) do
      issues := issues.push (stx, "SHAPE_DERIVING", s!"派生目标类不在白名单：{target}")
  -- 复合命令内仍按命令验白名单，不能用 in、mutual 或 #guard_msgs 藏命令。
  for i in [:stx.getArgs.size] do
    let child := stx[i]
    if kind == `Lean.Parser.Command.mutual && i == 1 then
      for cmd in child.getArgs do issues := issues ++ inspect mod cmd true guarded
    else if kind == `Lean.guardMsgsCmd && i == 4 then
      issues := issues ++ inspect mod child true true
    else
      let nested := kind == `Lean.Parser.Command.in && (i == 0 || i == 2)
      issues := issues ++ inspect mod child nested guarded
  return issues

private partial def collect (p : Syntax → Bool) (stx : Syntax) : Array Syntax :=
  (if p stx then #[stx] else #[]) ++ stx.getArgs.flatMap (collect p)

/-- 旧门 15 源码层的判据（`SourceGates.exposure` 原样）：`@[expose] public section`。 -/
private def exposure (stx : Syntax) : Bool :=
  stx.getKind == `Lean.Parser.Command.section &&
    stx[0][0].getArgs.any (fun a => a.isAtom && a.getAtomVal == "expose") &&
    stx[0][1][0].getAtomVal == "public"

/-- 维持解析状态所需的作用域命令；只有它们交给 Lean 处理。 -/
private def scopeKinds : Array Name :=
  #[`Lean.Parser.Command.namespace, `Lean.Parser.Command.section, `Lean.Parser.Command.end,
    `Lean.Parser.Command.open]

/--
只处理作用域命令。被审命名空间在库环境里不存在，`open` 整条失败时逐个名字重试并忽略失败；其余失败也
忽略（真实构建会报同一处错，由第 6 步判红）。
-/
private def scopeElab (cmd : Syntax) : CommandElabM Unit := do
  try elabCommand cmd
  catch _ =>
    if cmd.getKind == `Lean.Parser.Command.open then
      let decl := cmd[1]
      let (isScoped, ids) :=
        if decl.getKind == `Lean.Parser.Command.openSimple then (false, decl[0].getArgs)
        else if decl.getKind == `Lean.Parser.Command.openScoped then (true, decl[1].getArgs)
        else (false, #[])
      for id in ids do
        let id : Ident := ⟨id⟩
        let one ← if isScoped then `(open scoped $id:ident) else `(open $id:ident)
        try elabCommand one catch _ => pure ()

private structure Result where
  commands : Nat := 0
  issues : Array (Nat × String × String) := #[]
  derives : Array (Position × Position) := #[]
  exposes : Bool := false

private def walk (ctx : Parser.InputContext) (mod : Name) : Frontend.FrontendM Result := do
  let mut r : Result := {}
  let line (s : Syntax) (fallback : Syntax) :=
    (ctx.fileMap.toPosition (s.getPos?.getD (fallback.getPos?.getD 0))).line
  repeat
    Frontend.updateCmdPos
    let state ← Frontend.getCommandState
    let ps ← Frontend.getParserState
    let scope := state.scopes.head!
    let (cmd, next, msgs) := Parser.parseCommand ctx
      { env := state.env, options := scope.opts, currNamespace := scope.currNamespace,
        openDecls := scope.openDecls } ps {}
    if msgs.hasErrors then
      let some m := msgs.toList.find? (·.severity == .error) | break
      r := { r with issues := r.issues.push (m.pos.line, "SHAPE_PARSE", s!"解析失败：{← m.data.toString}") }
      break
    if cmd.getKind == ``Parser.Command.eoi then break
    -- 同一处的同一条发现只报一次（`choice` 节点的几个候选会各带一份同样的记号）。
    let found := (inspect mod cmd true false).foldl (init := #[]) fun acc (s, c, d) =>
      if acc.any (fun (s', c', d') => c == c' && d == d' && s.getPos? == s'.getPos?) then acc
      else acc.push (s, c, d)
    let spans := (collect (·.getKind == `Lean.Parser.Command.derivingClass) cmd).filterMap fun c => do
      return (ctx.fileMap.toPosition (← c.getPos?), ctx.fileMap.toPosition (← c.getTailPos?))
    r := { r with commands := r.commands + 1, exposes := r.exposes || exposure cmd,
                  derives := r.derives ++ spans,
                  issues := r.issues ++ found.map fun (s, c, d) => (line s cmd, c, d) }
    Frontend.setParserState next
    -- `#exit` 与文件头之后的 `import` 是终止命令，已经按命令白名单判红；Lean 在这里也停止处理。
    if Parser.isTerminalCommand cmd then break
    if scopeKinds.contains cmd.getKind then
      Frontend.runCommandElabM (scopeElab cmd)
  return r

private def readHeader (path : String) :
    IO (Parser.InputContext × HeaderSyntax × Parser.ModuleParserState × MessageLog) := do
  let ctx := Parser.mkInputContext (← IO.FS.readFile path) path
  let (header, ps, msgs) ← Parser.parseHeader ctx
  if msgs.hasErrors then throw (IO.userError s!"{path}: 文件头解析失败（第 4 步应已判红）")
  return (ctx, header, ps, msgs)

/-- 两趟非递归 Kosaraju，只遍历被审模块之间的公开导入边；分量按拓扑序编号。 -/
private def publicComponents (headers : Std.HashMap Name (Array Import)) :
    Array (Array Name) × Std.HashMap Name Nat := Id.run do
  let mut reverseEdges : Std.HashMap Name (List Name) := {}
  for (mod, imports) in headers do
    for imp in imports do
      if imp.isExported && headers.contains imp.module then
        reverseEdges := reverseEdges.insert imp.module (mod :: reverseEdges.getD imp.module [])
  let mut seen : NameHashSet := {}
  let mut finished : Array Name := #[]
  for (mod, _) in headers do
    if seen.contains mod then continue
    let mut todo := #[(mod, false)]
    while h : todo.size > 0 do
      let (cur, leaving) := todo.back
      todo := todo.pop
      if leaving then
        finished := finished.push cur
      else if !seen.contains cur then
        seen := seen.insert cur
        todo := todo.push (cur, true)
        for imp in headers.getD cur #[] do
          if imp.isExported && headers.contains imp.module then
            todo := todo.push (imp.module, false)

  let mut components := #[]
  let mut componentOf : Std.HashMap Name Nat := {}
  for mod in finished.reverse do
    if componentOf.contains mod then continue
    let id := components.size
    let mut members := #[]
    let mut todo := #[mod]
    componentOf := componentOf.insert mod id
    while h : todo.size > 0 do
      let cur := todo.back
      todo := todo.pop
      members := members.push cur
      for next in reverseEdges.getD cur [] do
        unless componentOf.contains next do
          componentOf := componentOf.insert next id
          todo := todo.push next
    components := components.push members
  return (components, componentOf)

/-- 一个分量整体缓存公开传递的外部库与缺失包内导入；不在被审清单内的模块是叶节点。 -/
private def publicLibraries (headers : Std.HashMap Name (Array Import))
    (components : Array (Array Name)) (componentOf : Std.HashMap Name Nat) :
    Array NameSet × Array NameSet := Id.run do
  let mut exportedLibs := Array.replicate components.size ({} : NameSet)
  let mut exportedMissing := Array.replicate components.size ({} : NameSet)
  for offset in [:components.size] do
    let id := components.size - 1 - offset
    let mut libs : NameSet := {}
    let mut missing : NameSet := {}
    let mut seen : Std.HashSet Nat := {}
    for mod in components[id]! do
      for imp in headers.getD mod #[] do
        unless imp.isExported do continue
        match componentOf[imp.module]? with
        | none =>
          if FM.packageRoots.contains imp.module.getRoot then
            missing := missing.insert imp.module
          else
            libs := libs.insert imp.module
        | some dep =>
          if dep != id && !seen.contains dep then
            seen := seen.insert dep
            libs := Std.TreeSet.union libs exportedLibs[dep]!
            missing := Std.TreeSet.union missing exportedMissing[dep]!
    exportedLibs := exportedLibs.set! id libs
    exportedMissing := exportedMissing.set! id missing
  return (exportedLibs, exportedMissing)

/--
一个文件在真实构建里会加载的外部库模块（不含 `Init`），以及缺失的包内导入。真实构建按模块制加载
（`Lean.importModulesCore`）：文件自己的直接导入全部加载；被审模块 `B` 只以「私有」级别被加载，
它的导入里只有 `public import` 继续往下传。
-/
private def libraries (imports : Array Import) (componentOf : Std.HashMap Name Nat)
    (exportedLibs exportedMissing : Array NameSet) : Array Name × Array Name := Id.run do
  let mut libs : NameSet := {}
  let mut missing : NameSet := {}
  let mut seen : Std.HashSet Nat := {}
  for imp in imports do
    match componentOf[imp.module]? with
    | none =>
      if FM.packageRoots.contains imp.module.getRoot then
        missing := missing.insert imp.module
      else
        libs := libs.insert imp.module
    | some dep =>
      unless seen.contains dep do
        seen := seen.insert dep
        libs := Std.TreeSet.union libs exportedLibs[dep]!
        missing := Std.TreeSet.union missing exportedMissing[dep]!
  return (libs.toArray.qsort Name.lt, missing.toArray.qsort Name.lt)

/-- `shape-plan <模块> <路径> ...`：每个文件一行 `["plan", 路径, 模块, [外部库模块, ...]]`；
    缺失包内导入另写 `["finding", "shape-plan", 路径, "1", "SHAPE_IMPORT", 说明]` 并判红。 -/
public def plan (args : List String) : IO UInt32 := do
  let files ← FM.fileArgs args
  let mut headers : Std.HashMap Name (Array Import) := {}
  for (mod, path) in files do
    let name := mod.toName
    if headers.contains name then
      throw (IO.userError s!"形状计划清单存在重复模块：{mod}")
    let (_, header, _, _) ← readHeader path
    headers := headers.insert name (header.imports false)
  let (components, componentOf) := publicComponents headers
  let (exportedLibs, exportedMissing) := publicLibraries headers components componentOf
  let mut red := false
  for (mod, path) in files do
    let (libs, missing) := libraries (headers.getD mod.toName #[]) componentOf exportedLibs exportedMissing
    IO.println <| (Json.arr #[toJson "plan", toJson path, toJson mod,
      toJson (libs.map (·.toString))]).compress
    unless missing.isEmpty do
      red := true
      emitFinding "shape-plan" path "1" "SHAPE_IMPORT" s!"包内不存在这些模块：{(missing.map (·.toString)).toList}"
  IO.println <| (Json.arr #[toJson "result", toJson "shape-plan", toJson (if red then "red" else "green"),
    toJson files.length]).compress
  return if red then 1 else 0

-- Lean 的 pathExists/isDir 会把所有 I/O 错误折成 false；仅 ENOENT 表示可以继续查找。
private def metadataIfPresent (path : System.FilePath) : IO (Option IO.FS.Metadata) := do
  match ← path.metadata.toBaseIO with
  | .ok metadata => return some metadata
  | .error (.noFileOrDirectory ..) =>
    -- 悬空链接也是坏缓存，不是一个从未存在的模块。
    match ← path.symlinkMetadata.toBaseIO with
    | .error (.noFileOrDirectory ..) => return none
    | .error err => throw err
    | .ok _ => throw (IO.userError s!"缓存路径不可达：{path}")
  | .error err => throw err

/-- 与 Lean 的 .olean 查找顺序相同，保留实际的 I/O 错误。 -/
private def cachedOLean (search : SearchPath) (mod : Name) : IO (Option System.FilePath) := do
  unless FM.validModuleName mod do
    throw (IO.userError s!"缓存中的导入名不能映射为模块路径：{mod}")
  for dir in search do
    let root := dir / mod.getRoot.toString (escape := false)
    if (← metadataIfPresent root).any (·.type == .dir) ||
        (← metadataIfPresent (root.addExtension "olean")).isSome then
      let path := modToFilePath dir mod "olean"
      if let some metadata ← metadataIfPresent path then
        unless metadata.type == .file do
          throw (IO.userError s!"预编译文件不是普通文件：{path}")
        let _ ← IO.FS.Handle.mk path .read
        return some path
      return none
  return none

private def toolchainRoots : List Name := [`Init, `Std, `Lean, `Lake]

private structure VerifiedModule where
  path : String
  files : Std.HashMap String String

private def artifactSuffixes : List String :=
  [".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"]

private def companionSuffixes : List String :=
  [".olean.private", ".olean.server", ".ir", ".ir.sig"]

private def isSha256Hex (s : String) : Bool :=
  s.utf8ByteSize == 64 && s.toList.all fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- 纯 Lean FIPS 180-4 SHA-256（供核验清单比对主 `.olean` 与全部伴生产物的内容摘要，纯寄存器尾递归无热路径装箱）。 -/
private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

@[inline] private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] private def readBE32 (b : ByteArray) (i : USize) : UInt32 :=
  (b.get! i.toNat).toUInt32 <<< 24 |||
  (b.get! (i + 1).toNat).toUInt32 <<< 16 |||
  (b.get! (i + 2).toNat).toUInt32 <<< 8 |||
  (b.get! (i + 3).toNat).toUInt32

@[inline] private def sha256StepW (w0 w1 w9 w14 : UInt32) : UInt32 :=
  let s0 := rotr32 w1 7 ^^^ rotr32 w1 18 ^^^ (w1 >>> 3)
  let s1 := rotr32 w14 17 ^^^ rotr32 w14 19 ^^^ (w14 >>> 10)
  w0 + s0 + w9 + s1

private partial def sha256Compress (i : USize)
    (a b c d e f g h : UInt32)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32)
    (msg : ByteArray) (off stop : USize)
    (h0 h1 h2 h3 h4 h5 h6 h7 : UInt32) : ByteArray :=
  if i == 64 then
    let h0 := h0 + a; let h1 := h1 + b; let h2 := h2 + c; let h3 := h3 + d
    let h4 := h4 + e; let h5 := h5 + f; let h6 := h6 + g; let h7 := h7 + h
    let off := off + 64
    if off >= stop then
      let pushU32 (arr : ByteArray) (x : UInt32) : ByteArray :=
        arr.push ((x >>> 24) &&& 0xff).toUInt8
           |>.push ((x >>> 16) &&& 0xff).toUInt8
           |>.push ((x >>> 8) &&& 0xff).toUInt8
           |>.push (x &&& 0xff).toUInt8
      pushU32 (pushU32 (pushU32 (pushU32 (pushU32 (pushU32 (pushU32
        (pushU32 (ByteArray.emptyWithCapacity 32) h0) h1) h2) h3) h4) h5) h6) h7
    else
      sha256Compress 0 h0 h1 h2 h3 h4 h5 h6 h7
        (readBE32 msg off) (readBE32 msg (off + 4)) (readBE32 msg (off + 8)) (readBE32 msg (off + 12))
        (readBE32 msg (off + 16)) (readBE32 msg (off + 20)) (readBE32 msg (off + 24)) (readBE32 msg (off + 28))
        (readBE32 msg (off + 32)) (readBE32 msg (off + 36)) (readBE32 msg (off + 40)) (readBE32 msg (off + 44))
        (readBE32 msg (off + 48)) (readBE32 msg (off + 52)) (readBE32 msg (off + 56)) (readBE32 msg (off + 60))
        msg off stop h0 h1 h2 h3 h4 h5 h6 h7
  else
    let k := sha256K[i.toNat]!
    let s1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let t1 := h + s1 + ch + k + w0
    let s0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t2 := s0 + maj
    let wn := sha256StepW w0 w1 w9 w14
    sha256Compress (i + 1) (t1 + t2) a b c (d + t1) e f g
      w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 wn
      msg off stop h0 h1 h2 h3 h4 h5 h6 h7

private def sha256Hex (data : ByteArray) : String := Id.run do
  let bitLen : UInt64 := data.size.toUInt64 * 8
  let mut msg := data.push 0x80
  while msg.size % 64 != 56 do
    msg := msg.push 0
  for shift in [56, 48, 40, 32, 24, 16, 8, 0] do
    msg := msg.push ((bitLen >>> shift.toUInt64) &&& 0xff).toUInt8
  let stop := msg.size.toUSize
  let h0 : UInt32 := 0x6a09e667; let h1 : UInt32 := 0xbb67ae85
  let h2 : UInt32 := 0x3c6ef372; let h3 : UInt32 := 0xa54ff53a
  let h4 : UInt32 := 0x510e527f; let h5 : UInt32 := 0x9b05688c
  let h6 : UInt32 := 0x1f83d9ab; let h7 : UInt32 := 0x5be0cd19
  let digest := sha256Compress 0 h0 h1 h2 h3 h4 h5 h6 h7
    (readBE32 msg 0) (readBE32 msg 4) (readBE32 msg 8) (readBE32 msg 12)
    (readBE32 msg 16) (readBE32 msg 20) (readBE32 msg 24) (readBE32 msg 28)
    (readBE32 msg 32) (readBE32 msg 36) (readBE32 msg 40) (readBE32 msg 44)
    (readBE32 msg 48) (readBE32 msg 52) (readBE32 msg 56) (readBE32 msg 60)
    msg 0 stop h0 h1 h2 h3 h4 h5 h6 h7
  let hex (n : UInt8) : Char := if n < 10 then Char.ofNat (48 + n.toNat) else Char.ofNat (87 + n.toNat)
  let mut out : Array Char := Array.mkEmpty 64
  for i in [:32] do
    let b := digest.get! i
    out := out.push (hex (b >>> 4)) |>.push (hex (b &&& 0xf))
  return String.ofList out.toList

private def expectedToolchainReal (sysroot : String) (mod : Name) : IO String := do
  unless FM.validModuleName mod do
    throw (IO.userError s!"非法模块名：{mod}")
  let expected := Lean.modToFilePath (System.FilePath.mk sysroot / "lib" / "lean") mod "olean"
  return (← IO.FS.realPath expected).toString

private def checkResolved (sysroot : String)
    (checkExternal : String → String → IO (Option (Std.HashMap String String)))
    (mod : Name) (path : System.FilePath) : IO (String × Option (Std.HashMap String String)) := do
  unless FM.validModuleName mod do
    throw (IO.userError s!"非法模块名：{mod}")
  let real := (← IO.FS.realPath path).toString
  if toolchainRoots.contains mod.getRoot then
    let expectedReal ← expectedToolchainReal sysroot mod
    unless real == expectedReal do
      throw (IO.userError s!"工具链模块 {mod} 的缓存路径 {real} 与预期工具链产物 {expectedReal} 不符")
    return (real, none)
  else
    let files ← checkExternal mod.toString real
    return (real, files)

private def expectVerified (verified : Std.HashMap String VerifiedModule) (lib real : String) :
    IO (Option (Std.HashMap String String)) := do
  let some entry := verified[lib]?
    | throw (IO.userError s!"非工具链模块 {lib} 的缓存未经本轮 Lake 核验：{real}")
  unless entry.path == real do
    throw (IO.userError s!"非工具链模块 {lib} 的缓存未经本轮 Lake 核验（路径不符）：{real}")
  return some entry.files

private def oleanHeader : ByteArray := Id.run do
  let padded (s : String) (width : Nat) :=
    s.toUTF8 ++ ByteArray.mk (Array.replicate (width - s.utf8ByteSize) 0)
  return ("olean".toUTF8.push 2 |>.push 1) ++ padded Lean.versionString 33 ++ padded Lean.githash 41

private def checkModuleHeader (path : System.FilePath) : IO Unit := do
  let handle ← IO.FS.Handle.mk path .read
  unless (← handle.read oleanHeader.size.toUSize).data == oleanHeader.data do
    throw (IO.userError s!"预编译产物魔数、Lean 版本或 githash 与工具链不符：{path}")

private def readVerifiedArtifactBytes (path : System.FilePath) (want : String) (label : String) : IO ByteArray := do
  let bytes ← IO.FS.readBinFile path
  unless bytes.size >= oleanHeader.size && (bytes.extract 0 oleanHeader.size).data == oleanHeader.data do
    throw (IO.userError s!"预编译产物魔数、Lean 版本或 githash 与工具链不符：{path}")
  unless sha256Hex bytes == want do
    throw (IO.userError s!"{label}内容摘要与核验清单不符：{path}")
  return bytes

private def prepareSnapshotPath (snapDir : System.FilePath) (snapReal : String) (mod : Name) :
    IO (System.FilePath × String) := do
  let dst := Lean.modToFilePath snapDir mod "olean"
  if let some parent := dst.parent then
    IO.FS.createDirAll parent
    let parentReal := (← IO.FS.realPath parent).toString
    unless parentReal == snapReal || parentReal.startsWith (snapReal ++ "/") do
      throw (IO.userError s!"快照路径越界：{dst}")
  if (← metadataIfPresent dst).isSome then
    throw (IO.userError s!"快照目标已存在（可能存在大小写冲突或重复模块）：{dst}")
  let some dstStem := dst.toString.dropSuffix? ".olean"
    | throw (IO.userError s!"快照路径不以 .olean 结尾：{dst}")
  return (dst, dstStem.toString)

/-- 启用初始化器与环境扩展前，核验主 `.olean` 及全部伴生产物（`.olean.private`、`.olean.server`、`.ir`、`.ir.sig`）
    的路径一致性、工具链头，以及对外部模块而言与受信核验清单逐文件的精确存在集合与 SHA-256 摘要。
    传入 `stage` 时，把本次通过 SHA-256 核验的内存字节直接写入进程私有快照目录，后续导入只读该快照，消除共享缓存 TOCTOU。 -/
private def checkModuleArtifacts (mod : Name) (path : System.FilePath) (real : String)
    (expectedFiles : Option (Std.HashMap String String))
    (stage : Option (IO (System.FilePath × String))) : IO System.FilePath := do
  let some stem := path.toString.dropSuffix? ".olean"
    | throw (IO.userError s!"预编译模块路径不以 .olean 结尾：{path}")
  let some realStem := real.dropSuffix? ".olean"
    | throw (IO.userError s!"预编译模块真实路径不以 .olean 结尾：{real}")
  let stem := stem.toString
  let realStem := realStem.toString
  let (readOlean, snapStem?) ← match expectedFiles with
    | some files =>
      let some want := files[".olean"]?
        | throw (IO.userError s!"核验清单缺少主 .olean 摘要：{path}")
      let bytes ← readVerifiedArtifactBytes path want "主 .olean "
      match stage with
      | some getSnap =>
        let (snapDir, snapReal) ← getSnap
        let (dst, dstStem) ← prepareSnapshotPath snapDir snapReal mod
        IO.FS.writeBinFile dst bytes
        pure (dst, some dstStem)
      | none =>
        pure (path, none)
    | none =>
      checkModuleHeader path
      pure (path, none)
  for suf in companionSuffixes do
    let compPath := System.FilePath.mk (stem ++ suf)
    match ← metadataIfPresent compPath with
    | some metadata =>
      unless metadata.type == .file do
        throw (IO.userError s!"伴生产物不是普通文件：{compPath}")
      let compReal := (← IO.FS.realPath compPath).toString
      unless compReal == realStem ++ suf do
        throw (IO.userError s!"伴生产物 {compPath} 解析为 {compReal}，与主产物 {real} 不一致")
      match expectedFiles with
      | some files =>
        let some want := files[suf]?
          | throw (IO.userError s!"伴生产物未经核验清单登记：{compPath}")
        let bytes ← readVerifiedArtifactBytes compPath want "伴生产物"
        if let some dstStem := snapStem? then
          IO.FS.writeBinFile (System.FilePath.mk (dstStem ++ suf)) bytes
      | none =>
        checkModuleHeader compPath
    | none =>
      if let some files := expectedFiles then
        if files.contains suf then
          throw (IO.userError s!"核验清单登记的伴生产物缺失：{compPath}")
      else
        let realComp := System.FilePath.mk (realStem ++ suf)
        if let some realMeta ← metadataIfPresent realComp then
          unless realMeta.type == .file do
            throw (IO.userError s!"工具链伴生产物不是普通文件：{realComp}")
          checkModuleHeader realComp
  return readOlean

/-- 只读取主 .olean 的导入表并核验全部伴生产物；不导入环境、不运行初始化器。
    传递层保守遍历所有公开、私有与 meta 边，覆盖形状解析及后续构建的加载级别。 -/
private def walkClosure (search : SearchPath) (sysroot : String)
    (checkExternal : String → String → IO (Option (Std.HashMap String String)))
    (libs : List String) (allowMissingEntry : Bool)
    (visit : Name → System.FilePath → String → IO Unit)
    (stage : Option (IO (System.FilePath × String)) := none) : IO Unit := do
  let mut todo := #[((`Init : Name), true)] ++ libs.toArray.map (fun lib => (lib.toName, !allowMissingEntry))
  let mut seen : NameHashSet := {}
  let mut cursor := 0
  while h : cursor < todo.size do
    let (mod, required) := todo[cursor]
    cursor := cursor + 1
    if seen.contains mod then continue
    if FM.packageRoots.contains mod.getRoot then
      throw (IO.userError s!"包内模块 {mod} 不能作为外部缓存模块加载")
    let some path ← cachedOLean search mod
      | if required then throw (IO.userError s!"传递导入 {mod} 缺少预编译 .olean") else continue
    let (real, expectedFiles) ← checkResolved sysroot checkExternal mod path
    visit mod path real
    let readPath ← checkModuleArtifacts mod path real expectedFiles stage
    let (data, _) ← Lean.readModuleData readPath
    seen := seen.insert mod
    for imp in data.imports do
      unless seen.contains imp.module do
        todo := todo.push (imp.module, true)

private def libraryMissing (search sources : SearchPath) (sysroot : String)
    (verified : Std.HashMap String VerifiedModule) (lib : String) : IO Bool := do
  let mod := lib.toName
  if !FM.validModuleName mod || FM.packageRoots.contains mod.getRoot then
    return true
  if let some path ← cachedOLean search mod then
    let _ ← checkResolved sysroot (expectVerified verified) mod path
    return false
  if verified.contains lib then
    throw (IO.userError s!"本轮 Lake 已核验的模块 {lib} 不在形状搜索路径中")
  let isToolchain := toolchainRoots.contains mod.getRoot
  let leanSrc := System.FilePath.mk sysroot / "src" / "lean"
  let checkSources :=
    if isToolchain then
      if sources.isEmpty then [leanSrc / "lake", leanSrc] else sources ++ [leanSrc / "lake", leanSrc]
    else sources
  if !isToolchain && checkSources.isEmpty then
    throw (IO.userError s!"CACHE_LAYOUT: 未设置 LEAN_SRC_PATH，无法确认外部模块 {mod} 是否存在")
  let mut knownRoot := false
  for root in checkSources do
    let path := modToFilePath root mod "lean"
    if (← metadataIfPresent path).isSome then
      throw (IO.userError s!"CACHE_MISSING: {mod} 有源码 {path}，缺少预编译 .olean")
    if !knownRoot then
      let top := root / mod.getRoot.toString (escape := false)
      knownRoot := (← metadataIfPresent top).any (·.type == .dir) ||
        (← metadataIfPresent (top.addExtension "lean")).any (·.type == .file)
  if !knownRoot then
    let kind := if isToolchain then "工具链源码根" else "钉选源码根"
    throw (IO.userError s!"CACHE_LAYOUT: 无法确定 {mod.getRoot} 的{kind}，不能判定 {mod} 是否存在")
  return true

private def packagesFault (err : IO.Error) (command : String := "shape") : IO UInt32 := do
  IO.println <| (Json.arr #[toJson "fault", toJson command, toJson "PACKAGES", toJson err.toString]).compress
  return 2

public def closure (args : List String) : IO UInt32 := do
  let ["--manifest", file] := args | throw (IO.userError "形状闭包需要一份清单")
  let value ← FM.readManifest file
  let .ok libs := value.getObjVal? "libs" | throw (IO.userError "形状闭包缺 libs")
  let .ok caches := value.getObjVal? "caches" | throw (IO.userError "形状闭包缺 caches")
  let libs := (← FM.manifestStrings libs).toList
  let caches ← FM.manifestStrings caches
  let caches ← caches.mapM fun raw => do
    let mut root := raw
    while root.endsWith "/" do
      root := (root.dropSuffix "/").toString
    unless raw.startsWith "/" && !root.isEmpty do
      throw (IO.userError s!"形状闭包 caches 含无效绝对根目录：{raw}")
    pure root
  let rows ← IO.mkRef (#[] : Array Json)
  let result ← (do
    let search ← searchPathRef.get
    let sysroot := (← IO.FS.realPath (← Lean.findSysroot)).toString
    walkClosure search sysroot (fun lib real => do
      unless caches.any (fun root => real.startsWith (root ++ "/")) do
        throw (IO.userError s!"非工具链模块 {lib} 的缓存不在 Lake 缓存目录：{real}")
      return none)
      libs true (fun mod path real => rows.modify (·.push (Json.arr #[
        toJson "module", toJson mod.toString, toJson path.toString, toJson real])))).toBaseIO
  if let .error err := result then return ← packagesFault err "shape-closure"
  for row in ← rows.get do
    IO.println row.compress
  IO.println <| (Json.arr #[toJson "result", toJson "shape-closure", toJson "green", toJson libs.length]).compress
  return 0

/--
形状审计：分组清单通过 `--manifest` 传入，闭包核验表通过 `--verified` 共用。
仅工具链手工调试可用 `shape <库模块>... -- <模块> <路径> ...`。每个文件一行 `["file", 路径, 模块, 命令数]`；每个派生目标类语法节点
一行 `["derive", 路径, 模块, 起行, 起列, 止行, 止列]`；发现一行 `["finding", "shape", 路径, 行号, 红码, 说明]`；
最后 `["result", "shape", 判定, 文件数]`。依赖缓存故障只写 `["fault", "shape", "PACKAGES", 说明]` 并退 2。
-/
public unsafe def shape (args : List String) : IO UInt32 := do
  let (libs, files, verified) ← match args with
    | ["--verified", shared, "--manifest", file] => do
      let value ← FM.readManifest file
      let bad := IO.userError "形状分组清单只接受 libs 和 files"
      let .ok obj := value.getObj? | throw bad
      let .ok libs := value.getObjVal? "libs" | throw bad
      let .ok files := value.getObjVal? "files" | throw bad
      unless obj.toList.length == 2 do throw bad
      let libs := (← FM.manifestStrings libs).toList
      let badPaths := IO.userError "形状核验清单必须由非空模块名映射到 {path, files}（含主 .olean 与伴生产物 SHA-256 摘要）"
      let .ok entries := (← FM.readManifest shared).getObj? | throw badPaths
      let mut verified : Std.HashMap String VerifiedModule := {}
      for (name, json) in entries.toList do
        let .ok entryObj := json.getObj? | throw badPaths
        let .ok pathJson := json.getObjVal? "path" | throw badPaths
        let .ok filesJson := json.getObjVal? "files" | throw badPaths
        let .ok path := pathJson.getStr? | throw badPaths
        let .ok filesObj := filesJson.getObj? | throw badPaths
        unless !name.isEmpty && entryObj.toList.length == 2 && path.startsWith "/" && path.endsWith ".olean" do
          throw badPaths
        let mut digestMap : Std.HashMap String String := {}
        for (suf, dJson) in filesObj.toList do
          let .ok digest := dJson.getStr? | throw badPaths
          unless artifactSuffixes.contains suf && isSha256Hex digest do throw badPaths
          digestMap := digestMap.insert suf digest
        unless digestMap.contains ".olean" do throw badPaths
        verified := verified.insert name { path, files := digestMap }
      pure (libs, ← FM.manifestFiles files, verified)
    | _ => do
      if args.contains "--manifest" || args.contains "--verified" then
        throw (IO.userError "形状审计需要 --verified <核验清单> --manifest <分组清单>")
      let (libs, rest) := args.span (· != "--")
      if rest.isEmpty then throw (IO.userError "shape 缺少 --")
      pure (libs, ← FM.fileArgs (rest.drop 1), {})
  -- 与 `HeaderSyntax.imports` 给非 prelude 文件补的隐式导入相同。
  let imports := #[({ module := `Init } : Import), { module := `Init, isMeta := true }] ++
    libs.toArray.map fun l => { module := l.toName }
  -- 编译缓存与钉选源码都不存在才是写错导入；缓存缺件或读失败归环境故障。
  let search ← searchPathRef.get
  let sources := match ← IO.getEnv "LEAN_SRC_PATH" with
    | some raw => (System.SearchPath.parse raw).filter fun p => !p.toString.isEmpty
    | none => []
  let sysrootRes ← (do pure (← IO.FS.realPath (← Lean.findSysroot)).toString).toBaseIO
  let sysroot ← match sysrootRes with
    | .ok s => pure s
    | .error err => return ← packagesFault err
  let missingResult ← (do
    if ← libraryMissing search sources sysroot verified "Init" then
      throw (IO.userError "缺少隐式工具链导入 Init")
    libs.filterM (libraryMissing search sources sysroot verified)).toBaseIO
  if let .error err := missingResult then return ← packagesFault err
  let missing := missingResult.toOption.getD []
  unless missing.isEmpty do
    for (mod, path) in files do
      IO.println <| (Json.arr #[toJson "file", toJson path, toJson mod, toJson (0 : Nat)]).compress
      emitFinding "shape" path "1" "SHAPE_IMPORT" s!"钉选库里没有这些模块：{missing}"
    IO.println <| (Json.arr #[toJson "result", toJson "shape", toJson "red", toJson files.length]).compress
    return 1
  let sysrootLib := System.FilePath.mk sysroot / "lib" / "lean"
  let snapRef : IO.Ref (Option (System.FilePath × String)) ← IO.mkRef none
  let getSnap : IO (System.FilePath × String) := do
    if let some snap ← snapRef.get then
      return snap
    let dir ← IO.FS.createTempDir
    let real := (← IO.FS.realPath dir).toString
    snapRef.set (some (dir, real))
    return (dir, real)
  try
    let closureResult ← (walkClosure search sysroot (expectVerified verified) libs false
      (fun _ _ _ => pure ()) (stage := some getSnap)).toBaseIO
    if let .error err := closureResult then return ← packagesFault err
    match ← snapRef.get with
    | some (snapDir, _) => searchPathRef.set [snapDir, sysrootLib]
    | none => searchPathRef.set [sysrootLib]
    enableInitializersExecution
    let loadResult ← (importModules imports {} (loadExts := true) (level := .exported)).toBaseIO
    if let .error err := loadResult then return ← packagesFault err
    let .ok env := loadResult | return 2
    let mut red := false
    for (mod, path) in files do
      let (ctx, _, ps, _) ← readHeader path
      let opts := Elab.async.set {} false
      let (r, _) ← ((walk ctx mod.toName).run { inputCtx := ctx }).run {
        commandState := Command.mkState (env.setMainModule mod.toName) {} opts, parserState := ps,
        cmdPos := ps.pos }
      let mut issues := r.issues
      if (`Chan.Defs).isPrefixOf mod.toName && !r.exposes then
        issues := issues.push (1, "SHAPE_EXPOSE", "Chan/Defs 下的文件须用 @[expose] public section")
      IO.println <| (Json.arr #[toJson "file", toJson path, toJson mod, toJson r.commands]).compress
      for (a, b) in r.derives do
        IO.println <| (Json.arr #[toJson "derive", toJson path, toJson mod, toJson a.line, toJson a.column,
          toJson b.line, toJson b.column]).compress
      for (line, code, detail) in issues do
        emitFinding "shape" path (toString line) code detail
        red := true
    IO.println <| (Json.arr #[toJson "result", toJson "shape", toJson (if red then "red" else "green"),
      toJson files.length]).compress
    return if red then 1 else 0
  finally
    if let some (snapDir, _) ← snapRef.get then
      try IO.FS.removeDirAll snapDir catch _ => pure ()

end FM.Shape
