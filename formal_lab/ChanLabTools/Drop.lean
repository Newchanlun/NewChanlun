module

public import ChanLabTools.SmallModel
import Lean

open Lean Meta Chan.Defs.Alt ChanLabTools.SmallModel

namespace ChanLabTools.Drop

public def output {α : Type} [ToJson α] (a : α) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn (toJson a).compress
  out.flush

private def owner (env : Environment) (n : Name) : Option Name := do
  let i ← env.getModuleIdxFor? n
  env.header.moduleNames[i.toNat]?

private def shown (e : Expr) (term := true) : MetaM String := do
  let doc ← withOptions (fun o => o.setBool `pp.fullNames true |>.setBool `pp.proofs term
    |>.setBool `pp.coercions.types term
    |>.setBool `pp.deepTerms true |>.set `pp.maxSteps 1000000
    |>.set `pp.proofs.threshold 1000000 |>.setBool `pp.motives.pi false) (ppExpr e)
  return doc.pretty 100

public def obj := Json.mkObj

private def printable (e : Expr) : MetaM Expr :=
  -- Pretty printer 隐去的隐式引用不等于未用；生成源码的绑定统一用下划线前缀。
  let quiet (n : Name) :=
    if n.isAnonymous || n.toString.startsWith "_" then n
    else Name.mkSimple ("_" ++ n.eraseMacroScopes.toString)
  Core.transform e (post := fun t => pure (.done (match t with
    | .lam n d b bi => .lam (quiet n) d b bi
    | .forallE n d b bi => .forallE (quiet n) d b bi
    | .letE n d v b nd => .letE (quiet n) d v b nd
    | _ => t)))

private def depends (x : Expr) (es : Array Expr) : Bool :=
  es.any (·.containsFVar x.fvarId!)

private structure CallSite where
  callee : String
  index : Nat
  deriving BEq, ToJson

-- 缺键表示未用；空数组表示至少有一次不是原样传给常量。
private def proofUses (proof : Expr) : Std.HashMap FVarId (Array CallSite) := Id.run do
  let mut pending := #[proof]
  let mut seen : ExprSet := {}
  let mut uses : Std.HashMap FVarId (Array CallSite) := {}
  while let some expr := pending.back? do
    pending := pending.pop
    let e := expr.consumeMData
    if !e.hasFVar || seen.contains e then continue
    seen := seen.insert e
    match e with
    | .fvar id => uses := uses.insert id #[]
    | .app f a =>
      if let .const name _ := e.getAppFn.consumeMData then
        for (arg, index) in e.getAppArgs.zipIdx do
          if let .fvar id := arg.consumeMData then
            let site : CallSite := ⟨name.toString, index⟩
            let sites := (uses[id]?).getD #[site]
            unless sites.isEmpty || sites.contains site do
              uses := uses.insert id (sites.push site)
            if !uses.contains id then uses := uses.insert id #[site]
          else
            pending := pending.push arg
      else
        pending := (pending.push f).push a
    | .lam _ d b _ | .forallE _ d b _ => pending := (pending.push d).push b
    | .letE _ d v b _ => pending := ((pending.push d).push v).push b
    | .proj _ _ b => pending := pending.push b
    | _ => pure ()
  return uses

private structure Premise where
  index : Nat
  name : String
  type : String
  status : String
  detail : String
  statement : Option String := none
  statementZero : Option String := none
  proof : Option String := none
  calls : Array CallSite := #[]
  deriving ToJson

private def scanProof (ci : ConstantInfo) (renderTerms : Bool) : MetaM (Array Premise) :=
  forallTelescope ci.type fun xs result => do
    let env ← getEnv
    let proof := (env.checked.get.find? ci.name >>= (·.value? true)).map fun p =>
      p.betaRev xs.reverse (useZeta := true)
    let uses := proof.map proofUses
    let types ← xs.mapM inferType
    let mut records := #[]
    for i in [:xs.size] do
      let x := xs[i]!
      let d ← x.fvarId!.getDecl
      unless !d.binderInfo.isInstImplicit && (← isProp d.type) do continue
      let later := types[i+1:].toArray.push result
      let dependent := depends x later
      let kept := xs.extract 0 i ++ xs.extract (i+1) xs.size
      let (statement, statementZero) ← if renderTerms && !dependent then do
          let prop ← printable (← mkForallFVars kept result)
          let zero := prop.instantiateLevelParams ci.levelParams (ci.levelParams.map fun _ => .zero)
          pure (some (← shown prop), some (← shown zero))
        else pure (none, none)
      let calls := uses.bind (·[x.fvarId!]?)
      let (status, detail, term) ← match proof with
        | none => pure ("unsupported", "proof_unavailable", none)
        | some p =>
          if dependent then pure ("pending", "dependent_premise", none)
          else if calls.isSome then pure ("pending", "proof_uses_premise", none)
          else
            let term ← if renderTerms then
              let term ← mkLambdaFVars kept p
              some <$> shown (← printable term)
            else pure none
            pure ("redundant", "unused_in_proof_and_type", term)
      records := records.push ⟨i, d.userName.toString, ← shown d.type false, status, detail,
        statement, statementZero, term, if dependent then #[] else calls.getD #[]⟩
    return records

-- 不启动求值进程即可排除没有所需输入的定理；精查仍以专化后的实例为准。
private def shapeHint (type : Expr) : MetaM String :=
  forallTelescope type fun xs result => do
    -- let 后面的绑定由实际专化器打开，不在这一步预判。
    if result.consumeMData.isLet then return ""
    let mut price := false
    let mut order := false
    let mut primary := false
    for x in xs do
      let d ← x.fvarId!.getDecl
      let dom := d.type.consumeMData
      let head := dom.getAppFn
      if let .sort l := dom then
        unless l matches .succ _ do return "shape_price"
        if price then return "shape_price"
        price := true
      else if d.binderInfo.isInstImplicit then
        unless dom.isAppOfArity ``LinearOrder 1 && !order do return "shape_instance"
        order := true
      else if !(← isProp dom) then
        if head.isConstOf ``Zigzag || head.isConstOf ``AltSeq ||
          (head.isConstOf ``List && dom.appArg!.getAppFn.isConstOf ``Seg) then
          if primary then return "shape_multiple_primary"
          primary := true
        else unless dom.isConstOf ``Nat || head.isConstOf ``Seg || head.isConstOf ``Chan.Defs.Center do
          return "shape_input"
    return if price && order && primary then "" else "shape_primary"

public def inventory (modules : Array Name) (wanted : String) (renderTerms checkShape : Bool) : MetaM Unit := do
  let env ← getEnv
  let mut found := false
  for (n, ci) in env.constants.toList do
    let some m := owner env n | continue
    unless modules.contains m do continue
    unless ci matches .thmInfo _ | .axiomInfo _ do continue
    -- 导入的公理形同隐藏证明；只把命题型公理计作缺失证明，不把暴露的定义误算作定理。
    if let .axiomInfo _ := ci then
      unless ← forallTelescope ci.type fun _ result => isProp result do continue
    let user := privateToUserName n
    let selected := wanted.isEmpty || n.toString == wanted || user.toString == wanted
    found := found || selected
    let proof := (env.checked.get.find? n >>= (·.value? true)).isSome
    let shape ← if checkShape && selected then shapeHint ci.type else pure ""
    output <| obj [("shape", toJson shape), ("theorem", toJson n.toString), ("module", toJson m.toString),
      ("private", toJson (isPrivateName n)), ("proof_available", toJson proof),
      ("levels", toJson (ci.levelParams.map Name.toString)),
      ("selected", toJson selected), ("premises", toJson (← scanProof ci (renderTerms && selected)))]
  unless found || wanted.isEmpty do throwError "在所选模块中找不到定理 {wanted}"

private abbrev Centers := Chan.Defs.Center Nat
public abbrev Cases := Zigzag Nat → Nat → (Array Nat → Array Bool → IO Unit) → IO Unit

private def pickNat (n : Nat) (key : Array Nat) (next : Nat → Array Nat → IO Unit) : IO Unit :=
  for i in [:n+1] do next i (key.push i)

private def pickSeg (z : Zigzag Nat) (key : Array Nat)
    (next : Seg Nat → Array Nat → IO Unit) : IO Unit :=
  for (s, i) in z.toAltSeq.items.zipIdx do next s (key.push i)

private def pickCenter (z : Zigzag Nat) (key : Array Nat)
    (next : Centers → Array Nat → IO Unit) : IO Unit := do
  let xs := z.toAltSeq.items
  for i in [:xs.length+1] do
    for j in [:xs.length+1] do
      if let some c := Chan.Defs.Center.window? xs i j then next c ((key.push i).push j)

private structure Model where
  price : Bool := false
  order : Bool := false
  primary : Bool := false
  indices : Array Nat := #[]
  props : Array Expr := #[]
  kinds : Array (Nat × String) := #[]

private def draw (pick : Expr) (ty : Expr) (index : Nat) (key : Expr)
    (next : Expr → Expr → MetaM Expr) : MetaM Expr := do
  withLocalDeclD (.mkSimple s!"smArg{index}") ty fun x =>
    withLocalDeclD `smKey (mkApp (mkConst ``Array [.zero]) (mkConst ``Nat)) fun k => do
      let body ← next x k
      return mkApp2 pick key (← mkLambdaFVars #[x, k] body)

private def spineSize : Expr → Nat
  | .forallE _ _ b _ | .letE _ _ _ b _ => spineSize b + 1
  | .mdata _ b => spineSize b
  | _ => 0

private def assemble (fuel : Nat) (ty z n emit key : Expr) (index : Nat) (m : Model)
    (describe : Bool) (inspect : Model → Expr → Expr → MetaM Expr) : MetaM Expr := do
  let ty := ty.consumeMData
  if let .letE _ _ v b _ := ty then
    let k+1 := fuel | throwError "shape_telescope"
    return ← assemble k (b.instantiate1 v) z n emit key index m describe inspect
  let .forallE _ dom body bi := ty | do
    unless m.price && m.order && m.primary do throwError "shape_primary"
    inspect m ty key
  let k+1 := fuel | throwError "shape_telescope"
  let more (arg : Expr) (m : Model) (key := key) :=
    assemble k (body.instantiate1 arg) z n emit key (index+1) m describe inspect
  if let .sort l := dom then
    unless l == .one && !m.price do throwError "shape_price"
    return ← more (mkConst ``Nat) {m with price := true, kinds := m.kinds.push (index, "price")}
  if bi.isInstImplicit then
    unless dom.isAppOfArity ``LinearOrder 1 && dom.appArg!.isConstOf ``Nat && !m.order do
      throwError "shape_instance"
    return ← more (← synthInstance dom) {m with order := true, kinds := m.kinds.push (index, "order")}
  if ← isProp dom then
    return ← withLocalDeclD (.mkSimple s!"smHyp{index}") dom fun h =>
      more h {m with indices := m.indices.push index, props := m.props.push dom}
  let domHead := dom.getAppFn
  let alt ← mkAppM ``Zigzag.toAltSeq #[z]
  let xs ← mkAppM ``AltSeq.items #[alt]
  if domHead.isConstOf ``Zigzag || domHead.isConstOf ``AltSeq ||
      (domHead.isConstOf ``List && dom.appArg!.getAppFn.isConstOf ``Seg) then
    unless !m.primary do throwError "shape_multiple_primary"
    let (arg, k) := if domHead.isConstOf ``Zigzag then (z, "zigzag")
      else if domHead.isConstOf ``AltSeq then (alt, "alt") else (xs, "list")
    unless ← isDefEq (← inferType arg) dom do throwError "shape_price"
    return ← more arg {m with primary := true, kinds := m.kinds.push (index, k)}
  let (pick, kind) ←
    if dom.isConstOf ``Nat then pure (mkApp (mkConst ``pickNat) n, "index")
    else if domHead.isConstOf ``Seg then pure (mkApp (mkConst ``pickSeg) z, "seg")
    else if domHead.isConstOf ``Chan.Defs.Center then pure (mkApp (mkConst ``pickCenter) z, "center")
    else throwError "shape_input: {dom}"
  if describe then
    withLocalDeclD (.mkSimple s!"smArg{index}") dom fun x => more x {m with kinds := m.kinds.push (index, kind)}
  else
    draw pick dom index key fun x k => more x {m with kinds := m.kinds.push (index, kind)} k
termination_by structural fuel

private def withModel (name : Name) (describe : Bool)
    (inspect : Model → Expr → Expr → Expr → MetaM Expr) : MetaM Expr := do
  let ci ← getConstInfo name
  let ty := ci.type.instantiateLevelParams ci.levelParams (ci.levelParams.map (fun _ => .zero))
  forallTelescope (← whnf (mkConst ``Cases)) fun fs _ => do
    let #[z, n, emit] := fs | throwError "无法读取小模型回调类型"
    withLocalDeclD `smZ (← inferType z) fun z => do
      let key ← mkArrayLit (mkConst ``Nat) []
      let body ← assemble (spineSize ty) ty z n emit key 0 {} describe fun m result k => inspect m result emit k
      if describe then pure body else mkLambdaFVars #[z, n, emit] body

public def mkTest (name : Name) : MetaM Expr :=
  withModel name false fun m result emit key => do
    let ps := m.props.push result
    for p in ps do
      unless ← isProp p do throwError "shape_conclusion"
      -- 变量只可来自折线与数据参数，不可从待证前提取得证明。
      for j in m.indices do
        if (← getLCtx).any (fun d => d.userName == .mkSimple s!"smHyp{j}" && p.containsFVar d.fvarId) then
          throwError "dependent_premise"
    let cells ← ps.mapM fun p => do
      try mkDecide p catch _ => throwError m!"decidable: {p}"
    let arr ← mkArrayLit (mkConst ``Bool) cells.toList
    return mkApp2 emit key arr

public def describeModel (name : Name) : MetaM Unit := do
  discard <| withModel name true fun m result _ _ => do
    output <| obj [("indices", toJson m.indices), ("kinds", toJson m.kinds),
      ("formulas", toJson (← (m.props.push result).mapM shown))]
    return mkConst ``True

public def runtime (cases : Cases) (targets expected : Array Nat) (lo : Nat) : IO Unit := do
  let mut pending := targets
  for (size, i) in expected.zipIdx do
    let n := lo + i
    let started ← IO.monoMsNow
    let (shapes, scans) ← scanInstances n size (targets.foldl max 0 + 1) fun z emit =>
      cases z n fun args values => do
        if values.back! then emit #[] else
          let failures := (values.pop.mapIdx (fun i b => (i,b))).filter (! ·.2)
          if let #[(slot, _)] := failures then
            emit (if pending.contains slot then #[(slot, #[toJson args])] else #[])
          else emit #[]
    let hits := scans.mapIdx (fun slot r => r.first.map fun h =>
      (slot, h.key, h.values[0]!)) |>.filterMap id
    output <| obj [("length", toJson n), ("instances", toJson ((scans[0]?.map (·.instances)).getD 0)),
      ("shapes", toJson shapes), ("hits", toJson hits),
      ("elapsed_ms", toJson ((← IO.monoMsNow) - started))]
    pending := pending.filter fun i => !hits.any (·.1 == i)
    if pending.isEmpty then break

end ChanLabTools.Drop
