import Lean
import Auditor.EnvGates
open Lean Meta

private def row (tag : String) (items : List Json) : Json :=
  .arr (#[toJson tag] ++ items.toArray)

private def canonicalName : Name → Json
  | .anonymous => .null
  | .str p s => row "str" [canonicalName p, toJson s]
  | .num p n => row "num" [canonicalName p, toJson n]

private def levelCode (params : List Name) : Level → Except String Json
  | .zero => pure (row "zero" [])
  | .succ a => return row "succ" [← levelCode params a]
  | .max a b => return row "max" [← levelCode params a, ← levelCode params b]
  | .imax a b => return row "imax" [← levelCode params a, ← levelCode params b]
  | .param n =>
    if params.contains n then pure (row "param" [toJson (params.idxOf n)])
    else .error s!"未声明的宇宙参数 {n}"
  | .mvar _ => .error "常量含宇宙元变量"

private def binderCode : BinderInfo → Json
  | .default => toJson (0 : Nat)
  | .implicit => toJson (1 : Nat)
  | .strictImplicit => toJson (2 : Nat)
  | .instImplicit => toJson (3 : Nat)

-- 用内核表达式的 de Bruijn 编号，不用 pretty-printer、源位置或绑定名。
private def exprCode (params : List Name) : Expr → Except String Json
  | .bvar i => pure (row "bvar" [toJson i])
  | .fvar _ | .mvar _ => .error "常量不是闭表达式"
  | .sort u => return row "sort" [← levelCode params u]
  | .const n us => return row "const" [canonicalName n, toJson (← us.mapM (levelCode params))]
  | .app f a => return row "app" [← exprCode params f, ← exprCode params a]
  | .lam _ t b i => return row "lam" [binderCode i, ← exprCode params t, ← exprCode params b]
  | .forallE _ t b i => return row "forall" [binderCode i, ← exprCode params t, ← exprCode params b]
  | .letE _ t v b nondep =>
    return row "let" [toJson nondep, ← exprCode params t, ← exprCode params v, ← exprCode params b]
  | .lit (.natVal n) => pure (row "nat" [toJson n])
  | .lit (.strVal s) => pure (row "string" [toJson s])
  | .mdata _ b => exprCode params b
  | .proj n i b => return row "proj" [canonicalName n, toJson i, ← exprCode params b]

partial def reads (e : Expr) : Bool :=
  match e with
  | .const n _ => n == `Chan.Defs.Alt.Seg.dir
  | .proj n k x => (n == `Chan.Defs.Alt.Seg && k == 0) || reads x
  | .forallE _ t b _ | .lam _ t b _ => reads t || reads b
  | .app f a => reads f || reads a
  | .mdata _ a => reads a
  | .letE _ t v b _ => reads t || reads v || reads b
  | _ => false

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let names := args.toArray.map String.toName
  let env := (← importModules (names.map fun m => {module := m}) {} (level := .private)).setExporting false
  for (n,ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless names.contains m do continue
    let .ok t := exprCode ci.levelParams ci.type | return 3
    let kind := match ci with
      | .thmInfo _ => "thm" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
      | .inductInfo _ => "ind" | .defnInfo _ => "def" | _ => "other"
    IO.println (Json.arr #[toJson n.toString,toJson m.toString,toJson kind,toJson (isPrivateName n), toJson ci.levelParams.length,t,toJson (reads ci.type || (ci.value?.any reads))]).compress
  return 0
