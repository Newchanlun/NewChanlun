import Lean
open Lean Meta Elab Command

/-! 核验 #2655 用：把指定模块里的全部常量连同类型、定义体、可约性导出成一行一条的文本。 -/

def v2655Norm (s : String) (subst : List (String × String)) : String :=
  subst.foldl (fun acc (a, b) => acc.replace a b) s

def v2655Kind : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec" | .quotInfo _ => "quot"

def v2655Dump (mods : List Name) (subst : List (String × String)) (out : System.FilePath) :
    CommandElabM Unit := do
  let env ← getEnv
  let idxs := mods.filterMap env.getModuleIdx?
  if idxs.length != mods.length then
    throwError "缺模块：{mods} / {idxs}"
  let mut lines : Array String := #[]
  for (n, ci) in env.constants.toList do
    match env.getModuleIdxFor? n with
    | some i =>
      if idxs.contains i then
        let modName := env.header.moduleNames[i.toNat]!
        let priv := isPrivateName n
        let base := (privateToUserName? n).getD n
        let red ← liftCoreM <| getReducibilityStatus n
        let val := match ci with
          | .defnInfo d => toString d.value
          | .opaqueInfo d => toString d.value
          | _ => "-"
        let ty := toString ci.type
        let row := s!"{v2655Norm (toString base) subst}\t{v2655Kind ci}\tpriv={priv}\tred={repr red}\tlps={ci.levelParams}\tmod={v2655Norm (toString modName) subst}\tTYPE={v2655Norm ty subst}\tVALUE={v2655Norm val subst}"
        lines := lines.push row
    | none => pure ()
  let sorted := lines.qsort (· < ·)
  IO.FS.writeFile out (String.intercalate "\n" sorted.toList ++ "\n")
  logInfo m!"写出 {sorted.size} 条"
