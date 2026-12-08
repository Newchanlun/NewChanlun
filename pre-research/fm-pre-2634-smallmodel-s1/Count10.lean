import ChanLabTools.SmallModel

open ChanLabTools.SmallModel

def main : IO Unit := do
  let count ← IO.mkRef 0
  visitZigzag 10 fun _ _ => count.modify (· + 1)
  let actual ← count.get
  IO.println s!"10 段实际枚举序型数：{actual}"
  unless actual == 20393790 do
    throw (IO.userError "与 #2318 及独立容斥计数不符")
