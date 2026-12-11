import X46.Account
open X46
def check (ok : Bool) (msg : String) : IO Unit := unless ok do throw (IO.userError msg)
def signature (f : Fill) := (f.name,f.opened,f.closed,f.ask,f.bid)
def details (f : Fill) :=
  (signature f, f.closed-f.opened, (f.oldKey.a,f.oldKey.b,f.oldKey.lo,f.oldKey.hi),
   (f.newKey.a,f.newKey.b,f.newKey.lo,f.newKey.hi),f.newKey.data.map fun s => (s.first,s.last))

/-- 不读取未来，不以预期时刻作为输入。expected 只在账本和账户更新完成之后断言。 -/
def main : IO Unit := do
  let o ← IO.getStdout
  let mut e : Engine := {}
  let mut anchors : (Option Key × Option Key) := (none,none)
  for x in tape.take 1140 do
    let (ee,f,g) := advance e x
    check (0 < x.a.lo && x.a.lo == x.a.hi && 0 < x.b.lo && x.b.lo == x.b.hi) s!"{ee.n} 非正点价"
    for (name,lag) in [(Name.A,0),(Name.B,180)] do
      let rd := (f.stock name).1
      let other := (g.stock name).1
      if f.n < 770+lag then check (!rd.third && !other.third) s!"{repr name}/{f.n} 提前出现三买"
      if f.n == 770+lag then
        check (rd.third && other.third && rd.old.isSome && rd.old == other.old &&
               rd.newCenter.isNone && other.newCenter.isNone) s!"{repr name} 入场当拍"
        if name == .A then anchors := (rd.old,anchors.2) else anchors := (anchors.1,rd.old)
      if 770+lag ≤ f.n && f.n ≤ 854+lag then
        let anchor := if name == .A then anchors.1 else anchors.2
        check (anchor.isSome && rd.old == anchor && other.old == anchor) s!"{repr name}/{f.n} 旧枢重写"
      if 770+lag ≤ f.n && f.n < 854+lag then
        check (rd.newCenter.isNone && other.newCenter.isNone && rd.following.isNone)
          s!"{repr name}/{f.n} 退出前所需下一段/新枢已出现"
      if f.n == 854+lag then
        check (rd.newCenter.isSome && other.newCenter.isNone && rd.following.isSome)
          s!"{repr name} 同拍两本认证账未分离"
        o.putStrLn s!"{repr name}/{f.n}：紧邻账新枢在；另一账未列。回试后的下一本层段实际端价 {rd.following}。"
      if 854+lag ≤ f.n && f.n < 938+lag then
        check other.newCenter.isNone s!"{repr name}/{f.n} 隔一段规则提前列新枢"
    check (0 ≤ ee.both.cash && 0 ≤ ee.onlyB.cash && 0 ≤ ee.otherBook.cash) "现金为负"
    if e.both.held.isSome != ee.both.held.isSome || e.otherBook.held.isSome != ee.otherBook.held.isSome then
      o.putStrLn s!"{ee.n} 根已读，现报价 {x.a.lo}/{x.b.lo}，持有(全做/只B/另账)={ee.both.held.isSome}/{ee.onlyB.held.isSome}/{ee.otherBook.held.isSome}"
      o.flush
    e := ee
  let shortA := (Name.A,770,854,(25690:Int),(25772:Int))
  let shortB := (Name.B,950,1034,(19690:Int),(19772:Int))
  let lateA := (Name.A,770,938,(25690:Int),(26690:Int))
  let lateB := (Name.B,950,1118,(19690:Int),(20690:Int))
  check (e.n == 1140 && e.both.held.isNone && e.onlyB.held.isNone && e.otherBook.held.isNone) "未在同窗闭合"
  check (e.both.fills.map signature == [shortA,shortB] && e.onlyB.fills.map signature == [shortB] &&
    e.otherBook.fills.map signature == [lateA,lateB]) "真实确认与成交时价不吻合"
  check (e.both.cash == 100164 && e.onlyB.cash == 100082 && e.otherBook.cash == 102000 &&
    totalReturn e.both == some (93029/2124511620) && totalReturn e.onlyB == some (41/826980) &&
    totalMoney e.both == some (41/42) && totalMoney e.onlyB == some (41/42)) "资金、占时或收益率不符"
  for (tag,q) in [("全做",e.both),("仅B",e.onlyB),("第二本账",e.otherBook)] do
    o.putStrLn s!"{tag}：{repr (q.fills.map details)}；现金 {q.cash}；价格收益率/步 {totalReturn q}；金额/步 {totalMoney q}。"
  o.flush
#print axioms X46.buy_source
#print axioms X46.new_source
#print axioms X46.append_actual
#print axioms X46.new_first_for_following
#print axioms X46.causal
