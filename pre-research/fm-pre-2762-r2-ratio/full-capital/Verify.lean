import Full.Engine
import Full.Metrics
open Cap X46
def ck (b : Bool) (msg : String) : IO Unit := unless b do throw (IO.userError msg)
def keyf (f : Cap.Fill) := (f.name,f.n0,f.n1,f.ask,f.bid,f.q,f.rest,f.byLower,f.byNew)
def findB (s : System) (c : Rat) (m : Mode) (ex : Exit) (both : Bool) : Option Cap.Book :=
  (s.accounts.find? fun (p,_) => p.initial == c && p.entryMode == m && p.ex == ex && p.allowA == both).map Prod.snd

/-- 每笔独立恢复买前现金；检查最小手数下的最大可买性、两腿成交资金、自融资及空仓。 -/
def audit (p : Plan) (b : Cap.Book) : Bool := Id.run do
  let mut cash := p.initial
  let mut last := 0
  for f in b.done do
    unless last < f.n0 && f.n0 < f.n1 && 0 < f.ask && 0 < f.bid && 0 < f.q &&
      f.q ≤ capacity && 0 ≤ f.rest && cash == f.rest+f.q*f.ask do return false
    match p.entryMode with
    | .fractional => unless f.rest == 0 do return false
    | .lotMax l | .lotExact l =>
      let lots := f.q/l
      unless lots == (lots.floor : Rat) && f.rest < f.ask*l do return false
      if p.entryMode == .lotExact l then unless f.rest == 0 do return false
    cash := f.rest+f.q*f.bid
    last := f.n1
  return b.held.isNone && b.cash == cash && cash == p.initial + pnl b.done

def stats (b : Cap.Book) := (b.cash,priceRate b.done,moneyRate b.done)

def main : IO Unit := do
  let out ← IO.getStdout
  ck (size (.lotMax 100) 100000 19690 2000000 == none &&
      size (.lotExact 100) 1969000 19690 99 == none &&
      size (.lotMax 100) 1969000 19690 100 == some 100 &&
      size .fractional 100000 19690 5 == none) "零股、整手及可成交容量负控"
  let mut s : System := {}
  let mut tags : Option Tag × Option Tag := (none,none)
  let mut lastCuts : List Nat × List Nat := ([],[])
  let mut seen : Option Nat × Option Nat := (none,none)
  for x in X46.tape.take 1140 do
    let (newS,f) := Cap.advance s x
    for (stock,lag) in [(Name.A,0),(Name.B,180)] do
      let (fx,px,first) := f.get stock
      let cutsBefore := if stock == .A then lastCuts.1 else lastCuts.2
      if cutsBefore != fx.cuts then
        out.putStrLn s!"{repr stock}/{f.n} 全部正式三买切点 {cutsBefore} → {fx.cuts}"
        if stock == .A then lastCuts := (fx.cuts,lastCuts.2) else lastCuts := (lastCuts.1,fx.cuts)
      ck (fx.cuts.all (· == 9) && fx.rd.third == (fx.cuts == [9])) "额外切点或固定切点不对"
      if fx.cuts != [] && cutsBefore == [] then ck first "出现了同一具名股的另一次三买机会"
      ck (first == (f.n == 770+lag)) s!"{repr stock}/{f.n} 首次买点"
      if first then
        let some t := anchor fx | throw (IO.userError "入场无真实次级锚")
        ck (t.index == 26 && t.prev.noGap && t.prev.t0 == 728+lag && t.prev.t1 == 756+lag &&
            t.prev.hi == if stock == .A then 28000 else 22000) "锚未取已终结的第0层前涨段"
        if stock == .A then tags := (some t,tags.2) else tags := (tags.1,some t)
      if let some tag := (if stock == .A then tags.1 else tags.2) then
        let u := nextUp fx tag
        let seen0 := if stock == .A then seen.1 else seen.2
        if u.isSome && seen0.isNone then
          ck (f.n == 798+lag && (u.map (·.ended)) == some false) "下行终结与下一上涨段首次可见"
          if stock == .A then seen := (some f.n,seen.2) else seen := (seen.1,some f.n)
        if f.n < 826+lag then ck (!lowerFail fx (some tag) && (u.map (·.ended)).getD false == false) "次级已终结或提前卖"
        if f.n == 822+lag then
          ck ((u.map (·.ended)) == some false && (u.map (·.hi)) != (u.map (·.stop))) "区间最高与开放出口的负控"
          out.putStrLn s!"{repr stock}/{f.n} 开放底层上涨：{repr u}"
        if f.n == 826+lag then
          ck (lowerFail fx (some tag) && (u.map (·.noGap)) == some true && !fx.rd.newCenter.isSome &&
              (u.map (·.t1)) == some (812+lag) && px == if stock == .A then 24360 else 18360) "真实低一级先于新枢"
          out.putStrLn s!"{repr stock}/{f.n} 入场时前涨段 {repr tag.prev}；后涨段 {repr u}；报价 {px}。"
        if f.n < 854+lag then ck fx.rd.newCenter.isNone "新枢提前出现"
        if f.n == 854+lag then ck fx.rd.newCenter.isSome "应出现新枢"
    s := newS
  ck (s.n == 1140 && s.accounts.length == 48) "窗口或账户不完整"
  for (p,b) in s.accounts do
    ck (audit p b) s!"资金/股数一般不变量：{repr p}"
    if !b.done.isEmpty then
      let (aEnd,bEnd) := if p.ex == .book then (854,1034) else (826,1006)
      for f in b.done do
        let (n0,n1) := if f.name == .A then (770,aEnd) else (950,bEnd)
        ck (f.n0 == n0 && f.n1 == n1 && f.byLower == (p.ex == .lowerOrBook) && f.byNew == (p.ex == .book)) "不在首次改仓拍"
      ck (b.done.length == if p.allowA then 2 else 1) "缺少实际操作"
    out.putStrLn s!"{repr p}：{repr (b.done.map keyf)}；终值/价格收益率每步/金额每步={repr (stats b)}"
  let get := fun c m ex both => (findB s c m ex both).getD {cash:= -1}
  for m in [Mode.fractional,.lotMax 1,.lotMax 100,.lotExact 100] do
    let c := (25291805000 : Rat)
    let full := get c m .book true; let skip := get c m .book false
    ck (stats full == (25478199200,some (93029/2124511620),some (7766425/7)) &&
        stats skip == (25397134000,some (41/826980),some (3761750/3)) &&
        full.done.map (·.q) == [984500,1288600] && skip.done.map (·.q) == [1284500]) "严格整手满仓关键案例"
    let bothL := get c m .lowerOrBook true; let oneL := get c m .lowerOrBook false
    ck (stats bothL == (22362480000,some (-43111/40466888),some (-52309375/2)) &&
        stats oneL == (23583420000,some (-19/15752),some (-30506875)) &&
        bothL.done.map (·.q) == [984500,1218000]) "加入真实低一级后的严格满仓"
  for both in [true,false] do
    for m in [Mode.lotMax 100,.lotExact 100] do
      ck (stats (get 100000 m .book both) == (100000,none,none)) "十万元买不起一手时不得比较"
    ck (stats (get 7860000 (.lotExact 100) .book both) == (7860000,none,none)) "有钱买手但恰花光失败"
  let h := get 7860000 (.lotMax 100) .book true; let k := get 7860000 (.lotMax 100) .book false
  ck (moneyRate h.done == some (1025/3) && moneyRate k.done == some (2050/7) &&
    h.done.map (·.q) == [300,400] && k.done.map (·.q) == [300]) "剩余现金翻转了金额每步"
  out.putStrLn "1140 拍、48 个实际账户均通过；开平仓时刻、数量、余钱、记录与终值一致。"
  out.flush
