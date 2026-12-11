import Policies
open Policies TO43 ChanLab.Fin.FundPriceExit
def firstN (rs : Array Row) (p : Bits → Bool) := (rs.find? (fun f => p f.bits)).map (·.n)
def main : IO Unit := do
  let some e := entryAt tape 1196 | throw (IO.userError "原三买实账未返回")
  let g : ℚ := e.sig.gg
  let p := e.pos.purchase.quote.px
  let stop := 2461
  let total := stop-e.n
  let stride := (total+3)/4
  let parts := (List.range 4).map (fun i => (e.n + i*stride, min stride (total-i*stride)))
  let jobs := parts.map (fun (s,l) => Task.spawn (fun _ => chunk tape e s l))
  let rows := jobs.foldl (fun a t => a ++ t.get) #[]
  let atBuy := (TO43.fromBars (tape.take e.n)).map (read e)
  IO.println s!"买账 {e.pos.name} N={e.n} cut={e.sig.cut} qty={e.pos.purchase.qty} p={p} GG={g} cash={e.pos.purchase.account.cash} 位={repr atBuy}"
  unless rows.size = total && rows.toList.zipIdx.all (fun (f,i) => f.n == e.n+i+1 && tape[f.n-1]?.map (·.lo) == some f.bar.lo) do
    throw (IO.userError "时钟或报价不对应")
  IO.println s!"逐前缀区间 {e.n+1}..{stop}，共 {rows.size}；原层无读数={rows.filter (fun r => !r.bits.available) |>.size}。"
  IO.println s!"最早的一、二、三卖（幅度代理）={firstN rows (·.first.isSome)}, {firstN rows (·.second.isSome)}, {firstN rows (·.third.isSome)}"
  IO.println s!"即使力度比较全真：一卖、二卖首拍={firstN rows (·.max1.isSome)}, {firstN rows (·.max2.isSome)}；完成上涨趋势块首拍={firstN rows (·.upFinished)}"
  IO.println s!"原买枢首次不在册={firstN rows (fun r => !r.oldListed)}；按原cut和完整原枢重读三买首次不认={firstN rows (fun r => !r.oldBuy)}"
  IO.println s!"较小覆盖域专项C5a：不创新高首拍={firstN rows (·.c5pos.isSome)}；盘背门全放宽后的最早可能={firstN rows (·.c5upper.isSome)}"
  for rule in [Rule.allPoints,.formed,.third,.either,.withC5] do
    match earliest e ⟨e.pos.name,rule⟩ rows with
    | none => IO.println s!"{repr rule} 未触发"
    | some (f,m) =>
      unless m.qty == 1 && m.account.shares == 0 && m.account.received == m.quote.px &&
        m.account.cash == e.pos.purchase.account.cash+m.quote.px && m.account.fees == 0 &&
        (order e none f).isNone && (order e (some ⟨"乙",rule⟩) f).isNone do
        throw (IO.userError "许可/卖款/余股/现金不符")
      IO.println s!"{repr rule}: N={f.n} 报={f.bar.lo} 全卖={m.qty} 回款={m.account.received} 现金={m.account.cash} 余股={m.account.shares} 毛亏={p-m.account.received} 界={p-g}；{repr f.bits}"
  let qs := rows.toList.map (fun f => (⟨(f.bar.lo:ℚ),1⟩:Quote))
  let hit := execute unitVenue e.pos (some ⟨"sim:冻结GG价单/v1",e.pos.name,g,g⟩) qs
  IO.println s!"同路价单 N={hit.touch.map (e.n+1+·)} 毛亏={realized? hit} 回款={hit.sales.book.received} 余股={hit.sales.book.shares} 现金={hit.sales.book.cash}。"
