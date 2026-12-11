import Realized
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Defs.Dynamics
open ChanLab.Signal ChanLab.Tower Technical

private def guardIO (b : Bool) (s : String) : IO Unit :=
  unless b do throw <| IO.userError s
private def side (s : Dir) := if s = .up then "up" else "down"
private def kind : Option TrendKind → String
  | some .uptrend => "uptrend" | some .downtrend => "downtrend" | some .consolidation => "consolidation" | none => "none"
private def why : Option SegTermKind → String
  | some .noGap => "noGap" | some .secondFractal => "secondFractal" | none => "open"
private def phase : Option Phase → String
  | some .transition => "transition" | some .oscillation => "oscillation" | some .departure => "departure" | none => "none"
private def csv (l : List Nat) : String := String.intercalate "," (l.map toString)
private def output (root : System.FilePath) (file header : String) (rows : List String) : IO Unit :=
  IO.FS.writeFile (root / file) (String.intercalate "\n" (header :: rows) ++ "\n")
private def sr (s : Seg ℚ) : String :=
  s!"{side s.dir}\t{s.source.first}\t{s.source.last}\t{s.entry}\t{s.exit}\t{s.range.lo}\t{s.range.hi}"

def main (args : List String) : IO Unit := do
  let some out := (args[0]? : Option String) | throw <| IO.userError "用法：Consume.lean 输出目录"
  let root := System.FilePath.mk out
  IO.FS.createDirAll root
  let q := quotes
  let n := norm q
  let f := scanLocalFractals n
  let p := pens q
  let t := segmentTrace .main p 0
  let full := ((segmentBase ⟨.up⟩ oldPenRule 0 .main).build (q.map point)).seq.items
  let b := closed q
  guardIO (q.length == 1710 && q.all (0 < ·) && q.zipIdx.all (fun (x,i) => (x == 2 && i == 856) || (x > 2 && i != 856))) "正价或最低点"
  guardIO (n.length == 1709 && f.length == 427 && p.length == 426) "分型笔数"
  guardIO (t.map (fun s => why s.endedBy) == List.replicate 141 "noGap" ++ ["open"]) "终止方式"
  guardIO (t.zipIdx.all (fun (s,i) => s.firstPen == 3*i && s.more.isEmpty)) "三笔与投回原笔窗"
  guardIO (t.map Segment.toSeg == full && full == certFull && b == base) "解析器段全字段 / 内核证书"
  guardIO (Realized.certificate q).isSome "原 K 消费者未交出证明对象"
  let pricesOK := fun (s : Seg ℚ) =>
    q[s.source.first]? == some s.entry && q[s.source.last]? == some s.exit &&
    DivGeometry.bounds? q s.source == some (s.range.lo,s.range.hi)
  guardIO (full.all pricesOK) "段与实价源窗不符"
  output root "quotes.tsv" "raw_K\tlow\thigh" (q.zipIdx.map (fun (x,i) => s!"{i}\t{x}\t{x}"))
  output root "normalized.tsv" "i\tfirst_raw\tlast_raw\tlo\thi\tlowAt\thighAt" (n.zipIdx.map fun (x,i) =>
    s!"{i}\t{x.source.first}\t{x.source.last}\t{x.range.lo}\t{x.range.hi}\t{x.lowAt}\t{x.highAt}")
  output root "fractals.tsv" "i\tkind\tmerged_center\traw_extreme\tprice" (f.zipIdx.map fun (x,i) =>
    s!"{i}\t{if x.kind == .top then "top" else "bottom"}\t{x.center}\t{x.extremeAt}\t{x.extreme}")
  output root "pens.tsv" "i\tdir\tstart_raw\tstop_raw\tentry\texit" (p.zipIdx.map fun (x,i) =>
    s!"{i}\t{side x.dir}\t{x.source.first}\t{x.source.last}\t{x.start.pivot.extreme}\t{x.stop.pivot.extreme}")
  output root "segments.tsv" "i\tfirst_pen\tlast_pen\ttermination\tdir\tfirst_raw\tlast_raw\tentry\texit\tlo\thi" (t.zipIdx.map fun (x,i) =>
    s!"{i}\t{x.firstPen}\t{x.penSpan.last}\t{why x.endedBy}\t{sr x.toSeg}")
  let some tw := canonicalTower? rule coarseDir b | throw <| IO.userError "无规范塔"
  let some (levels,top) := tw.stages? | throw <| IO.userError "无实层"
  let stages := levels ++ [(top,[0])]
  let confirmed := confirmedCuts rule coarseDir b
  guardIO (confirmed == cutRows && tw.cuts == confirmed) "完成/确认的切点行"
  let mut stageRows := #[]
  let mut blockRows := #[]
  let mut centerRows := #[]
  let mut originRows := #[]
  let mut signalRows := #[]
  let mut counts := #[]
  let maxJ : StrengthJudge ℚ := fun _ _ _ _ => true
  for ((s,_marks),m) in stages.zipIdx do
    guardIO (s.items.all pricesOK) "粗层段与原报价不一致"
    for (v,i) in s.items.zipIdx do
      stageRows := stageRows.push s!"{m}\t{i}\t{s.raw[i]!}\t{s.raw[i+1]!}\t{sr v}"
    let ks := (s.raw.zipIdx.filter (·.1 == 71)).map (·.2)
    let confirmedLocal := confirmedRow rule m s.items
    let mut cnt := 0
    for o in List.range (s.items.length+2) do
      let d? := Decomposition.ofTowerStage? tw m (certifyStage centerPolicy rule m o)
      guardIO (d?.isSome == (o ≤ s.items.length)) "成功起点域"
      if let some d := d? then
        cnt := cnt+1
        guardIO (d.origin == o && d.depth == m && d.steps == s.items) "坐标错配"
        originRows := originRows.push s!"{m}\t{o}\t{csv d.marks}\t{csv confirmedLocal}\t{d.ledger.completed.length}"
        for c in d.ledger.completed do
          blockRows := blockRows.push s!"{m}\t{o}\t{c.first}\t{c.stop}\t{s.raw[c.first]!}\t{s.raw[c.stop]!}\t{kind (classifyTrend c)}\t{c.centers.length}"
        for z in d.ledger.centers do
          centerRows := centerRows.push s!"{m}\t{o}\t{z.start}\t{z.stop}\t{z.zZone.core.lo}\t{z.zZone.core.hi}\t{z.zZone.hull.lo}\t{z.zZone.hull.hi}"
        for k in ks do
          guardIO (noShape d k) "必要结构成立"
          for dir in [Dir.up,.down] do
            let a := firstPoint d maxJ dir k
            let b2 := (secondStrength? d maxJ dir k).isSome
            let c := thirdPoint d dir k
            guardIO (!(a || b2 || c)) "发现信号"
            signalRows := signalRows.push s!"{m}\t{o}\t{k}\t71\t{side dir}\t{tailRoom d k}\t{tailRoom d (k-2)}\t{phase (phaseAt d k)}\t{a}\t{b2}\t{c}"
    counts := counts.push cnt
  guardIO (counts == #[142,17,3] && signalRows.size == 324) "穷尽域"
  let some d := decompAtDepth? centerPolicy rule coarseDir 1 0 b | throw <| IO.userError "指定账不存在"
  guardIO (d.ledger.completed.map (fun c => (c.first,c.stop,kind (classifyTrend c))) ==
    [(0,8,"downtrend"),(8,16,"uptrend")] && confirmedRow rule 1 d.steps == [8,16]) "相邻趋势"
  guardIO (isThirdSell d 6 && isThirdBuy d 14 && Realized.cutAt b 1 6 == some 52 && Realized.cutAt b 1 14 == some 123) "正控"
  output root "stages.tsv" "m\tstep\tstart_cut\tend_cut\tdir\tfirst_raw\tlast_raw\tentry\texit\tlo\thi" stageRows.toList
  output root "origins.tsv" "m\to\tmarks\tconfirmed\tcompleted_count" originRows.toList
  output root "blocks.tsv" "m\to\tfirst\tstop\tstart_cut\tend_cut\tkind\tcenters" blockRows.toList
  output root "centers.tsv" "m\to\tfirst\tstop\tZD\tZG\tDD\tGG" centerRows.toList
  output root "signals.tsv" "m\to\tk\tbase_cut\tside\tfirst_room\tprior_room\tphase\tfirst_topJ\tsecond_topJ\tthird" signalRows.toList
  IO.println s!"1710 正价原K → {n.length} 合并K → {f.length} 分型 → {p.length} 笔 → {t.length} 技术段；{b.items.length} 段已终止。"
  IO.println s!"共同界 71 = 原K 856（2）。同塔完成块 [0,8) 下跌、[8,16) 上涨；确认行 {repr confirmed}。"
  IO.println s!"成功起点数 {repr counts}；{signalRows.size} 个两侧读数零命中。正式正控：6→52 三卖、14→123 三买。"
