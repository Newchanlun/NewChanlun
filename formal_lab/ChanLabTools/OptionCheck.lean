module

public import Chan.Defs.Base.Instance
public import Chan.Defs.Level.CarryNine
public import Chan.Defs.Level.TrendType
public import ChanLab.Proved.Tower.RewriteDynamics
public import ChanLabTools.SmallModel
public import ChanLabTools.TowerSettled
public import ChanLabTools.TowerRewrite
public import ChanLabTools.TrendFormingCheck

/-!
# #2634 猜想第三批庚（期权替代正股敞口）：O1、O4、R1 至 R4 的证伪与读数工具

本模块不入研究库台账，提供改题后全部六条猜想的可判定证伪与统计入口：
1. **O1（到期日下界，K 线数）**：核对 `oldPenRule`、`newPenRule`、`sixBarPenRule` 下的单笔与单基底段
   原始 K 线跨度紧性样例，并对随机原始 K 线列做抽样核验；
2. **O4（三买后价格重心上移，直接供 #2732 第 2 问）**：对比主线 `firstSeedFrom (k + 1)` 与定义正本 Z-5
   `firstSeedFrom (k + 2)` 两种起扫口径，检验后枢核下沿是否严格大于前枢核上沿（向上与向下对偶），
   记录五种 `RelPos` 分布、分层失败数与最短反例；
3. **R1（结构最优替代行权价）**：在结构保护成立的前缀延长上（`ys.drop j` 全部严格高于 `GG`），
   检验 `K ≤ GG` 时行权价 `K` 的看涨内在价值 `max(s - K, 0)` 在所有段端点上 1:1 复制正股盈亏，
   并在 `Int` 价格网格上同步检验 `K = GG + 1`（离散一跳）与 `K ≥ GG + 2`（价外断开）的锐度；
4. **R2（结构失效时替代看涨的状态）**：在首块切点改写首次可观察前缀 `ys.take j'` 上，
   检验存在回试段起段端点 `s ≤ GG`（看涨内在价值 `max(s - GG, 0) = 0`，即平值或价外），
   且同期正股自入场价 `p = leave.zigEnd` 起的回撤满足 `p - GG ≤ p - s`（并检验严格 `< GG` 锐度）；
5. **R3（趋势确立后全程价内）**：分别按主线 `k + 1` 与 Z-5 `k + 2` 两种起扫口径，
   当首个后枢为 `separatedUp` 时，分别检验：
   - 所有 Z 段（含端点）是否严格高于 `GG`；
   - 回试段至后枢结束全部段（含非 Z 段）是否严格高于 `GG`；
   - 仅当 `n = k + 1` 或后枢长为奇数或 `n = k + 3` 时全部段是否严格高于 `GG`；
   当首个后枢为 `expansionUp` 时，检验是否必存在回试段起至后枢结束的某段端点 `≤ GG`；
6. **R4（滚动行权价单调）**：检验所有两两 `separatedUp` 中枢链的 `GG` 严格递增性，
   同时搜索 `expansionUp` 打断滚动时 `GG₂ ≤ GG₁` 与 `GG₂ < GG₁` 的最短反例。
-/

@[expose] public section

namespace ChanLabTools.OptionCheck

open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower
open ChanLab.Tower ChanLabTools.SmallModel ChanLabTools.TowerSettled ChanLabTools.TowerRewrite
open ChanLabTools.TrendFormingCheck

/-! ## 内在价值辅助函数（整数价位） -/

/-- 行权价 `K` 的看涨期权内在价值 `max (s - K) 0`（`Int` 口径）。 -/
def callIntrinsicInt (K s : Int) : Int := max (s - K) 0

/-! ## O1：基底段原始 K 线紧性样例与随机 K 线验证 -/

/-- 将点价列表转为无宽原始 K 线 `Bar Nat`。 -/
def ptBars (ps : List Nat) : List (Bar Nat) :=
  ps.map fun p => ⟨p, p, le_rfl⟩

/-- 15 根无包含原始 K 线（`oldPenRule` 与 `newPenRule` 通用紧性样例，恰产 3 笔、1 条完整向上线段）。 -/
def o1TightRaw15 : List (Bar Nat) :=
  ptBars [2, 0, 1, 2, 3, 5, 4, 3, 2, 1, 2, 3, 4, 6, 5]

/-- 18 根无包含原始 K 线（`sixBarPenRule` 紧性样例，恰产 3 笔、1 条完整向上线段）。 -/
def o1TightRaw18 : List (Bar Nat) :=
  ptBars [2, 0, 1, 2, 3, 4, 6, 5, 4, 3, 2, 1, 2, 3, 4, 5, 7, 6]

/-- 检查单条原始 K 线列在给定笔规则下的每笔与每段跨度下界。 -/
def checkO1One (r : PenRule) (raw : List (Bar Nat)) : Nat × Nat × Nat × Nat := Id.run do
  let policy : InitIncludePolicy := ⟨.up⟩
  let bars := klineNormalize policy raw
  let pens := parsePens r bars .preferEarlier
  let segs := segmentTrace .main pens 0
  let baseSegs := ((segmentBase policy r 0 .main).build raw).seq.items
  let minStep := max r.minMergedSpan (r.minRawSpan + 1)
  let mut penFail := 0
  for p in pens do
    if p.source.last - p.source.first < minStep then
      penFail := penFail + 1
  let mut segFail := 0
  for s in baseSegs do
    if s.source.last - s.source.first < 3 * minStep then
      segFail := segFail + 1
  let mut chainFail := 0
  for idx in [0 : baseSegs.length] do
    match baseSegs[idx]?, baseSegs[idx + 1]? with
    | some s1, some s2 =>
      if s2.source.first < s1.source.last then
        chainFail := chainFail + 1
    | _, _ => pure ()
  return (pens.length, segs.length, penFail + segFail + chainFail, baseSegs.length)

/-- 生成随机原始 K 线（含随机高低宽，可能触发包含合并）。 -/
def genRandomRawBars (len : Nat) (st0 : UInt64) : List (Bar Nat) × UInt64 := Id.run do
  let mut st := st0
  let mut cur : Nat := 20
  let mut out : Array (Bar Nat) := Array.mkEmpty len
  for _ in [0 : len] do
    st := nextRand st
    let delta : Int := ((st % 9).toNat : Int) - 4
    let nxtInt : Int := max 1 ((cur : Int) + delta)
    let lo : Nat := nxtInt.toNat
    st := nextRand st
    let w : Nat := (st % 5).toNat
    let hi : Nat := lo + w
    out := out.push ⟨lo, hi, Nat.le_add_right lo w⟩
    cur := lo
  return (out.toList, st)

/-- 跑 O1 紧性样例与随机原始 K 线核验。 -/
def runO1Check (samples : Nat) (seed0 : UInt64) : IO Unit := do
  let rules : List (String × PenRule) :=
    [("oldPenRule", oldPenRule), ("newPenRule", newPenRule), ("sixBarPenRule", sixBarPenRule)]
  IO.println "=== O1 紧性样例核验 ==="
  for (name, r) in rules do
    let raw := if name == "sixBarPenRule" then o1TightRaw18 else o1TightRaw15
    let bars := klineNormalize ⟨.up⟩ raw
    let pens := parsePens r bars .preferEarlier
    let segs := ((segmentBase ⟨.up⟩ r 0 .main).build raw).seq.items
    let spans := segs.map fun s => (s.source.first, s.source.last, s.source.last - s.source.first + 1)
    let (_, _, fails, _) := checkO1One r raw
    IO.println s!"  {name}: rawLen={raw.length} mergedLen={bars.length} pens={pens.length} segs={segs.length} spans={spans} fails={fails}"
  IO.println s!"=== O1 随机 K 线核验 (samples={samples}, seed={seed0}) ==="
  let mut st := seed0
  for (name, r) in rules do
    let mut totalPens := 0
    let mut totalSegs := 0
    let mut totalFails := 0
    let mut minSegRawDiff := 999999
    let mut minPenRawDiff := 999999
    for _ in [0 : samples] do
      let (raw, st') := genRandomRawBars 80 st
      st := st'
      let (pc, sc, fl, _) := checkO1One r raw
      totalPens := totalPens + pc
      totalSegs := totalSegs + sc
      totalFails := totalFails + fl
      let bars := klineNormalize ⟨.up⟩ raw
      for p in parsePens r bars .preferEarlier do
        minPenRawDiff := min minPenRawDiff (p.source.last - p.source.first)
      for s in ((segmentBase ⟨.up⟩ r 0 .main).build raw).seq.items do
        minSegRawDiff := min minSegRawDiff (s.source.last - s.source.first)
    IO.println s!"  {name}: samples={samples} totalPens={totalPens} totalSegs={totalSegs} minPenDiff={minPenRawDiff} minSegDiff={minSegRawDiff} fails={totalFails}"
  (← IO.getStdout).flush

/-! ## O4、R1、R2、R3、R4 联合证伪统计结构 -/

structure OptionFalsifyStats where
  seqs : Nat := 0
  -- R1：结构保护区复制与锐度
  r1ProtChecks : Nat := 0
  r1LeGGFail : Nat := 0
  r1GtGGPlus1Break : Nat := 0
  -- R2（含 O2 时间引理）：失效首次可观察前缀上的状态与持仓对照
  r2RewUp : Nat := 0
  r2FailSeg : Nat := 0
  r2FailEnd : Nat := 0
  r2FailDrawdown : Nat := 0
  r2StrictLtGGFail : Nat := 0
  r2RewDn : Nat := 0
  r2DnFailSeg : Nat := 0
  r2DnFailEnd : Nat := 0
  firstR2EqGG : Option (Array Nat × Nat × Nat × Nat) := none
  -- O4：三买后价格重心上移（k+1 vs k+2）
  o4K1Up : Nat := 0
  o4K1UpFail : Nat := 0
  o4K1Dn : Nat := 0
  o4K1DnFail : Nat := 0
  o4K1RelUp : Array Nat := #[0, 0, 0, 0, 0]
  o4K2Up : Nat := 0
  o4K2UpFail : Nat := 0
  o4K2Dn : Nat := 0
  o4K2DnFail : Nat := 0
  o4K2N2Up : Nat := 0
  o4K2N2UpFail : Nat := 0
  o4K2N3Up : Nat := 0
  o4K2N3UpFail : Nat := 0
  o4K2RelUp : Array Nat := #[0, 0, 0, 0, 0]
  firstO4K2Cores : Option (Array Nat × Nat × Nat × Nat × Nat) := none
  firstO4K2ExpDn : Option (Array Nat × Nat × Nat × Nat × Nat) := none
  firstO4K2SepDn : Option (Array Nat × Nat × Nat × Nat × Nat) := none
  -- R3：趋势确立后全程价内（k+1 与 k+2 双口径，Z 段与非 Z 段分核）
  r3K1SepCount : Nat := 0
  r3K1SepZSegFail : Nat := 0
  r3K1SepAllSegFail : Nat := 0        -- 非 Z 末段可跌破 GG 的见证数
  r3K1SepAllExceptEvenLastFail : Nat := 0 -- 除 n=k+2 且后枢偶长末段外，应恒为 0
  r3K1ExpCount : Nat := 0
  r3K1ExpNoTouchFail : Nat := 0       -- expansionUp 必有端点 ≤ GG，应恒为 0
  r3K2SepCount : Nat := 0
  r3K2SepZSegFail : Nat := 0
  r3K2SepAllSegFail : Nat := 0
  r3K2SepAllExceptEvenLastFail : Nat := 0
  r3K2ExpCount : Nat := 0
  r3K2ExpNoTouchFail : Nat := 0
  firstR3K1NonZDip : Option (Array Nat × Nat × Nat × Nat × Nat × Nat) := none
  firstR3K2NonZDip : Option (Array Nat × Nat × Nat × Nat × Nat × Nat) := none
  -- R4：滚动行权价单调 + expansionUp 打断滚动
  r4SepPairs : Nat := 0
  r4SepGGFail : Nat := 0              -- separatedUp 必 GG1 < GG2，应恒为 0
  r4SepTriples : Nat := 0
  r4SepTripleFail : Nat := 0
  r4ExpPairs : Nat := 0
  r4ExpGGLe : Nat := 0                -- expansionUp 且 GG2 ≤ GG1
  r4ExpGGLt : Nat := 0                -- expansionUp 且 GG2 < GG1
  firstR4ExpGGLt : Option (Array Nat × Nat × Nat × Nat × Nat × Nat) := none

/-- 检查一段区间 `[loIdx, hiIdx)` 上每段两端点是否均严格高于 `gg`。 -/
def allSegsStrictAbove (ys : List (Seg Nat)) (loIdx hiIdx gg : Nat) : Bool :=
  (ys.extract loIdx hiIdx).all fun s => decide (gg < s.range.lo)

/-- 检查后枢所有 Z 段是否均严格高于 `gg`。 -/
def allZSegsStrictAbove (nxt : Center Nat) (gg : Nat) : Bool :=
  nxt.zSegs.all fun s => decide (gg < s.range.lo)

/-- 检查区间 `[loIdx, hiIdx)` 上是否存在某段终点 `zigEnd ≤ gg`。 -/
def anyEndLe (ys : List (Seg Nat)) (loIdx hiIdx gg : Nat) : Bool :=
  (ys.extract loIdx hiIdx).any fun s => decide (s.zigEnd ≤ gg)

/-- 在单条段列上执行 O4、R1、R2、R3、R4 联合证伪检查。 -/
def checkOptionFalsifyOne (st0 : OptionFalsifyStats) (key : Array Nat) (ys : List (Seg Nat)) :
    OptionFalsifyStats := Id.run do
  let n := ys.length
  let mut st := { st0 with seqs := st0.seqs + 1 }
  -- 1. 首块检验（R1 与 R2）
  match firstSeedFrom ys 0 with
  | none => pure ()
  | some seed0 =>
    let er0 := extRun ys seed0
    let j0 := seed0 + er0
    if er0 ≥ 3 && er0 < 9 && j0 < n then
      match Center.window? ys seed0 j0, ys[j0]? with
      | some zMax, some leave =>
        let gg := zMax.zZone.hull.hi
        let dd := zMax.zZone.hull.lo
        -- R1：若结构保护成立（回试段起全部严格高于 GG）且在 ys.take (j0+1) 首块为 j0
        if decide (zMax.leavesUp leave) then
          let allGtGG := (ys.drop j0).all fun s => decide (gg < s.range.lo)
          if allGtGG then
            let pref := ys.take (j0 + 1)
            match fastFirstDetail pref 0 with
            | some (jPref, 0, _) =>
              if jPref == j0 then
                st := { st with r1ProtChecks := st.r1ProtChecks + 1 }
                let p : Int := (leave.zigEnd : Int)
                let kGG : Int := (gg : Int)
                let okRep := (ys.drop j0).all fun s =>
                  let e1 : Int := (s.zigStart : Int)
                  let e2 : Int := (s.zigEnd : Int)
                  (callIntrinsicInt kGG e1 - callIntrinsicInt kGG p == e1 - p) &&
                  (callIntrinsicInt kGG e2 - callIntrinsicInt kGG p == e2 - p)
                if !okRep then
                  st := { st with r1LeGGFail := st.r1LeGGFail + 1 }
                let kHigh : Int := kGG + 2
                let breaksHigh := (ys.drop j0).any fun s =>
                  let e1 : Int := (s.zigStart : Int)
                  let e2 : Int := (s.zigEnd : Int)
                  (callIntrinsicInt kHigh e1 - callIntrinsicInt kHigh p != e1 - p) ||
                  (callIntrinsicInt kHigh e2 - callIntrinsicInt kHigh p != e2 - p)
                if breaksHigh then
                  st := { st with r1GtGGPlus1Break := st.r1GtGGPlus1Break + 1 }
            | _ => pure ()
        -- R2：若首块在全长上改写为评分 2 升级块 jFull > j0
        match fastFirstDetail ys 0 with
        | some (jFull, 2, _) =>
          if j0 < jFull then
            let pref := ys.take (j0 + 1)
            match fastFirstDetail pref 0 with
            | some (jPref, 0, _) =>
              if jPref == j0 then
                let slice := ys.extract j0 jFull
                if decide (zMax.leavesUp leave) then
                  st := { st with r2RewUp := st.r2RewUp + 1 }
                  let hasLeSeg := slice.any fun s => decide (s.range.lo ≤ gg)
                  let hasLeEnd := slice.any fun s => decide (s.zigEnd ≤ gg)
                  let hasLtSeg := slice.any fun s => decide (s.range.lo < gg)
                  let p : Int := (leave.zigEnd : Int)
                  let kGG : Int := (gg : Int)
                  let hasDrawdown := slice.any fun s =>
                    let e : Int := (s.zigEnd : Int)
                    decide (e ≤ kGG ∧ callIntrinsicInt kGG e = 0 ∧ p - kGG ≤ p - e)
                  if !hasLeSeg then st := { st with r2FailSeg := st.r2FailSeg + 1 }
                  if !hasLeEnd then st := { st with r2FailEnd := st.r2FailEnd + 1 }
                  if !hasDrawdown then st := { st with r2FailDrawdown := st.r2FailDrawdown + 1 }
                  if !hasLtSeg then
                    st := { st with
                      r2StrictLtGGFail := st.r2StrictLtGGFail + 1
                      firstR2EqGG := st.firstR2EqGG <|> some (key, seed0, j0, jFull) }
                if decide (zMax.leavesDown leave) then
                  st := { st with r2RewDn := st.r2RewDn + 1 }
                  let hasGeSeg := slice.any fun s => decide (dd ≤ s.range.hi)
                  let hasGeEnd := slice.any fun s => decide (dd ≤ s.zigEnd)
                  if !hasGeSeg then st := { st with r2DnFailSeg := st.r2DnFailSeg + 1 }
                  if !hasGeEnd then st := { st with r2DnFailEnd := st.r2DnFailEnd + 1 }
            | _ => pure ()
        | _ => pure ()
      | _, _ => pure ()
  -- 2. O4、R3、R4 检验：扫描所有最大延伸前枢的三类离开
  for seed in [0 : n] do
    if seed + 4 ≤ n then
      let er := extRun ys seed
      if er ≥ 4 then
        let j := seed + er
        if j < n then
          match Center.window? ys seed j with
          | none => pure ()
          | some z =>
            let gg := z.zZone.hull.hi
            -- 向上三类离开
            match z.departureIndex? .up ys with
            | none => pure ()
            | some k =>
              -- 口径 A：k + 1
              match firstSeedFrom ys (k + 1) with
              | none => pure ()
              | some n1 =>
                let er1 := extRun ys n1
                if er1 ≥ 3 then
                  let m1 := n1 + er1
                  match Center.window? ys n1 m1 with
                  | none => pure ()
                  | some nxt1 =>
                    let rp1 := relPos z.zZone nxt1.zZone
                    st := { st with
                      o4K1Up := st.o4K1Up + 1
                      o4K1RelUp := st.o4K1RelUp.modify (relCode rp1) (· + 1) }
                    if !(decide (z.core.hi < nxt1.core.lo)) then
                      st := { st with o4K1UpFail := st.o4K1UpFail + 1 }
                    -- R3（k + 1）
                    if rp1 == .separatedUp then
                      st := { st with r3K1SepCount := st.r3K1SepCount + 1 }
                      if !allZSegsStrictAbove nxt1 gg then
                        st := { st with r3K1SepZSegFail := st.r3K1SepZSegFail + 1 }
                      let allStrict := allSegsStrictAbove ys (k + 1) m1 gg
                      if !allStrict then
                        st := { st with
                          r3K1SepAllSegFail := st.r3K1SepAllSegFail + 1
                          firstR3K1NonZDip := st.firstR3K1NonZDip <|> some (key, seed, j, k, n1, m1) }
                        -- 检查例外是否仅限于 n1 == k + 2 且偶长末段
                        if !(n1 == k + 2 && (m1 - n1) % 2 == 0 && allSegsStrictAbove ys (k + 1) (m1 - 1) gg) then
                          st := { st with r3K1SepAllExceptEvenLastFail := st.r3K1SepAllExceptEvenLastFail + 1 }
                      -- R4：separatedUp 的 GG 严格单调
                      st := { st with r4SepPairs := st.r4SepPairs + 1 }
                      if !(decide (gg < nxt1.zZone.hull.hi)) then
                        st := { st with r4SepGGFail := st.r4SepGGFail + 1 }
                      -- R4 三连 separatedUp 检查
                      match nxt1.departureIndex? .up ys with
                      | some k2 =>
                        match firstSeedFrom ys (k2 + 1) with
                        | some n3 =>
                          let er3 := extRun ys n3
                          if er3 ≥ 3 then
                            match Center.window? ys n3 (n3 + er3) with
                            | some nxt3 =>
                              if relPos nxt1.zZone nxt3.zZone == .separatedUp then
                                st := { st with r4SepTriples := st.r4SepTriples + 1 }
                                if !(decide (gg < nxt1.zZone.hull.hi && nxt1.zZone.hull.hi < nxt3.zZone.hull.hi)) then
                                  st := { st with r4SepTripleFail := st.r4SepTripleFail + 1 }
                            | none => pure ()
                        | none => pure ()
                      | none => pure ()
                    else if rp1 == .expansionUp then
                      st := { st with r3K1ExpCount := st.r3K1ExpCount + 1 }
                      if !anyEndLe ys (k + 1) m1 gg then
                        st := { st with r3K1ExpNoTouchFail := st.r3K1ExpNoTouchFail + 1 }
                      -- R4：expansionUp 打断滚动
                      st := { st with r4ExpPairs := st.r4ExpPairs + 1 }
                      if decide (nxt1.zZone.hull.hi ≤ gg) then
                        st := { st with r4ExpGGLe := st.r4ExpGGLe + 1 }
                      if decide (nxt1.zZone.hull.hi < gg) then
                        st := { st with
                          r4ExpGGLt := st.r4ExpGGLt + 1
                          firstR4ExpGGLt := st.firstR4ExpGGLt <|> some (key, seed, j, k, n1, m1) }
              -- 口径 B：k + 2（定义正本 Z-5）
              match firstSeedFrom ys (k + 2) with
              | none => pure ()
              | some n2 =>
                let er2 := extRun ys n2
                if er2 ≥ 3 then
                  let m2 := n2 + er2
                  match Center.window? ys n2 m2 with
                  | none => pure ()
                  | some nxt2 =>
                    let rp2 := relPos z.zZone nxt2.zZone
                    let ok := decide (z.core.hi < nxt2.core.lo)
                    st := { st with
                      o4K2Up := st.o4K2Up + 1
                      o4K2RelUp := st.o4K2RelUp.modify (relCode rp2) (· + 1) }
                    if n2 == k + 2 then
                      st := { st with
                        o4K2N2Up := st.o4K2N2Up + 1
                        o4K2N2UpFail := st.o4K2N2UpFail + (if ok then 0 else 1) }
                    else
                      st := { st with
                        o4K2N3Up := st.o4K2N3Up + 1
                        o4K2N3UpFail := st.o4K2N3UpFail + (if ok then 0 else 1) }
                    if !ok then
                      st := { st with o4K2UpFail := st.o4K2UpFail + 1 }
                      if rp2 == .coresOverlap && st.firstO4K2Cores.isNone then
                        st := { st with firstO4K2Cores := some (key, seed, j, k, n2) }
                      if rp2 == .expansionDown && st.firstO4K2ExpDn.isNone then
                        st := { st with firstO4K2ExpDn := some (key, seed, j, k, n2) }
                      if rp2 == .separatedDown && st.firstO4K2SepDn.isNone then
                        st := { st with firstO4K2SepDn := some (key, seed, j, k, n2) }
                    -- R3（k + 2）
                    if rp2 == .separatedUp then
                      st := { st with r3K2SepCount := st.r3K2SepCount + 1 }
                      if !allZSegsStrictAbove nxt2 gg then
                        st := { st with r3K2SepZSegFail := st.r3K2SepZSegFail + 1 }
                      let allStrict := allSegsStrictAbove ys (k + 1) m2 gg
                      if !allStrict then
                        st := { st with
                          r3K2SepAllSegFail := st.r3K2SepAllSegFail + 1
                          firstR3K2NonZDip := st.firstR3K2NonZDip <|> some (key, seed, j, k, n2, m2) }
                        if !(n2 == k + 2 && (m2 - n2) % 2 == 0 && allSegsStrictAbove ys (k + 1) (m2 - 1) gg) then
                          st := { st with r3K2SepAllExceptEvenLastFail := st.r3K2SepAllExceptEvenLastFail + 1 }
                    else if rp2 == .expansionUp then
                      st := { st with r3K2ExpCount := st.r3K2ExpCount + 1 }
                      if !anyEndLe ys (k + 1) m2 gg then
                        st := { st with r3K2ExpNoTouchFail := st.r3K2ExpNoTouchFail + 1 }
            -- 向下三类离开（O4 对偶）
            match z.departureIndex? .down ys with
            | none => pure ()
            | some k =>
              match firstSeedFrom ys (k + 1) with
              | some n1 =>
                let er1 := extRun ys n1
                if er1 ≥ 3 then
                  match Center.window? ys n1 (n1 + er1) with
                  | some nxt1 =>
                    st := { st with
                      o4K1Dn := st.o4K1Dn + 1
                      o4K1DnFail := st.o4K1DnFail + (if decide (nxt1.core.hi < z.core.lo) then 0 else 1) }
                  | none => pure ()
              | none => pure ()
              match firstSeedFrom ys (k + 2) with
              | some n2 =>
                let er2 := extRun ys n2
                if er2 ≥ 3 then
                  match Center.window? ys n2 (n2 + er2) with
                  | some nxt2 =>
                    st := { st with
                      o4K2Dn := st.o4K2Dn + 1
                      o4K2DnFail := st.o4K2DnFail + (if decide (nxt2.core.hi < z.core.lo) then 0 else 1) }
                  | none => pure ()
              | none => pure ()
  return st

def printFalsifyStats (tag : String) (s : OptionFalsifyStats) (ms : Nat) : IO Unit := do
  IO.println s!"[{tag}] seqs={s.seqs} ms={ms}"
  IO.println s!"  R1: prot={s.r1ProtChecks} leGG_fail={s.r1LeGGFail} kGG+2_breaks={s.r1GtGGPlus1Break}"
  IO.println s!"  R2: rewUp={s.r2RewUp} failSeg={s.r2FailSeg} failEnd={s.r2FailEnd} failDD={s.r2FailDrawdown} eqGG_wit={s.r2StrictLtGGFail} | rewDn={s.r2RewDn} failSeg={s.r2DnFailSeg} failEnd={s.r2DnFailEnd}"
  IO.println s!"  O4-k1: up={s.o4K1Up}/{s.o4K1UpFail} dn={s.o4K1Dn}/{s.o4K1DnFail} relUp={s.o4K1RelUp}"
  IO.println s!"  O4-k2: up={s.o4K2Up}/{s.o4K2UpFail} dn={s.o4K2Dn}/{s.o4K2DnFail} n2={s.o4K2N2Up}/{s.o4K2N2UpFail} n3={s.o4K2N3Up}/{s.o4K2N3UpFail} relUp={s.o4K2RelUp}"
  IO.println s!"  R3-k1: sep={s.r3K1SepCount} zFail={s.r3K1SepZSegFail} allFail={s.r3K1SepAllSegFail} excFail={s.r3K1SepAllExceptEvenLastFail} | exp={s.r3K1ExpCount} noTouchFail={s.r3K1ExpNoTouchFail}"
  IO.println s!"  R3-k2: sep={s.r3K2SepCount} zFail={s.r3K2SepZSegFail} allFail={s.r3K2SepAllSegFail} excFail={s.r3K2SepAllExceptEvenLastFail} | exp={s.r3K2ExpCount} noTouchFail={s.r3K2ExpNoTouchFail}"
  IO.println s!"  R4: sepPairs={s.r4SepPairs}/{s.r4SepGGFail} triples={s.r4SepTriples}/{s.r4SepTripleFail} | expPairs={s.r4ExpPairs} ggLe={s.r4ExpGGLe} ggLt={s.r4ExpGGLt}"
  if s.firstR2EqGG.isSome then IO.println s!"  wit R2_eqGG: {repr s.firstR2EqGG}"
  if s.firstO4K2Cores.isSome then IO.println s!"  wit O4_k2_cores: {repr s.firstO4K2Cores}"
  if s.firstO4K2ExpDn.isSome then IO.println s!"  wit O4_k2_expDn: {repr s.firstO4K2ExpDn}"
  if s.firstO4K2SepDn.isSome then IO.println s!"  wit O4_k2_sepDn: {repr s.firstO4K2SepDn}"
  if s.firstR3K1NonZDip.isSome then IO.println s!"  wit R3_k1_nonZDip: {repr s.firstR3K1NonZDip}"
  if s.firstR3K2NonZDip.isSome then IO.println s!"  wit R3_k2_nonZDip: {repr s.firstR3K2NonZDip}"
  if s.firstR4ExpGGLt.isSome then IO.println s!"  wit R4_exp_ggLt: {repr s.firstR4ExpGGLt}"
  (← IO.getStdout).flush

/-- 3 到 `hi` 段全量穷举证伪。 -/
def falsifyExact (lo hi : Nat) : IO Unit := do
  for n in [lo : hi + 1] do
    let t0 ← IO.monoMsNow
    let ref ← IO.mkRef ({} : OptionFalsifyStats)
    visitZigzag n fun key _ => do
      let xs := prices key.toList
      ref.modify fun st => checkOptionFalsifyOne st key xs
    let s ← ref.get
    let t1 ← IO.monoMsNow
    printFalsifyStats s!"Exact n={n}" s (t1 - t0)

/-- 分片全量穷举证伪（用于 9 段 4 进程并行）。 -/
def falsifyShard (n shardIdx shardCount : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let ref ← IO.mkRef ({} : OptionFalsifyStats)
  visitZigzag n fun key _ => do
    if key[0]! % shardCount == shardIdx then
      let xs := prices key.toList
      ref.modify fun st => checkOptionFalsifyOne st key xs
  let s ← ref.get
  let t1 ← IO.monoMsNow
  printFalsifyStats s!"Shard n={n} {shardIdx}/{shardCount}" s (t1 - t0)

/-- 10 段前件过滤穷举（分片并行）：
枚举 8 段全量序型，筛选首枢 `firstSeedFrom xs8 0 = some 0`、同核延伸 `extRun xs8 0 = 4` 且确立向上三类离开的
全部 8 段前缀（精确覆盖从首枢 `[0..4)` 向上三买出发至 10 段的全部 R1、R2、O4 双口径、R3 双口径与 R4 延长），
对其全部 2 步序型延长至 10 段逐一核验。 -/
def falsifyLen10FilteredShard (shardIdx shardCount : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let ref ← IO.mkRef ({} : OptionFalsifyStats)
  let prefTotal ← IO.mkRef 0
  let prefKept ← IO.mkRef 0
  visitZigzag 8 fun key8 _ => do
    if key8[0]! % shardCount == shardIdx then
      prefTotal.modify (· + 1)
      let xs8 := prices key8.toList
      let mut keep := false
      if firstSeedFrom xs8 0 == some 0 && extRun xs8 0 == 4 then
        match Center.window? xs8 0 4 with
        | some z =>
          if z.departureIndex? .up xs8 == some 3 then
            keep := true
        | none => pure ()
      if keep then
        prefKept.modify (· + 1)
        for key9 in nextOrderTypes key8 do
          for key10 in nextOrderTypes key9 do
            let xs10 := prices key10.toList
            ref.modify fun st => checkOptionFalsifyOne st key10 xs10
  let s ← ref.get
  let t1 ← IO.monoMsNow
  printFalsifyStats s!"Len10_filtered {shardIdx}/{shardCount} (pref8={← prefKept.get}/{← prefTotal.get})" s (t1 - t0)

/-- 导出 15、17 段随机样本上的保护区与失效时刻事件（JSONL），供 Python 200 步美式 CRR 定价脚本读数。 -/
def exportGreeksEventsRandom (lens : List Nat) (samples : Nat) (seed0 : UInt64) : IO Unit := do
  let mut st := seed0
  for n in lens do
    for idx in [0 : samples] do
      let (ps, st') :=
        if idx % 2 == 0 then genRandomZigzag n st else TowerRewrite.genBoundedZigzag n st
      st := st'
      let xs := prices ps.toList
      match firstSeedFrom xs 0 with
      | none => pure ()
      | some seed0 =>
        let er0 := extRun xs seed0
        let j0 := seed0 + er0
        if er0 ≥ 3 && er0 < 9 && j0 < n then
          match Center.window? xs seed0 j0, xs[j0]? with
          | some zMax, some leave =>
            if decide (zMax.leavesUp leave) then
              let pref := xs.take (j0 + 1)
              match fastFirstDetail pref 0 with
              | some (jPref, 0, _) =>
                if jPref == j0 then
                  let gg := zMax.zZone.hull.hi
                  let dd := zMax.zZone.hull.lo
                  let pEnt := leave.zigEnd
                  let afterJ := xs.drop j0
                  let allGtGG := afterJ.all fun s => decide (gg < s.range.lo)
                  if allGtGG then
                    let sMin := afterJ.foldl (fun acc s => min acc (min s.zigStart s.zigEnd)) pEnt
                    let sEnd := (afterJ.getLast?.map Seg.zigEnd).getD pEnt
                    IO.println s!"\{\"len\":{n},\"kind\":\"prot\",\"dd\":{dd},\"gg\":{gg},\"pEntry\":{pEnt},\"sMin\":{sMin},\"sEnd\":{sEnd},\"er\":{er0}}"
                  else
                    match fastFirstDetail xs 0 with
                    | some (jFull, 2, _) =>
                      if j0 < jFull then
                        let slice := xs.extract j0 jFull
                        let sFail := slice.foldl (fun acc s => min acc s.zigEnd) pEnt
                        IO.println s!"\{\"len\":{n},\"kind\":\"fail\",\"dd\":{dd},\"gg\":{gg},\"pEntry\":{pEnt},\"sFail\":{sFail},\"j0\":{j0},\"jFull\":{jFull},\"er\":{er0}}"
                    | _ => pure ()
              | _ => pure ()
          | _, _ => pure ()
  (← IO.getStdout).flush

/-- 12 到 17 段随机样本证伪（每长度 `samples` 条，偶游走奇有界混合）。 -/
def falsifyRandom (lens : List Nat) (samples : Nat) (seed0 : UInt64) : IO Unit := do
  let mut st := seed0
  for n in lens do
    let t0 ← IO.monoMsNow
    let mut fs : OptionFalsifyStats := {}
    for idx in [0 : samples] do
      let (ps, st') :=
        if idx % 2 == 0 then genRandomZigzag n st else TowerRewrite.genBoundedZigzag n st
      st := st'
      let xs := prices ps.toList
      fs := checkOptionFalsifyOne fs ps xs
    let t1 ← IO.monoMsNow
    printFalsifyStats s!"Random n={n} x{samples} seed={seed0}" fs (t1 - t0)

end ChanLabTools.OptionCheck
