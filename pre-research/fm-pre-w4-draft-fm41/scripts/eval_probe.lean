import Chan.Defs.Dynamics.Divergence
import Chan.Defs.Limits.Liveness
import Chan.Proofs.DivergenceLimitsExtremeRef
import Chan.Proofs.ForceSpecBasics
import ChanTest.SignalWitnesses

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry
open Chan.Proofs.DivergenceLimitsExtremeRef Chan.Proofs.ForceSpecBasics
open Chan.Audit.Separation.Fm82ThirdPoints
open ChanTest.SignalWitnesses

namespace Fm41Probe

def mkSeg (d : Dir) (i j : Nat) (hij : i ≤ j) (lo hi : ℚ) (hlh : lo ≤ hi)
    (en ex : ℚ) (hen : lo ≤ en ∧ en ≤ hi) (hex : lo ≤ ex ∧ ex ≤ hi) : Seg ℚ :=
  Seg.ofBounds d ⟨lo, hi, hlh⟩ ⟨i, j, hij⟩ en ex hen hex

-- 1. 卖侧（上涨趋势背驰）简洁夹具（严格交替，含开放 c 段）
-- 段 0..2 成核 C1=[2,4], hull=[1,5]; 段 3 为连接段 b: 2->12 (幅 10);
-- 段 4..6 成核 C2=[10,12], hull=[9,13]; 开放段 c=[7,8]: 10->16 (幅 6 < 10, 新高 16 > 12, 现价 16 > C2.core.hi=12)
def sellTrendH : List ℚ := [4, 1, 5, 2, 12, 9, 13, 10, 16]
def sellTrendSteps : List (Seg ℚ) := legs [4, 1, 5, 2, 12, 9, 13, 10]

#eval do
  let c1 := Center.window? sellTrendSteps 0 3
  let c2 := Center.window? sellTrendSteps 4 7
  IO.println s!"sellTrend c1={c1.map (fun (z : Center ℚ) => (z.core.lo, z.core.hi, z.zZone.hull.lo, z.zZone.hull.hi))}"
  IO.println s!"sellTrend c2={c2.map (fun (z : Center ℚ) => (z.core.lo, z.core.hi, z.zZone.hull.lo, z.zZone.hull.hi))}"

-- 2. 非退化多点原始价格序列（每段跨多格，含内部折返）
def multiH : List ℚ := [4, 3, 1, 2, 5, 4, 2, 7, 5, 10, 14, 13, 11, 13, 16, 14, 12, 15, 13, 17, 18]
def multiW : ForceWindow := ⟨⟨6, 10, by decide⟩, ⟨16, 20, by decide⟩, none, by decide⟩
def multiSpecEp : ForceSpec := ⟨multiW, pricePotential, .endpointDiff, .interiorOnly⟩
def multiSpecPv : ForceSpec := ⟨multiW, pricePotential, .posVar, .interiorOnly⟩
def multiSpecSpd : ForceSpec := ⟨multiW, unitSpeedPotential, .posVar, .interiorOnly⟩

#eval do
  IO.println s!"multi ep: {evalForce multiSpecEp multiH .up .earlier}, {evalForce multiSpecEp multiH .up .later}, weaker={forceWeaker .strict multiSpecEp multiH .up}"
  IO.println s!"multi pv: {evalForce multiSpecPv multiH .up .earlier}, {evalForce multiSpecPv multiH .up .later}, weaker={forceWeaker .strict multiSpecPv multiH .up}"
  IO.println s!"multi spd: {evalForce multiSpecSpd multiH .up .earlier}, {evalForce multiSpecSpd multiH .up .later}, weaker={forceWeaker .strict multiSpecSpd multiH .up}"
  IO.println s!"multi MNE: {MakesNewExtreme multiH .up multiW.earlier multiW.later}"

-- 3. 创新高与力度独立四组合
def wIndep : ForceWindow := ⟨⟨0, 1, by decide⟩, ⟨2, 3, by decide⟩, none, by decide⟩
def specIndep : ForceSpec := ⟨wIndep, pricePotential, .endpointDiff, .interiorOnly⟩
def hTT : List ℚ := [0, 10, 8, 12]
def hTF : List ℚ := [0, 5, 4, 12]
def hFT : List ℚ := [0, 10, 5, 9]
def hFF : List ℚ := [0, 10, -2, 10]

#eval do
  for (name, h) in [("TT", hTT), ("TF", hTF), ("FT", hFT), ("FF", hFF)] do
    IO.println s!"indep {name}: MNE={MakesNewExtreme h .up wIndep.earlier wIndep.later}, strict={forceWeaker .strict specIndep h .up}, nonStrict={forceWeaker .nonStrict specIndep h .up}"

-- 4. 极值参照集 1101 见证
def h1101 : List ℚ := [18, 25, 18, 22, 19, 24]
def w1101 : ForceWindow := ⟨⟨2, 3, by decide⟩, ⟨4, 5, by decide⟩, some (⟨0, 3, by decide⟩, ⟨18, 20, by decide⟩), by decide⟩

#eval do
  IO.println s!"1101: C1={makesNewExtremeWith .earlierOnly 2 h1101 .up w1101}, C2={makesNewExtremeWith .betweenSegments 2 h1101 .up w1101}, C3={makesNewExtremeWith .earlierAndCover 2 h1101 .up w1101}, C4={makesNewExtremeWith .sinceTrendStart 2 h1101 .up w1101}"

-- 5. 背了又背 + 两枢底背驰不回拉而形成第三下跌中枢并续跌（9a + 9e）
-- C1=[0,3): [26,29,25,28] -> core=[26,28], hull=[25,29]
-- b1 (seg 3): 28 -> 18 (幅 10)
-- C2=[4,7): [18,21,17,20] -> core=[18,20], hull=[17,21], gapDown: 21 < 25!
-- c1 (opened at 7, h1 len 9): [20 -> 14] (幅 6 < 10, 新低 14 < 18, 现价 14 < 18=C2.core.lo)
-- 注意：此时在 h1 上 TrendDiv .down = true!
-- 现在走延拓 tail1 = [17, 13, 16, 12, 10]? 不，要求 tail1 不回拉到 C2.core.lo = 18，且自身形成 C3!
-- 让 seg7 (7->8): 20 -> 14 (幅 6), seg8 (8->9): 14 -> 16, seg9 (9->10): 16 -> 13, seg10 (10->11): 13 -> 15
-- 等等！C3=[8,11): [14,16,13,15] -> core=[14,15], hull=[13,16], gapDown 满足 16 < 17=C2.hull.lo!
-- 全程 tail1 = [16, 13, 15, 11] 中最大价是 16 < 18 = C2.core.lo，从未回拉 C2！
-- 且在 h2 = h1 ++ [16, 13, 15, 11] 上，C2 到 C3 的连接段是 seg 7 (20 -> 14, 幅 6)，
-- 开放离开段 c2 是 [11, 12] (15 -> 11, 幅 4 < 6, 新低 11 < 14, 现价 11 < 14=C3.core.lo)！
-- 二次在线趋势底背驰 TrendDiv .down = true！
def backH1 : List ℚ := [26, 29, 25, 28, 18, 21, 17, 20, 14]
def backTail : List ℚ := [16, 13, 15, 11]
def backH2 : List ℚ := backH1 ++ backTail
def backSteps1 : List (Seg ℚ) := legs [26, 29, 25, 28, 18, 21, 17, 20]
def backSteps2 : List (Seg ℚ) := legs [26, 29, 25, 28, 18, 21, 17, 20, 14, 16, 13, 15]

#eval do
  let c1 := Center.window? backSteps2 0 3
  let c2 := Center.window? backSteps2 4 7
  let c3 := Center.window? backSteps2 8 11
  IO.println s!"back c1={c1.map (fun (z : Center ℚ) => (z.core.lo, z.core.hi, z.zZone.hull.lo, z.zZone.hull.hi))}"
  IO.println s!"back c2={c2.map (fun (z : Center ℚ) => (z.core.lo, z.core.hi, z.zZone.hull.lo, z.zZone.hull.hi))}"
  IO.println s!"back c3={c3.map (fun (z : Center ℚ) => (z.core.lo, z.core.hi, z.zZone.hull.lo, z.zZone.hull.hi))}"

end Fm41Probe
