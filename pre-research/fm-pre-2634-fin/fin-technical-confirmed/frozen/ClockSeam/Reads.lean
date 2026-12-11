module
public import ClockSeam.Quotes
public import ChanLab.Proved.Signal.Certifier
public import Chan.Defs.Base.Fractal
public import Chan.Defs.Dynamics.Divergence

/-! # 同一前缀，同一窗，两类原生读取分开检查。 -/
namespace ClockSeam
open ChanLab.Fin.FiniteCallMarket ChanLab.Fin.GreeksTwoRows
open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Base Chan.Defs.Dynamics
@[expose] public section
noncomputable section

def around (ref : ℚ) (n : ℤ) := (n:ℚ) ≤ 100*(ref-1/5000)+1/2 ∧
  100*(ref+1/5000)+1/2 ≤ (n:ℚ)+1
instance (q : ℚ) (n : ℤ) : Decidable (around q n) := by unfold around; infer_instance

private theorem liftTick {x : ℝ} {ref : ℚ} {n : ℤ} (hx : |x-(ref:ℝ)| < 1/5000)
    (h : around ref n) : cents x = n := by
  have lo : ((n:ℚ):ℝ) ≤ ((100*(ref-1/5000)+1/2 : ℚ):ℝ) := Rat.cast_le.mpr h.1
  have hi : ((100*(ref+1/5000)+1/2 : ℚ):ℝ) ≤ (((n:ℚ)+1 : ℚ):ℝ) := Rat.cast_le.mpr h.2
  push_cast at lo hi
  exact tickCertified hx lo hi

theorem farTick (t : Time) (n : ℤ) (ht : 500 ≤ codeQ t) (hw : around (farRef t) n) :
    cents (farPrice t) = n := by
  have e := priceBand t ht
  have c : (farRef t : ℝ) = affineRef (codeQ t) := by
    unfold farRef affineRef; push_cast; rfl
  rw [←c] at e
  exact liftTick (lt_trans e (by norm_num)) hw

theorem nearTick (m t : Time) (n : ℤ) (h : t ≤ m) (ht : 500 ≤ codeQ t) (hm : 500 ≤ codeQ m)
    (hw : around (shortRef m t) n) : cents (nearPrice m t none) = n :=
  liftTick (shortBand m t h ht hm) hw

/-- 各拍都是同一原始价格历史下的条件均值。 -/
def farTape (w : Leaf) (ts : List Time) : List ℚ := ts.map fun t => (cents (historyMean t w (claim 81)) : ℚ)
def nearTape (w : Leaf) (m : Time) (ts : List Time) : List ℚ := ts.map fun t => (cents (nearPrice m t w) : ℚ)
def stockTape (w : Leaf) (ts : List Time) : List ℚ := ts.map fun t => (cents (stock t w) : ℚ)

/-- 按已排定日期拼报价：第 3 拍记录旧约结算价，第 4 拍起记录同 K 远月报价。 -/
def rolled (w : Leaf) (ts : List Time) := ts.map fun t =>
  (cents (if t ≤ 3 then nearPrice 3 t w else historyMean t w (claim 81)) : ℚ)

def tape4 : List Time := [0,1,2,3]
def tape5 : List Time := [0,1,2,3,4]

theorem fairFar (t : Time) : historyMean t none (claim 81) = farPrice t := rfl

local macro "far_num" : tactic => `(tactic| apply farTick <;> decide +kernel)
local macro "near_num" : tactic => `(tactic| apply nearTick <;> decide +kernel)

theorem prices :
    stockTape none tape5 = [100000,122600,101200,123800,102400] ∧
    farTape none tape5 = [65249,76520,65351,76622,65453] ∧
    nearTape none 3 tape4 = [65249,76519,65137,33800] ∧
    nearTape none 5 tape4 = [65249,76520,65351,76621] ∧
    rolled none tape5 = [65249,76519,65137,33800,65453] := by
  have f0 : cents (farPrice 0) = 65249 := by far_num
  have f1 : cents (farPrice 1) = 76520 := by far_num
  have f2 : cents (farPrice 2) = 65351 := by far_num
  have f3 : cents (farPrice 3) = 76622 := by far_num
  have f4 : cents (farPrice 4) = 65453 := by far_num
  have a0 : cents (nearPrice 3 0 none) = 65249 := by near_num
  have a1 : cents (nearPrice 3 1 none) = 76519 := by near_num
  have a2 : cents (nearPrice 3 2 none) = 65137 := by near_num
  have a3 : cents (nearPrice 3 3 none) = 33800 := by near_num
  have b0 : cents (nearPrice 5 0 none) = 65249 := by near_num
  have b1 : cents (nearPrice 5 1 none) = 76520 := by near_num
  have b2 : cents (nearPrice 5 2 none) = 65351 := by near_num
  have b3 : cents (nearPrice 5 3 none) = 76621 := by near_num
  constructor
  · norm_num [stockTape,tape5,cents,stock,value,seen,stockR,stockQ,Fin.isValue]
  · simp [farTape,nearTape,rolled,tape4,tape5,fairFar,f0,f1,f2,f3,f4,a0,a1,a2,a3,b0,b1,b2,b3,
      show ¬ (4:Time) ≤ 3 by decide]

/-- 每拍一个标价观测，低高同值；经原始包含处理，再取分型中心和类型。 -/
def turns (h : List ℚ) : List (Nat × FractalKind) :=
  (scanLocalFractals (klineNormalize ⟨.up⟩ (h.map (fun p => ⟨p,p,le_rfl⟩)))).map fun f => (f.center,f.kind)

theorem firstBreak :
    let s := stockTape none tape5
    let l := farTape none tape5
    let a := nearTape none 3 tape4
    (∀ k : Fin 4, turns (s.take k) = turns (a.take k)) ∧
    turns (s.take 4) = [(1,.top),(2,.bottom)] ∧ turns (l.take 4) = turns (s.take 4) ∧
    turns a = [(1,.top)] ∧
    turns s = [(1,.top),(2,.bottom),(3,.top)] ∧ turns l = turns s ∧
    turns (rolled none tape5) = [(1,.top),(3,.bottom)] := by
  dsimp only; rw [prices.1,prices.2.1,prices.2.2.1,prices.2.2.2.2]; decide +kernel

def window : ForceWindow := ⟨⟨0,1,by decide⟩,⟨2,3,by decide⟩,none,by decide⟩
def spec : ForceSpec := ⟨window,⟨fun _ x => x⟩,.endpointDiff,.interiorOnly⟩
def measure (h : List ℚ) :=
  (evalForce spec h .up .earlier, evalForce spec h .up .later,
   MakesNewExtreme h .up window.earlier window.later,
   forceWeaker .strict spec h .up, DivGeometry.passes .strict spec h .up window)

/-- m=5 在 t=3 尚未到期。相同两上涨窗、相同新高、相同全部端点序，
严格力度门却翻转。窗口坐标给定，不把 .passes 冒充在线趋势/盘整背驰。 -/
theorem sameWindow :
    let s := (stockTape none tape5).take 4
    let l := (farTape none tape5).take 4
    let a := nearTape none 5 tape4
    (∀ i j : Fin 4, s[i.val]! ≤ s[j.val]! ↔ a[i.val]! ≤ a[j.val]!) ∧
    turns s = turns a ∧
    measure s = (some 22600,some 22600,true,false,false) ∧
    measure l = (some 11271,some 11271,true,false,false) ∧
    measure a = (some 11271,some 11270,true,true,true) ∧
    (∀ k : Fin 4, DivGeometry.passes .strict spec (a.take k) .up window = false) := by
  dsimp only
  rw [prices.1,prices.2.1,prices.2.2.2.1]
  decide +kernel

/-- 各报价列分别进正式零层分解，再由相同两段号取同向窗。 -/
def actualWindow (h : List ℚ) : Option ForceWindow :=
  match ChanLab.Signal.decompAtDepth0? .maxExt
    (Chan.Defs.Level.carryNineRule Chan.Defs.Level.CarryNineParams.default) 0
    (ChanLab.Tower.segsOfPts h) with
  | none => none
  | some d => ForceWindow.ofDecomp? d 0 2 none

theorem windowReceipts :
    actualWindow ((stockTape none tape5).take 4) = some window ∧
    actualWindow ((farTape none tape5).take 4) = some window ∧
    actualWindow (nearTape none 5 tape4) = some window := by
  rw [prices.1,prices.2.1,prices.2.2.2.1]
  decide +kernel

end
end
end ClockSeam
