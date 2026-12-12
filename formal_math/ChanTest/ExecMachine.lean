module

public import Chan.Exec.Machine
public import Chan.Proofs.CanonicalTowerExistence

/-!
# 逐前缀执行体的小例与账本边界（#2756）

两种级别规则共用原 K 线、包含策略、笔规则及线段设置。任意行情上的保证来自主线
精化定理；具体小例核对易错的落定边界、相等极值以及追加导致撤回的情形。
-/

@[expose] public section

namespace ChanTest.ExecMachine

open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Defs.Level
open Chan.Defs.Center Chan.Defs.Signal Chan.Exec Chan.Proofs.CanonicalTower

abbrev rC : BlockRule.{0} := carryNineRule CarryNineParams.default
abbrev rS := sameLevelRule 0 rC

def cfg (r : BlockRule.{0}) : ExecConfig.{0} :=
  ⟨⟨.up⟩, ⟨oldPenRule, .preferEarlier⟩, .main, 0, r, .firstSegment⟩

/-- 这两种配置对任意原始行情的切点均可解码。 -/
theorem locked_isSome (h : List (Bar Int)) :
    (execLevelTower? (cfg rC) h).isSome = true ∧ (execLevelTower? (cfg rS) h).isSome = true :=
  ⟨execLevelTower_isSome _ _ carry_det carry_minThree,
   execLevelTower_isSome _ _ (sameLevel_zero_det _) (sameLevel_zero_minThree _)⟩

def point (x : Int) : Bar Int := ⟨x, x, le_rfl⟩

def wingHistory : List (Bar Int) := ([1, 3, 2, 2, 4] : List Int).map point

/-- 重复末根使暂态分型的右侧原 K 来源后移一根；其后才有落定窗口。 -/
theorem wingPrefixes :
    (execPrefixes (cfg rC) wingHistory).map (fun s =>
      s.fractals.map (fun f => (f.first, f.right.source.last))) =
        [[], [], [], [(0, 2)], [(0, 3)], [(0, 3), (1, 4)]] := by
  decide +kernel

def penStateAfter (n : Nat) : PenState Int :=
  (execMachine (cfg rC)).run (wingHistory.take n)

/-- 前四根读得到暂态分型，但尚未持久入栈；第五根只折入刚落定的分型。 -/
theorem pendingThenFolded :
    (penStateAfter 4).folded = 0 ∧ (penStateAfter 4).stack.length = 0 ∧
    (penStateAfter 5).folded = 1 ∧ (penStateAfter 5).stack.length = 1 := by
  decide +kernel

def tieBars := ([1, 0, 1, 2, 3, 4, 3, 4, 3] : List Int).map point

def penEdges (tie : PenTiePolicy) :=
  ((penMachine ⟨.up⟩ ⟨oldPenRule, tie⟩).eval tieBars).map
    fun p => (p.start.pivot.first, p.stop.pivot.first)

/-- 相等极值的破平策略进入执行体，不可把晚取默认为早取。 -/
theorem tieChanges : penEdges .preferEarlier = [(0, 4)] ∧ penEdges .preferLater = [(0, 6)] := by
  decide +kernel

def interp : List Nat → List Nat
  | a :: b :: rest =>
    let leg := if a ≤ b then (List.range (b - a)).map (fun t => a + t)
      else (List.range (a - b)).map (fun t => a - t)
    leg ++ interp (b :: rest)
  | [a] => [a]
  | [] => []

/-- 撤销样例；输入只有 K 线，没有直接传入笔或段。 -/
def wipe (m : Nat) : List (Bar Int) :=
  let path := [5, 1] ++ (List.range m).flatMap (fun _ => [9, 5, 13, 9, 17, 9, 13, 5, 9, 1]) ++ [17]
  (interp path ++ [18, 0, 1]).map fun x => point (x + 1)

def counts (h : List (Bar Int)) :=
  let s := (execMachine (cfg rC)).eval h
  (s.pens.length, s.segs.length, s.base.items.length)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2200000 in
/-- 第 88 根撤回前缀构出的 11 笔和两段。 -/
theorem lastBarWipe :
    (wipe 1).length = 88 ∧ counts (wipe 1).dropLast = (11, 2, 2) ∧ counts (wipe 1) = (0, 0, 0) := by
  decide +kernel

universe u
variable {P : Type u} [LinearOrder P]

/-- 仅在局部切点为 [0]、无完成块的层上构造测试账本。 -/
def topLedger (r : BlockRule.{u}) (depth : Nat) (xs : List (Seg P)) (cz : Option (Center P))
    (spec : ∀ z ∈ cz.toList, z.stop ≤ xs.length ∧ xs.extract z.start z.stop = z.cover) :
    StageLedger r depth xs [0] where
  validMarks := by simp
  price i := DirectedEndpoints.fromSeg xs[i.val]
  legal := by simp
  completed := []
  aligned := rfl
  centers := cz.toList
  chronological := by cases cz <;> simp
  actual := spec
  respectsCuts := by
    intro z _ j hj
    simp only [List.mem_singleton] at hj
    subst j
    exact Or.inl (Nat.zero_le _)
  accounts := by simp
  origin := 0
  originBounded := Nat.zero_le _

def certifyWindow (ledgerOn : Bool) (r : BlockRule.{u}) (depth i j : Nat) (xs : List (Seg P))
    (marks : List Nat) : Option (StageLedger r depth xs marks) :=
  let cz := if ledgerOn then window? xs i j else none
  if eq : marks = [0] then some (eq ▸ topLedger r depth xs cz (by
    intro v hv
    have w : window? xs i j = some v := by
      cases ledgerOn with
      | false => simp [cz] at hv
      | true => simpa [cz] using hv
    obtain ⟨a, b, c, e⟩ := windowFields w
    rw [a, b]
    exact ⟨c, e⟩))
  else none

/-- 同一窗口存在，并不迫使无完成块的合法账本列出它。 -/
theorem twoAdmissible (r : BlockRule.{u}) (depth i j : Nat) {xs : List (Seg P)} {z : Center P}
    (win : window? xs i j = some z) :
    (certifyWindow false r depth i j xs [0]).map StageLedger.centers = some [] ∧
    (certifyWindow true r depth i j xs [0]).map StageLedger.centers = some [z] := by
  simp [certifyWindow, win, topLedger]

/-- 21 个等长的四拍区间，首尾各补一根。转折值乘 4，区间内部线性插值。 -/
def sourceBars : List (Bar Int) :=
  let xs : List Int :=
    [10, 99, 98, 100, 21, 22, 20, 79, 78, 80, 61, 62, 60, 89, 88, 90, 41, 42, 40, 49, 48, 50]
  let mid := (xs.zip xs.tail).flatMap fun (a, b) => [4 * a, 3 * a + b, 2 * a + 2 * b, a + 3 * b]
  (41 :: mid ++ [200, 199]).map point

def sourceRead : Status (Observed Int) → Bool
  | .observed x =>
    let pair := fun (s : Span) => (s.first, s.last)
    x.third && (x.zone.core.lo, x.zone.core.hi) == (240, 320) &&
      (x.zone.hull.lo, x.zone.hull.hi) == (80, 360) &&
      x.covered.baseEdges == [2, 3, 4, 5, 6] &&
      x.covered.bars.map pair == [(25, 37), (37, 49), (49, 61), (61, 73)] &&
      x.leave.map pair == some (61, 73) && x.back.map pair == some (73, 85)
  | _ => false

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
/-- 第 2 至 5 段覆盖四个闭跨度、五个底层边界。回试在窗外，不能多切进覆盖。 -/
theorem windowSources :
    sourceRead (machineRead (cfg rC) sourceBars 0 2 6 .down 5) = true ∧
    sourceRead (readSnapshot (cfg rS) ((execMachine (cfg rS)).eval sourceBars) 0 2 6 .down 5) = true := by
  decide +kernel

def bookAt (r : BlockRule.{0}) (on : Bool) (side : Dir) :=
  bookThird? (cfg r) sourceBars 0 (certifyWindow on r 0 2 6) 0 side 5

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
/-- 同一个几何窗。进位账可收可不收；同级别已有完成块，空完成块认证器必须拒签。 -/
theorem bookOutcomes :
    bookAt rC true .down = some (some true) ∧ bookAt rC true .up = some (some false) ∧
    bookAt rC false .down = some none ∧ bookAt rS true .down = none ∧
    ((execStage (cfg rS) sourceBars 0).join.map Prod.snd) = some [0, 3, 6] := by
  decide +kernel

/-- 进位没有上层，同级别的上层只有两段，尚不足成枢。 -/
def twoStatuses : Bool :=
  match machineRead (cfg rC) sourceBars 1 0 3 .down 3,
        machineRead (cfg rS) sourceBars 1 0 3 .down 3 with
  | .noLayer, .noWindow => true
  | _, _ => false

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem distinguishMissing : twoStatuses = true := by
  decide +kernel

end ChanTest.ExecMachine
