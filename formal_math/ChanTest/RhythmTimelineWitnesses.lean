module
public import Chan.Defs.Signal.RhythmTimeline
public import ChanTest.RhythmWitnesses
@[expose] public section
namespace ChanTest.RhythmTimelineWitnesses
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Signal
open ChanTest.RhythmWitnesses
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

/-- 24 段的价格路径，末五段接在第二个完成块后面。 -/
def xs := segs [32,34,32,34,26,28,26,28,21,24,22,24,22,28,24,32,30,32,30,36,
  33,35,33,37,36]
/-- 中枢覆盖窗的起止下标。 -/
def windows := [(0,3),(4,7),(9,13),(15,18),(19,23)]
/-- 从价格段和覆盖窗构造中枢表。 -/
def zs := windows.filterMap fun (i,k) => Center.window? xs i k
/-- 止于 8 的第一块，含头两个中枢。 -/
def f : Finished xs :=
  ⟨0,8,by decide,zs.take 2,by decide,by decide,by decide⟩
/-- 止于 19 的第二块，含第三、第四个中枢。 -/
def g : Finished xs :=
  ⟨8,19,by decide,(zs.drop 2).take 2,by decide,by decide,by decide⟩
/-- 秩函数仅在起止下标为 `(0,8)` 或 `(8,19)` 时返回 `some 0`，不检查层深、段表或既往块首；确认标志恒为假。 -/
def rr : BlockRule.{0} where
  rank _ _ _ i k := if (i,k) == (0,8) || (i,k) == (8,19) then some 0 else none
  confirmed _ _ _ _ _ := false

/-- 深度零的持证分解。两个完成块分别止于 8、19，最后一个中枢在第二个完成块之后。 -/
def extended : Decomposition Nat :=
  ⟨0,rr,xs,[0,8,19],⟨by decide,fun i => DirectedEndpoints.fromSeg xs[i.val],
    by decide,[f,g],by decide,zs,by decide,by decide,by decide,by decide,0,by decide⟩,
    fun i => xs[i]?.map Seg.dir,fun _ _ => rfl⟩

/-- 换到指定起点后读取主干的单次构造结局。 -/
def outcome (o : Nat) (s : Dir) (c : Nat) :=
  (extended.reorigin? o).bind fun e => constructionOutcome? e j s c

/-- 19 处有两次不同起点、反侧且同时在进行的构造，各自的起点都是真实一类点。 -/
theorem overlap :
    firstPointAt extended j .up 8 = true ∧ firstPointAt extended j .down 19 = true ∧
    (extended.reorigin? 8).any (fun e => inConstruction e j .up 19) = true ∧
    (extended.reorigin? 19).any (fun e => inConstruction e j .down 19) = true := by decide +kernel

/-- 相邻有效切点从底直接转到顶，没有采到中间。 -/
theorem directSwitch :
    rhythmTimeline? .latestPoint extended j 18 = some .bottom ∧
    rhythmTimeline? .latestPoint extended j 19 = some .top := by decide +kernel

/-- 24 处最近的一卖构造已失败，早先的一买构造仍在进行，最近点策略读中间。 -/
theorem settledOverOlder :
    rhythmAnchor? .latestPoint extended j 24 = some 19 ∧ outcome 19 .down 24 = some .failed ∧
    outcome 8 .up 24 = some .forming ∧ rhythmTimeline? .latestPoint extended j 24 = some .middle := by
  decide +kernel

/-- 在此有限分解上，8 的首枢起于 9，切点 18 时已被起于 15 的枢替换。
从 18 到末尾首枢没有再成为最近枢；从 8 到末尾旧构造均没有结局。 -/
theorem stranded :
    extended.steps.length = 24 ∧
    ((extended.recent 8 12).map (·.start)) = some 9 ∧
    ((extended.recent 8 18).map (·.start)) = some 15 ∧
    (List.range 7).all (fun n => ((extended.recent 8 (18+n)).map (·.start)) != some 9) = true ∧
    (List.range 17).all (fun n => outcome 8 .up (8+n) == some .forming) = true := by
  decide +kernel

/-- 切点 24，最近点和最近活动分别取 19 和 8，读中间和底。 -/
theorem split24 :
    rhythmAnchor? .latestPoint extended j 24 = some 19 ∧
    rhythmAnchor? .latestActive extended j 24 = some 8 ∧
    rhythmTimeline? .latestPoint extended j 24 = some .middle ∧
    rhythmTimeline? .latestActive extended j 24 = some .bottom := by decide +kernel

namespace Four
/-- 四块路径，前三个完成块给出方向交替的一类点，第四个给出另一买点。 -/
def xs := segs [32,34,32,34,26,28,26,28,21,24,22,24,22,28,24,32,30,32,30,36,
  33,35,33,35,29,33,25,27,25,27,21,24,22,24,20,21,15,17,15,17,12]
/-- 四个完成块各自的两个实取中枢。 -/
def zs := [(0,3),(4,7),(9,13),(15,18),(20,24),(26,29),(30,34),(36,39)].filterMap
  fun (a,b) => Center.window? xs a b
/-- 从 `zs` 跳过前 `i` 座中枢，至多取接下来的两座，连同所给证明构造起止下标为 `a`、`b` 的完成块。 -/
def block (i a b : Nat) (h : (a < b ∧ b ≤ xs.length))
    (locality : ∀ z ∈ (zs.drop i).take 2, a ≤ z.start ∧ z.stop ≤ b ∧ xs.extract z.start z.stop = z.cover)
    (order : ((zs.drop i).take 2).Pairwise (fun x y => x.stop ≤ y.start))
    (cover : ∀ k ∈ List.range b, a ≤ k → k+3 ≤ b → CanSeedCenter xs k = true →
      ((zs.drop i).take 2).any (fun z => decide (k < z.stop ∧ z.start < k+3)) = true) :
    Finished xs := ⟨a,b,h,_,locality,order,cover⟩
/-- 四个区间均由秩零证书核准。 -/
def rule : BlockRule.{0} where
  rank _ _ _ i k := if [(0,8),(8,19),(19,30),(30,40)].contains (i,k) then some 0 else none
  confirmed _ _ _ _ _ := false
/-- 起点为零的持证四块分解。 -/
def path : Decomposition Nat :=
  ⟨0,rule,xs,[0,8,19,30,40],⟨by decide,fun i => DirectedEndpoints.fromSeg xs[i.val],by decide,
    [block 0 0 8 (by decide) (by decide) (by decide) (by decide),
     block 2 8 19 (by decide) (by decide) (by decide) (by decide),
     block 4 19 30 (by decide) (by decide) (by decide) (by decide),
     block 6 30 40 (by decide) (by decide) (by decide) (by decide)],by decide,zs,
    by decide,by decide,by decide,by decide,0,by decide⟩,fun i => xs[i]?.map Seg.dir,fun _ _ => rfl⟩
/-- 全段的一类买点恰在 8、30、40，卖点恰在 19。 -/
theorem points :
    (List.range 41).filter (firstPointAt path j .up) = [8,30,40] ∧
    (List.range 41).filter (firstPointAt path j .down) = [19] := by decide +kernel
/-- 35 处最近一买已失败，旧买和旧卖仍活动。最近点读中间，最近活动读顶。 -/
theorem split35 :
    (path.reorigin? 30).any (fun e => constructionOutcome? e j .up 35 == some .failed) = true ∧
    (path.reorigin? 8).any (fun e => inConstruction e j .up 35) = true ∧
    (path.reorigin? 19).any (fun e => inConstruction e j .down 35) = true ∧
    rhythmAnchor? .latestActive path j 35 = some 19 ∧
    rhythmTimeline? .latestPoint path j 35 = some .middle ∧
    rhythmTimeline? .latestActive path j 35 = some .top := by decide +kernel
end Four
namespace W17
/-- 该持证路径的价格段。 -/
def xs := segs [32, 34, 32, 34, 26, 28, 26, 28, 21, 23, 21, 23, 28, 30, 28, 30, 35, 33]
/-- 由指定覆盖窗读出的中枢。 -/
def zs := [(0, 3), (4, 7), (8, 11), (12, 15)].filterMap fun (a,b) => Center.window? xs a b
/-- 从 `zs` 跳过前 `i` 座中枢，至多取接下来的两座，连同所给证明构造起止下标为 `a`、`b` 的完成块。 -/
def block (i a b : Nat) (h : (a < b ∧ b ≤ xs.length))
    (locality : ∀ z ∈ (zs.drop i).take 2, a ≤ z.start ∧ z.stop ≤ b ∧ xs.extract z.start z.stop = z.cover)
    (order : ((zs.drop i).take 2).Pairwise (fun x y => x.stop ≤ y.start))
    (cover : ∀ k ∈ List.range b, a ≤ k → k+3 ≤ b → CanSeedCenter xs k = true →
      ((zs.drop i).take 2).any (fun z => decide (k < z.stop ∧ z.start < k+3)) = true) :
    Finished xs := ⟨a,b,h,_,locality,order,cover⟩
/-- 秩函数仅在起止下标为 `(0,8)` 或 `(8,16)` 时返回 `some 0`，不检查层深、段表或既往块首；确认标志恒为假。 -/
def rule : BlockRule.{0} where
  rank _ _ _ i k := if [(0, 8), (8, 16)].contains (i,k) then some 0 else none
  confirmed _ _ _ _ _ := false
/-- 深度为零，端点及中枢均有证书的分解。 -/
def path : Decomposition Nat :=
  ⟨0,rule,xs,[0, 8, 16],⟨by decide,fun i => DirectedEndpoints.fromSeg xs[i.val],by decide,
    [block 0 0 8 (by decide) (by decide) (by decide) (by decide),block 2 8 16 (by decide) (by decide) (by decide) (by decide)],by decide,zs,by decide,by decide,by decide,by decide,0,by decide⟩,fun i => xs[i]?.map Seg.dir,fun _ _ => rfl⟩
end W17
namespace W29
/-- 该持证路径的价格段。 -/
def xs := segs [32, 34, 32, 34, 26, 28, 26, 28, 21, 23, 21, 23, 28, 30, 28, 30, 35, 33, 35, 33, 28, 26, 28, 26, 21, 24, 22, 24, 20, 21]
/-- 由指定覆盖窗读出的中枢。 -/
def zs := [(0, 3), (4, 7), (8, 11), (12, 15), (16, 19), (20, 23), (24, 28)].filterMap fun (a,b) => Center.window? xs a b
/-- 从 `zs` 跳过前 `i` 座中枢，至多取接下来的两座，连同所给证明构造起止下标为 `a`、`b` 的完成块。 -/
def block (i a b : Nat) (h : (a < b ∧ b ≤ xs.length))
    (locality : ∀ z ∈ (zs.drop i).take 2, a ≤ z.start ∧ z.stop ≤ b ∧ xs.extract z.start z.stop = z.cover)
    (order : ((zs.drop i).take 2).Pairwise (fun x y => x.stop ≤ y.start))
    (cover : ∀ k ∈ List.range b, a ≤ k → k+3 ≤ b → CanSeedCenter xs k = true →
      ((zs.drop i).take 2).any (fun z => decide (k < z.stop ∧ z.start < k+3)) = true) :
    Finished xs := ⟨a,b,h,_,locality,order,cover⟩
/-- 秩函数仅在起止下标为 `(0,8)`、`(8,16)` 或 `(16,24)` 时返回 `some 0`，不检查层深、段表或既往块首；确认标志恒为假。 -/
def rule : BlockRule.{0} where
  rank _ _ _ i k := if [(0, 8), (8, 16), (16, 24)].contains (i,k) then some 0 else none
  confirmed _ _ _ _ _ := false
/-- 深度为零，端点及中枢均有证书的分解。 -/
def path : Decomposition Nat :=
  ⟨0,rule,xs,[0, 8, 16, 24],⟨by decide,fun i => DirectedEndpoints.fromSeg xs[i.val],by decide,
    [block 0 0 8 (by decide) (by decide) (by decide) (by decide),block 2 8 16 (by decide) (by decide) (by decide) (by decide),block 4 16 24 (by decide) (by decide) (by decide) (by decide)],by decide,zs,by decide,by decide,by decide,by decide,0,by decide⟩,fun i => xs[i]?.map Seg.dir,fun _ _ => rfl⟩
end W29
/-- U 由最近一类点定双活时的侧；V 在非新点双活时，优先最近已有中枢的活动构造的侧。
观察切点越界或此前及当下没有一类点时，U、V 都返回 `none`；其余情况下，有活动构造就取所选侧最晚的活动起点，没有活动构造就取最近的一类点。 -/
def unionChoose (v : Bool) (d : Decomposition Nat) (w : StrengthJudge Nat) (c : Nat) : Option Nat := do
  if d.steps.length < c then none else
    let es := (List.range (c+1)).flatMap fun k =>
      [Dir.up,.down].filterMap fun s => if firstPointAt d w s k then some (k,s) else none
    let last ← es.getLast?
    let live := es.filter fun p => (d.reorigin? p.1).any fun e => inConstruction e w p.2 c
    let b := live.any fun p => p.2 == .up
    let t := live.any fun p => p.2 == .down
    let pref := if b && t && v && last.1 != c then
        (live.reverse.find? fun p => (d.recent p.1 c).isSome).getD last else last
    let side := if b && !t then Dir.up else if t && !b then .down else pref.2
    return ((live.reverse.find? fun p => p.2 == side).getD last).1

/-- 在 `W17.path` 的非新切点 17，选择函数恒建议 8 的活动策略读底，最近活动策略读顶。 -/
theorem custom : rhythmTimeline? (.active fun _ _ _ => some 8) W17.path j 17 = some .bottom ∧
    rhythmTimeline? .latestActive W17.path j 17 = some .top := by decide +kernel

/-- 17 段末端，U 取 16 读顶，V 取 8 读底。 -/
theorem union17 :
    rhythmAnchor? (.active (unionChoose false)) W17.path j 17 = some 16 ∧
    rhythmAnchor? (.active (unionChoose true)) W17.path j 17 = some 8 ∧
    rhythmTimeline? (.active (unionChoose false)) W17.path j 17 = some .top ∧
    rhythmTimeline? (.active (unionChoose true)) W17.path j 17 = some .bottom := by decide +kernel

/-- 29 段末端，U 取 8 读底，V 取 16 读顶。 -/
theorem union29 :
    rhythmAnchor? (.active (unionChoose false)) W29.path j 29 = some 8 ∧
    rhythmAnchor? (.active (unionChoose true)) W29.path j 29 = some 16 ∧
    rhythmTimeline? (.active (unionChoose false)) W29.path j 29 = some .bottom ∧
    rhythmTimeline? (.active (unionChoose true)) W29.path j 29 = some .top := by decide +kernel
end ChanTest.RhythmTimelineWitnesses
