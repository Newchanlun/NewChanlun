import ChanExplore.AbsorbProof
import Chan.Defs.Base.Instance
import ChanTest.ClosedFixtures

namespace FM33.Absorb.Regression
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

/-- 与 AbsorbEval.rawBars 同构的整数点 K 线生成（全体价格同乘 4 以消去 /4、/2 分母，保序不变），
直接经受检 `klineNormalize ⟨.up⟩` 与 `parsePens oldPenRule` 解析成真实笔列，可在 Lean 内核归约。 -/
def rawBarsInt (vertices : List Int) : List (Bar Int) :=
  let edges := vertices.zip vertices.tail
  match edges.head?, edges.getLast? with
  | some (a,b), some (y,z) =>
    let pt (x : Int) : Bar Int := ⟨x, x, le_rfl⟩
    [pt (2*a+2*b)] ++
    edges.flatMap (fun (u,v) => [pt (4*u), pt (3*u+v), pt (2*u+2*v), pt (u+3*v)]) ++
    [pt (4*z), pt (2*y+2*z)]
  | _, _ => []

def pensOfInt (vertices : List Int) : List (Pen Int) :=
  parsePens oldPenRule (klineNormalize ⟨.up⟩ (rawBarsInt vertices))

def penSummary (ps : List (Pen Int)) : List (Dir × Int × Int) :=
  ps.map fun p => (p.dir, p.start.pivot.extreme, p.stop.pivot.extreme)

def expectedSummary (first : Dir) (vertices : List Int) : List (Dir × Int × Int) :=
  (vertices.zip vertices.tail).zipIdx.map fun ((a,b), i) =>
    (if i % 2 = 0 then first else first.flip, 4*a, 4*b)

def winInfo {P : Type _} [LinearOrder P] (ps : List (Pen P)) :
    Option (Nat × Option Nat × Nat × P × P × Bool) := do
  let w ← winner 0 0 ps
  let k := w.row.confirmIdx.getD 0
  let kept := decide ((w.cut.apply (ps.drop (w.size + 1)))[k - w.cut.extra]? = (ps.drop w.size)[k]?)
  return (w.size, w.row.confirmIdx, w.cut.extra,
    w.cut.head.start.pivot.extreme, w.cut.head.stop.pivot.extreme, kept)

/-- 审计 A5 最小例：顶点 0,1,0,3,0,3,1,2,0。新规则下确认笔 2→0 留在下标 4-2=2，不被并入。 -/
def a5Min : List (Pen Int) := FM33.Eval.pens [0,1,0,3,0,3,1,2,0]

theorem a5_min_regression :
    winInfo a5Min = some (3, some 4, 2, 3, 1, true) := by decide

/-- 审计 A5 真实 parsePens 例（同乘 4 消分母，经受检 klineNormalize + parsePens oldPenRule）：
顶点 0,6,2,10,4,10,6,8,5,7,3；43 根原始点 K 线解析为 10 笔，确认笔 8→5（乘4为 32→20）保留在下标 4-2=2。 -/
def a5Real : List (Pen Int) := pensOfInt [0,6,2,10,4,10,6,8,5,7,3]

theorem a5_real_exact :
    (rawBarsInt [0,6,2,10,4,10,6,8,5,7,3]).length = 43 ∧
    penSummary a5Real = expectedSummary .up [0,6,2,10,4,10,6,8,5,7,3] := by decide

theorem a5_real_regression :
    winInfo a5Real = some (3, some 4, 2, 40, 24, true) := by decide

/-- 审计 A5 真实例（未缩放顶点 0,6,2,10,4,10,6,8,5,7,3 的笔链）：确认笔 8→5 保留在下标 2，首笔收成 10→6。 -/
def a5RealChain : List (Pen Int) := FM33.Eval.pens [0,6,2,10,4,10,6,8,5,7,3]

theorem a5_real_chain_regression :
    winInfo a5RealChain = some (3, some 4, 2, 10, 6, true) := by decide

/-- 审计 A4 旧无并列反例：10,4,10,6,8,5,9,7,8,4。新规则下一次并入 10→6 (extra=2)，二次幂等 (extra=0)。 -/
def a4Old : List (Pen Int) := FM33.Eval.fromDir .down [10,4,10,6,8,5,9,7,8,4]

def reduceTwice {P : Type _} [LinearOrder P] (d : Dir) (ps : List (Pen P)) :
    Option (Nat × P × Nat × P) :=
  match ps with
  | [] => none
  | f :: xs => do
    let c1 ← reduce d f xs
    let c2 ← reduce d c1.head (xs.drop c1.extra)
    return (c1.extra, c1.head.stop.pivot.extreme, c2.extra, c2.head.stop.pivot.extreme)

theorem a4_old_counterexample_now_idem :
    reduceTwice .up a4Old = some (2, 6, 0, 6) := by decide

/-- 第 79 课上图的真实笔列（同乘 4 消分母，经受检 klineNormalize ⟨.up⟩ + parsePens oldPenRule）。 -/
def upper79 : List (Pen Int) := pensOfInt [9,5,8,4,12,5,9,7,11,4,6,1]

theorem upper79_exact :
    (rawBarsInt [9,5,8,4,12,5,9,7,11,4,6,1]).length = 47 ∧
    penSummary upper79 = expectedSummary .down [9,5,8,4,12,5,9,7,11,4,6,1] := by decide

private def isLinksChain (ps : List (Pen Int)) : Bool :=
  decide (ps.IsChain (fun a b => a.stop.pivot = b.start.pivot))

private def isNoTie (d : Dir) (tip : Int) (xs : List (Pen Int)) : Bool :=
  xs.all fun p => decide (p.dir = d) || decide (p.start.pivot.extreme ≠ tip)

private theorem isNoTie_iff (d : Dir) (tip : Int) (xs : List (Pen Int)) :
    isNoTie d tip xs = true ↔ noTie d tip xs := by
  simp only [isNoTie,noTie,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · intro h p hp rev
    rcases h p hp with eq | ne
    · exact absurd eq rev
    · exact ne
  · intro h p hp
    by_cases rev : p.dir = d
    · exact Or.inl rev
    · exact Or.inr (h p hp rev)

private def upper79_check : Bool :=
  match upper79.drop 3 with
  | f :: xs =>
    isLinksChain (f :: xs) &&
    decide (f.dir ≠ Dir.down) &&
    decide (fracIdx .down f.start.pivot.extreme f.stop.pivot.extreme 1 xs = some 4) &&
    isNoTie .down f.start.pivot.extreme (xs.take 4) &&
    !isNoTie .down f.start.pivot.extreme xs
  | [] => false

private theorem upper79_check_true : upper79_check = true := by decide

/-- 改二推论（内核验证）：第 79 课上图的真实笔列在首段分界（drop 3）处满足放宽后的无并列前提
（整条后缀 noTie 不成立），因此 A1 正向与逆向的结论对它均成立。 -/
theorem lesson79_upper_A1 :
    ∃ f xs, upper79.drop 3 = f :: xs ∧
      (f :: xs).IsChain links ∧
      f.dir ≠ .down ∧
      fracIdx .down f.start.pivot.extreme f.stop.pivot.extreme 1 xs = some 4 ∧
      noTie .down f.start.pivot.extreme (xs.take 4) ∧
      ¬ noTie .down f.start.pivot.extreme xs ∧
      (∃ c, reduce .down f xs = some c ∧ 4 = c.extra + 2 ∧
        mainIdx .down c.head.start.pivot.extreme c.head.stop.pivot.extreme 1 (xs.drop c.extra) = some 2 ∧
        ∃ t, (c.apply xs)[2]? = some t ∧ (f :: xs)[4]? = some t) := by
  have h := upper79_check_true
  unfold upper79_check at h
  cases hdrop : upper79.drop 3 with
  | nil => simp [hdrop] at h
  | cons f xs =>
    rw [hdrop] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true',isLinksChain,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨ch,hr⟩,hit⟩,nt⟩,nfull⟩ := h
    have nt' : noTie .down f.start.pivot.extreme (xs.take 4) := (isNoTie_iff _ _ _).mp nt
    have nfull' : ¬ noTie .down f.start.pivot.extreme xs := by
      intro hf; have := (isNoTie_iff _ _ _).mpr hf; rw [this] at nfull; contradiction
    exact ⟨f,xs,rfl,ch,hr,hit,nt',nfull',A1_forward .down f xs 4 ch hr nt' hit⟩

end FM33.Absorb.Regression
