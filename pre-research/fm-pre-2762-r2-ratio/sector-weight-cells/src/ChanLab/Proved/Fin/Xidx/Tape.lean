module

public import Chan.Defs.Base.Instance
public import ChanLab.Proved.Signal.StructIso.Core
public import Mathlib.Data.Rat.Defs

/-! # 同一时钟上的两只股票和逐拍报价篮子（#2762 X3.4(b)）

甲乙丙各有 242 根点 K。P/Q 的控制价和到达端点的时刻相同，但在一个控制区间内，
P 先回摆，Q 后回摆。三列都从原 K 开始解析；下列完整段表只作输出证书。
-/

namespace ChanLab.Fin.Xidx
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Base ChanLab.Signal

@[expose] public section

def point (p : ℚ) : Bar ℚ := ⟨p, p, le_rfl⟩

/-- 同拍两列按给定权重合成。见证另外证明等长，故没有因 zip 丢拍。 -/
def mix (u v : ℚ) (p q : List ℚ) := p.zipWith (fun x y => u*x + v*y) q

/-- 向上初始、旧笔、从第 0 笔起按主段规解析。 -/
def parse (quotes : List ℚ) :=
  ((segmentBase ⟨.up⟩ oldPenRule 0 .main).build (quotes.map point)).seq.items

def pens (quotes : List ℚ) := parsePens oldPenRule (klineNormalize ⟨.up⟩ (quotes.map point))

def line (a b : ℚ) (n : Nat) := (List.range n).map fun i => a+(b-a)*i/n

/-- 每个控制区间内依次触及其有向差的 60%、40%、100%。
    中间两顶点在第 n₁、n₁+4 拍，n₁ 可以随股而异；端点时刻从不移动。 -/
def leg (a b : ℚ) (n₁ n₃ : Nat) :=
  let h := a+(b-a)*6/10
  let l := a+(b-a)*4/10
  line a h n₁ ++ line h l 4 ++ line l b n₃

/-- 原股报价构造器。两组样本均有 19 个控制价。 -/
def path (v : List ℚ) (special k : Nat) :=
  let sg : ℚ := if v.head! < v[1]! then 1 else -1
  line (v.head!+sg) v.head! 4 ++
    ((v.zip v.tail).zipIdx.flatMap fun ((a,b),j) => if j=special then leg a b k (28-k) else leg a b 4 4) ++
    [v.getLast!,v.getLast!+(if v.getLast! < v[v.length-2]! then 1 else -1)]

inductive World where | a | b | c
  deriving DecidableEq, Repr
def vA : List ℚ := [30,10,28,14,28,12,32,18,45,34,50,38,50,31,54,36,52,36,53]
def vB : List ℚ := [35,15,30,12,23,7,32,24,45,38,50,41,56,32,49,37,57,39,53]
def vertices : World → List ℚ | .a => vA | .b => vB | .c => vB.map (60-·)
def special : World → Nat | .a => 5 | _ => 12
def P (w : World) := path (vertices w) (special w) 4
def Q (w : World) := path (vertices w) (special w) 24

def B (w : World) := mix (1/2) (1/2) (P w) (Q w)

/-- 输出证书的首尾价、段内高低与源窗分别给出；编译时逐行验证三项有效性。 -/
def seg (d : Dir) (f t : Nat) (en ex lo hi : ℚ)
    (h : f ≤ t ∧ (lo ≤ en ∧ en ≤ hi) ∧ (lo ≤ ex ∧ ex ≤ hi)) : Seg ℚ :=
  ⟨d, ⟨lo, hi, h.2.1.1.trans h.2.1.2⟩, ⟨f,t,h.1⟩, en, ex, h.2.1, h.2.2⟩

def aS : List (Seg ℚ) := [
  seg .down 4 16 30 10 10 30 (by decide),
  seg .up 16 52 10 28 10 28 (by decide),
  seg .down 52 64 28 12 12 28 (by decide),
  seg .up 64 144 12 50 12 50 (by decide),
  seg .down 144 180 50 31 31 50 (by decide),
  seg .up 180 216 31 52 31 54 (by decide),
  seg .down 216 228 52 36 36 52 (by decide),
  seg .up 228 240 36 53 36 53 (by decide)]
def aB : List (Seg ℚ) := [
  seg .down 4 16 30 10 10 30 (by decide),
  seg .up 16 52 10 28 10 28 (by decide),
  seg .down 52 72 28 18 12 28 (by decide),
  seg .up 72 96 18 32 18 32 (by decide),
  seg .down 96 108 32 18 18 32 (by decide),
  seg .up 108 144 18 50 18 50 (by decide),
  seg .down 144 180 50 31 31 50 (by decide),
  seg .up 180 216 31 52 31 54 (by decide),
  seg .down 216 228 52 36 36 52 (by decide),
  seg .up 228 240 36 53 36 53 (by decide)]
def bS : List (Seg ℚ) := [
  seg .down 4 16 35 15 15 35 (by decide),
  seg .up 16 28 15 30 15 30 (by decide),
  seg .down 28 64 30 7 7 30 (by decide),
  seg .up 64 124 7 50 7 50 (by decide),
  seg .down 124 136 50 41 41 50 (by decide),
  seg .up 136 148 41 56 41 56 (by decide),
  seg .down 148 204 56 37 32 56 (by decide),
  seg .up 204 240 37 53 37 57 (by decide)]
def bB : List (Seg ℚ) := [
  seg .down 4 16 35 15 15 35 (by decide),
  seg .up 16 28 15 30 15 30 (by decide),
  seg .down 28 64 30 7 7 30 (by decide),
  seg .up 64 124 7 50 7 50 (by decide),
  seg .down 124 136 50 41 41 50 (by decide),
  seg .up 136 192 41 49 32 56 (by decide),
  seg .down 192 204 49 37 37 49 (by decide),
  seg .up 204 240 37 53 37 57 (by decide)]
def cS : List (Seg ℚ) := [
  seg .up 4 16 25 45 25 45 (by decide),
  seg .down 16 28 45 30 30 45 (by decide),
  seg .up 28 64 30 53 30 53 (by decide),
  seg .down 64 124 53 10 10 53 (by decide),
  seg .up 124 136 10 19 10 19 (by decide),
  seg .down 136 148 19 4 4 19 (by decide),
  seg .up 148 204 4 23 4 28 (by decide),
  seg .down 204 240 23 7 3 23 (by decide)]
def cB : List (Seg ℚ) := [
  seg .up 4 16 25 45 25 45 (by decide),
  seg .down 16 28 45 30 30 45 (by decide),
  seg .up 28 64 30 53 30 53 (by decide),
  seg .down 64 124 53 10 10 53 (by decide),
  seg .up 124 136 10 19 10 19 (by decide),
  seg .down 136 192 19 11 4 28 (by decide),
  seg .up 192 204 11 23 11 23 (by decide),
  seg .down 204 240 23 7 3 23 (by decide)]

def expectedStock : World → List (Seg ℚ) | .a => aS | .b => bS | .c => cS
def expectedBasket : World → List (Seg ℚ) | .a => aB | .b => bB | .c => cB

end
public section

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- 同步的 0…241 拍，每列严格正价，具名成分的两条原始报价不同。 -/
theorem sync (w : World) :
    (P w).length = 242 ∧ (Q w).length = 242 ∧ (B w).length = 242 ∧
    (P w).all (0 < ·) = true ∧ (Q w).all (0 < ·) = true ∧ (B w).all (0 < ·) = true ∧
    P w ≠ Q w := by cases w <;> decide +kernel

theorem basketAt (w : World) (t : Fin 242) :
    (B w)[t.val]? = some ((1/2 : ℚ) * (P w)[t.val]'(by rw [(sync w).1]; exact t.isLt) +
      (1/2 : ℚ) * (Q w)[t.val]'(by rw [(sync w).2.1]; exact t.isLt)) := by
  simp [B, mix, (sync w).1, (sync w).2.1, t.isLt]

/-- 两股的完整段表（含来源、入出价、真实值域）逐项相同；板块由自己的原 K 独立解析。 -/
theorem segmentTables (w : World) :
    parse (P w) = expectedStock w ∧ parse (Q w) = expectedStock w ∧
    parse (B w) = expectedBasket w := by cases w <;> decide +kernel

end
end ChanLab.Fin.Xidx
