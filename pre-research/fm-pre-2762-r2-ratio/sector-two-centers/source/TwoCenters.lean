import Chan.Defs.Base.Instance
import ChanLab.Proved.Signal.StructIso.Core
import Mathlib.Data.Rat.Defs

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Base Chan.Defs.Center ChanLab.Signal

namespace SectorTwoCenters
set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- 同一物理时钟。每个输入 tick 是一根闭合点 K。 -/
def clock (t : Fin 242) := t.val
theorem clockStrict : StrictMono clock := fun _ _ h => h
def point (p : ℚ) : Bar ℚ := ⟨p,p,le_rfl⟩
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
def half (p q : ℚ) := (p+q)/2
def B (w : World) := (P w).zipWith half (Q w)
theorem fixedWeights (p q : ℚ) : (0:ℚ)<1/2 ∧ half p q = (1/2)*p+(1/2)*q := by
  constructor
  · decide +kernel
  · simp [half,div_eq_mul_inv,add_mul,mul_comm]

def parse (quotes : List ℚ) := ((segmentBase ⟨.up⟩ oldPenRule 0 .main).build (quotes.map point)).seq.items
def trace (quotes : List ℚ) := segmentTrace .main (parsePens oldPenRule (klineNormalize ⟨.up⟩ (quotes.map point))) 0
def nConfirmed (quotes : List ℚ) := ((trace quotes).takeWhile (fun s => s.endedBy.isSome)).length

def picks (ss : List (Seg ℚ)) (hi : Nat) := greedyCenters .maxExt ss 0 hi
def reading (ss : List (Seg ℚ)) (hi : Nat) : Option RelPos :=
  match picks ss hi with
  | [z,w] => some (relPos z.zZone w.zZone)
  | _ => none
def row (z : Center ℚ) :=
  (z.start,z.stop,z.a.source.first, (z.cover.getLast?).map (fun s => s.source.last),
    z.core.lo,z.core.hi,z.zZone.hull.lo,z.zZone.hull.hi)
def dossier (ss : List (Seg ℚ)) (hi : Nat) := (picks ss hi).map row

/-- 逐根正价，且 zip 没有截短。 -/
theorem sync (w : World) :
    (P w).length=242 ∧ (Q w).length=242 ∧ (B w).length=242 ∧
    (P w).all (fun n => 0<n) = true ∧ (Q w).all (fun n => 0<n) = true ∧
    (B w).all (fun n => 0<n) = true ∧ P w ≠ Q w := by cases w <;> decide +kernel

theorem basketAt (w : World) (t : Fin 242) :
    (B w)[t.val]? = some (half ((P w)[t.val]'(by rw [(sync w).1]; exact t.isLt)) ((Q w)[t.val]'(by rw [(sync w).2.1]; exact t.isLt))) := by
  simp [B, (sync w).1,(sync w).2.1,t.isLt]

/-- 输出证书只给 parse 的期望值，不作解析输入。入口/出口与真实凸包分开。 -/
def seg (d : Dir) (f t : Nat) (en ex lo hi : ℚ) (s : f≤t := by decide)
    (h₁ : lo≤en ∧ en≤hi := by decide) (h₂ : lo≤ex ∧ ex≤hi := by decide) : Seg ℚ :=
  ⟨d,⟨lo,hi,h₁.1.trans h₁.2⟩,⟨f,t,s⟩,en,ex,h₁,h₂⟩
def aS : List (Seg ℚ) := [
  seg .down 4 16 30 10 10 30,
  seg .up 16 52 10 28 10 28,
  seg .down 52 64 28 12 12 28,
  seg .up 64 144 12 50 12 50,
  seg .down 144 180 50 31 31 50,
  seg .up 180 216 31 52 31 54,
  seg .down 216 228 52 36 36 52,
  seg .up 228 240 36 53 36 53]
def aB : List (Seg ℚ) := [
  seg .down 4 16 30 10 10 30,
  seg .up 16 52 10 28 10 28,
  seg .down 52 72 28 18 12 28,
  seg .up 72 96 18 32 18 32,
  seg .down 96 108 32 18 18 32,
  seg .up 108 144 18 50 18 50,
  seg .down 144 180 50 31 31 50,
  seg .up 180 216 31 52 31 54,
  seg .down 216 228 52 36 36 52,
  seg .up 228 240 36 53 36 53]
def bS : List (Seg ℚ) := [
  seg .down 4 16 35 15 15 35,
  seg .up 16 28 15 30 15 30,
  seg .down 28 64 30 7 7 30,
  seg .up 64 124 7 50 7 50,
  seg .down 124 136 50 41 41 50,
  seg .up 136 148 41 56 41 56,
  seg .down 148 204 56 37 32 56,
  seg .up 204 240 37 53 37 57]
def bB : List (Seg ℚ) := [
  seg .down 4 16 35 15 15 35,
  seg .up 16 28 15 30 15 30,
  seg .down 28 64 30 7 7 30,
  seg .up 64 124 7 50 7 50,
  seg .down 124 136 50 41 41 50,
  seg .up 136 192 41 49 32 56,
  seg .down 192 204 49 37 37 49,
  seg .up 204 240 37 53 37 57]
def cS : List (Seg ℚ) := [
  seg .up 4 16 25 45 25 45,
  seg .down 16 28 45 30 30 45,
  seg .up 28 64 30 53 30 53,
  seg .down 64 124 53 10 10 53,
  seg .up 124 136 10 19 10 19,
  seg .down 136 148 19 4 4 19,
  seg .up 148 204 4 23 4 28,
  seg .down 204 240 23 7 3 23]
def cB : List (Seg ℚ) := [
  seg .up 4 16 25 45 25 45,
  seg .down 16 28 45 30 30 45,
  seg .up 28 64 30 53 30 53,
  seg .down 64 124 53 10 10 53,
  seg .up 124 136 10 19 10 19,
  seg .down 136 192 19 11 4 28,
  seg .up 192 204 11 23 11 23,
  seg .down 204 240 23 7 3 23]

def expectedStock : World → List (Seg ℚ) | .a => aS | .b => bS | .c => cS
def expectedBasket : World → List (Seg ℚ) | .a => aB | .b => bB | .c => cB
theorem parseAP : parse (P .a) = expectedStock .a := by decide +kernel

theorem stockP (w : World) : parse (P w) = expectedStock w := by
  cases w
  · exact parseAP
  · decide +kernel
  · decide +kernel
theorem stockQ (w : World) : parse (Q w) = expectedStock w := by cases w <;> decide +kernel
theorem basket (w : World) : parse (B w) = expectedBasket w := by cases w <;> decide +kernel

/-- 任取同一块规，两个成分的完整深度零 StructIso，含全部观察位置与两种选枢口径。 -/
theorem constituentsIso (w : World) (r : BlockRule) : StructIso r (parse (P w)) (parse (Q w)) := by
  rw [stockP,stockQ]
  exact structIso_refl _ _
theorem basketNotIsoA (r : BlockRule) : ¬ StructIso r (parse (B .a)) (parse (P .a)) := by
  intro h
  have e := h.1
  rw [basket,stockP] at e
  exact (by decide +kernel : (expectedBasket .a).length ≠ (expectedStock .a).length) e

def stockBranch : World → RelPos | .a => .separatedUp | .b => .expansionUp | .c => .expansionDown
def basketBranch : World → RelPos | .a => .expansionUp | .b => .separatedUp | .c => .separatedDown

/-- 两行是全部实取账本的逐项投影，包括段窗、原 K 跨度、固定核和只取 Z 段的波动外缘。 -/
abbrev Row := Nat × Nat × Nat × Option Nat × ℚ × ℚ × ℚ × ℚ
def sRows : World → List Row
  | .a => [(0,4,4,some 144,12,28,10,30), (4,8,144,some 240,36,50,31,52)]
  | .b => [(0,4,4,some 124,15,30,7,35), (4,8,124,some 240,41,50,32,56)]
  | .c => [(0,4,4,some 124,30,45,25,53), (4,8,124,some 240,10,19,4,28)]
def bRows : World → List Row
  | .a => [(0,6,4,some 144,12,28,10,32), (6,10,144,some 240,36,50,31,52)]
  | .b => [(0,4,4,some 124,15,30,7,35), (4,8,124,some 240,41,49,37,50)]
  | .c => [(0,4,4,some 124,30,45,25,53), (4,8,124,some 240,11,19,10,23)]

def full (x : List (Seg ℚ)) := reading x x.length
def book (x : List (Seg ℚ)) := dossier x x.length
set_option synthInstance.maxSize 10000 in
theorem allBooks (w : World) :
    book (parse (P w)) = sRows w ∧ book (parse (Q w)) = sRows w ∧ book (parse (B w)) = bRows w := by
  rw [stockP,stockQ,basket]
  cases w <;> decide +kernel
theorem change (w : World) :
    full (parse (P w)) = some (stockBranch w) ∧ full (parse (Q w)) = some (stockBranch w) ∧
    full (parse (B w)) = some (basketBranch w) ∧ stockBranch w ≠ basketBranch w := by
  rw [stockP,stockQ,basket]
  cases w <;> decide +kernel

/-- 最后一段开放。只让含终止依据的连续前缀进入同一 maxExt 选枢器，三例仍各有两枢、分支不变。 -/
def onlyClosed (quotes : List ℚ) := reading (parse quotes) (nConfirmed quotes)
theorem closedCounts (w : World) : nConfirmed (P w)=7 ∧ nConfirmed (Q w)=7 ∧
    nConfirmed (B w)=(match w with | .a => 9 | _ => 7) := by cases w <;> decide +kernel
theorem closedChange (w : World) :
    onlyClosed (P w) = some (stockBranch w) ∧ onlyClosed (Q w) = some (stockBranch w) ∧
    onlyClosed (B w) = some (basketBranch w) := by
  unfold onlyClosed
  obtain ⟨hp,hq,hb⟩ := closedCounts w
  rw [stockP,stockQ,basket,hp,hq,hb]
  cases w <;> decide +kernel

#print axioms basketAt
#print axioms fixedWeights
#print axioms constituentsIso
#print axioms basketNotIsoA
#print axioms allBooks
#print axioms change
#print axioms closedChange

end SectorTwoCenters

