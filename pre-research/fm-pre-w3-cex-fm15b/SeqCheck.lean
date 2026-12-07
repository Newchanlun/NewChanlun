import AuditBase
open Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Proofs.SymmetryBasics FM
namespace FM

def seqCheck {k : Nat} (ss : List (AltSeq (Fin k))) : Counts := Id.run do
  let mut t := init
  for s in ss do
    let xs := s.items
    -- 检查相同 items 的重新封装、双重对偶像，另用空表检验 h 对不同表的筛选。
    for b in [AltSeq.mk xs (by exact s.alternating), AltSeq.mapEmb embUndual (dualAltSeq (dualAltSeq s)), ⟨[],by simp⟩] do
      t := put t 17 (if xs = b.items then some (decide (s = b)) else none)
    t := put t 18 (decide ((dualAltSeq s).items.length = xs.length))
    t := put t 20 (decide (AltSeq.mapEmb embUndual (dualAltSeq (dualAltSeq s)) = s))
    for i in [:6] do
      t := put t 22 (do let a ← xs[i]?; let b ← xs[i+1]?; return decide (b.dir = a.dir.flip))
      for j in [:6] do
        t := put t 23 (do let a ← xs[i]?; let b ← xs[j]?; return decide ((a.dir = b.dir) ↔ (i%2 = j%2)))
    if joined xs then
      for i in [:6] do
        let a := xs[i]?
        let b := xs[i+1]?
        let c := xs[i+2]?
        t := put t 32 (do let x ← a; let y ← b; return decide (overlaps x.range y.range))
        match a,b,c with
        | some x,some y,some z =>
          let l := max (max x.range.lo y.range.lo) z.range.lo
          let h := min (min x.range.hi y.range.hi) z.range.hi
          let v := decide (overlapsList x.range [y.range,z.range])
          t := put t 33 (decide (l = max x.range.lo z.range.lo ∧ h = min x.range.hi z.range.hi))
          t := put t 34 (decide (overlapsList x.range [y.range,z.range] ↔ overlaps x.range z.range))
          t := put t 35 (if x.dir = .up then some (v == decide (x.range.lo ≤ z.range.hi)) else none)
          t := put t 36 (if x.dir = .down then some (v == decide (z.range.lo ≤ x.range.hi)) else none)
          t := put t (if v then (if l=h then 41 else 42) else 43) true
        | _,_,_ =>
          for id in [33,34,35,36] do t := put t id none
  return t

def mapSeq {k l : Nat} (ss : List (AltSeq (Fin k))) (fs : List (OrderEmb (Fin k) (Fin l))) : Counts := Id.run do
  let mut t := init
  for s in ss do
    for f in fs do
      let y := AltSeq.mapEmb f s
      t := put t 19 (decide (y.items.length = s.items.length))
      t := put t 21 (decide (dualAltSeq y = AltSeq.mapEmb (embDual f) (dualAltSeq s)))
  return t

def allWords {α : Type} (abc : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 =>
    let prev := allWords abc n
    abc.flatMap fun a => prev.map (a :: ·)

def changeSpans {k : Nat} (n : Nat) (alphabet : List (Seg (Fin k))) : Counts := Id.run do
  let mut t := init
  let sps := allWords spans n
  for xs in allWords alphabet n do
    let h1 := decide (xs.IsChain (fun a b => a.dir ≠ b.dir))
    let h2 := joined xs
    if h1 || h2 then
      for rs in sps do
        -- 给每个位置自由赋值，包含且可能严格多于一个函数在该表上的所有取值。
        let ys := List.zipWith withSource xs rs
        if h1 then t := put t 28 (decide (ys.IsChain (fun a b => a.dir ≠ b.dir)))
        if h2 then t := put t 29 (joined ys)
  return t
end FM

