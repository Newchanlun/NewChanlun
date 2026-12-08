import Fm30DelayStmts

open Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path
open Chan.Proofs.KlineBasics

def bars (q : Nat) : List (Bar (Fin q)) :=
  (List.finRange q).flatMap fun lo => (List.finRange q).filterMap fun hi =>
    if h : lo ≤ hi then some ⟨lo, hi, h⟩ else none

def histories {A : Type} (alphabet : List A) : Nat → List (List A)
  | 0 => [[]]
  | n + 1 =>
    let tails := histories alphabet n
    alphabet.flatMap fun b => tails.map (b :: ·)

def rangeRead {q : Nat} (xs : List (MergedBar (Fin q))) (i : Nat) :
    Option (Fin q × Fin q) :=
  xs[i]?.map fun a => (a.range.lo, a.range.hi)

def spanRead {q : Nat} (xs : List (MergedBar (Fin q))) (i : Nat) :
    Option (Nat × Nat) :=
  xs[i]?.map fun a => (a.source.first, a.source.last)

structure Scan where
  checks : Nat := 0
  ownerDiff : Nat := 0
  rangeDiff : Nat := 0
  rangeRewrite : Nat := 0
  spanDiff : Nat := 0
  spanRewrite : Nat := 0
  countDiff : Nat := 0
  sealedDiff : Nat := 0
  sealedPresent : Nat := 0
  sealedRewrite : Nat := 0
  deriving Repr

def bit (b : Bool) : Nat := if b then 1 else 0

def scan {q : Nat} (d : Dir) (bound : Nat) : IO Unit := do
  let policy : InitIncludePolicy := ⟨d⟩
  let mut s := Array.replicate bound ({} : Scan)
  let mut anchored := (0, 0, 0)
  let mut histCounts := #[]
  for n in List.range (bound + 1) do
    let mut count := 0
    for h in histories (bars q) n do
      count := count + 1
      let out := klineNormalize policy h
      let sealed := out.dropLast
      let pref := (List.range n).toArray.map fun p => klineNormalize policy (h.take (p+1))
      let sealedPref := pref.map List.dropLast
      for i in List.range n do
        let own := fm30DelayOwnerAt policy h i
        let own0 := fm30DelayOwnerAt policy (h.take (i+1)) i
        let r := rangeRead out i
        let t := spanRead out i
        let z := rangeRead sealed i
        for k in List.range (n-i) do
          let some p := pref[i+k]? | throw (IO.userError "原始前缀下标越界")
          let r0 := rangeRead p i
          let t0 := spanRead p i
          let some p0 := sealedPref[i+k]? | throw (IO.userError "封口前缀下标越界")
          let z0 := rangeRead p0 i
          let some prev := s[k]? | throw (IO.userError "延迟计数下标越界")
          s := s.set! k {
            checks := prev.checks + 1
            ownerDiff := prev.ownerDiff + bit (k == 0 && own != own0)
            rangeDiff := prev.rangeDiff + bit (r0 != r)
            rangeRewrite := prev.rangeRewrite + bit (r0.isSome && r.isSome && r0 != r)
            spanDiff := prev.spanDiff + bit (t0 != t)
            spanRewrite := prev.spanRewrite + bit (t0.isSome && t.isSome && t0 != t)
            countDiff := prev.countDiff + bit (p.length != out.length)
            sealedDiff := prev.sealedDiff + bit (z0 != z)
            sealedPresent := prev.sealedPresent + bit (z0.isSome && z.isSome)
            sealedRewrite := prev.sealedRewrite + bit (z0.isSome && z.isSome && z0 != z) }
      for (a, j) in sealed.zipIdx do
        let i := a.source.last
        let expected := some (a.range.lo, a.range.hi)
        let some p0 := sealedPref[i]? | throw (IO.userError "末端前缀下标越界")
        let cut0 := rangeRead p0 j
        let some p1 := sealedPref[i+1]? | throw (IO.userError "后一根前缀下标越界")
        let cut1 := rangeRead p1 j
        anchored := (anchored.1 + 1, anchored.2.1 + bit (cut0 != expected),
          anchored.2.2 + bit (cut1 != expected))
    histCounts := histCounts.push count
  IO.println s!"价格域 {q}，初始方向 {if d == .up then "上" else "下"}，按长度的历史数 {histCounts}"
  for (row, k) in s.toList.zipIdx do
    IO.println s!"延迟 {k}：{repr row}"
  IO.println s!"按已落定项末尾的原始下标计时（项数，零延迟差异，一步延迟差异）：{anchored}"

def sanity : IO Unit := do
  let f : Fin 4 → Fin 4 → Bar (Fin 4) :=
    fun lo hi => if h : lo ≤ hi then ⟨lo, hi, h⟩ else ⟨lo, lo, le_refl lo⟩
  let cases := [
    ("空历史", []), ("单根", [f 1 2]), ("首对包含", [f 0 3, f 1 2]),
    ("连续包含", [f 0 3, f 1 2, f 2 2, f 2 2]),
    ("包含链之后反向", [f 0 0, f 1 3, f 2 2, f 0 0]),
    ("等值多组", [f 1 1, f 1 1, f 3 3, f 3 3])]
  for d in [Dir.up, Dir.down] do
    let p : InitIncludePolicy := ⟨d⟩
    IO.println s!"初始方向：{if d == .up then "上" else "下"}"
    for (name, h) in cases do
      let out := klineNormalize p h
      IO.println s!"{name}，输出（值域，来源跨度）：{(List.range out.length).map (fun i => (rangeRead out i, spanRead out i))}"
      IO.println s!"  原始归属（截短，完整）：{(List.range h.length).map (fun i =>
        (fm30DelayOwnerAt p (h.take (i + 1)) i, fm30DelayOwnerAt p h i))}"

#eval sanity
#eval do
  for q in [0, 1, 2, 3, 4] do
    for d in [Dir.up, Dir.down] do
      scan (q := q) d 6
