import Defs30

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path Chan.Proofs.KlineBasics
namespace FM30
variable {P Q : Type} [LinearOrder P] [LinearOrder Q]

def bars (prices : List P) : List (Bar P) := do
  let lo ← prices
  let hi ← prices
  if h : lo ≤ hi then pure ⟨lo,hi,h⟩ else []

def dirs : List Dir := [.up,.down]
def policies : List InitIncludePolicy := dirs.map (⟨·⟩)
def words {α : Type} (letters : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => (words letters n).flatMap (fun xs => letters.map (· :: xs))

def spans : List Span := [⟨0,0,by decide⟩,⟨0,1,by decide⟩,⟨1,1,by decide⟩]
def fieldPool (bs : List (Bar P)) : List (MergedBar P) := do
  let b ← bs
  let s ← spans
  let l ← [0,1]
  let h ← [0,1]
  pure ⟨b,s,l,h⟩

def embA (k : Nat) : OrderEmb (Fin k) (Fin (2*k+1)) :=
  ⟨fun i => ⟨i.val,by omega⟩, by intros; rfl⟩
def embB (k : Nat) : OrderEmb (Fin k) (Fin (2*k+1)) :=
  ⟨fun i => ⟨2*i.val+1,by omega⟩, by intro i j; change 2*i.val+1 ≤ 2*j.val+1 ↔ i.val ≤ j.val; omega⟩
def revEmb (f : OrderEmb P Q) : OrderEmb (OrderDual P) (OrderDual Q) :=
  ⟨fun i => OrderDual.toDual (f.apply (OrderDual.ofDual i)),fun i j => f.le_iff _ _⟩

structure Count where
  total : Nat := 0
  live : Nat := 0
  deriving Inhabited

def record (r : IO.Ref Count) (n h : Nat) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"反例：本组此前读数 {(← r.get).total}")
  r.modify fun z => ⟨z.total+n,z.live+h⟩
def one (r : IO.Ref Count) (ok : Bool) := record r 1 1 ok

def strictly (a b : Bar P) := a.strictUp b ∨ a.strictDown b
instance (a b : Bar P) : Decidable (strictly a b) := inferInstanceAs (Decidable (_ ∨ _))
def gate (r : IO.Ref Count) (h ok : Bool) := record r 1 h.toNat (!h || ok)

def rawTest (id : Nat) (bs : List (Bar P)) (fs : List (OrderEmb P Q))
    (r : IO.Ref Count) : IO Unit := do
  let pool := fieldPool bs
  for n in [:6] do
    for xs in words bs n do
      for p in policies do
        let z := klineNormalize p xs
        match id with
        | 1 => one r (decide (IsInclusionFree z))
        | 2 => one r (decide (z.IsChain (fun a b => strictly a.range b.range)))
        | 5 => gate r (decide (xs.IsChain (fun a b => ¬ hasInclusion a b)))
                 (z == xs.zipIdx.map (fun t => MergedBar.singleton t.1 t.2))
        | 6 => for q in policies do
                 one r ((klineNormalize q (z.map (·.range))).map (·.range) == z.map (·.range))
        | 7 => one r ((z.length == n) == decide (xs.IsChain (fun a b => ¬ hasInclusion a b)))
        | 8 => one r (z.isEmpty == xs.isEmpty)
        | 9 => one r (decide (z.length ≤ n))
        | 10 => one r ((z.map MergedBar.rawCount).sum == n)
        | 11 => one r (decide (z.IsChain (fun a b => a.source.last + 1 = b.source.first)))
        | 12 | 13 =>
          let t := if id == 12 then z.head? else z.getLast?
          -- 逐个比较乱填候选；另纳入真实字段超出小元数据域的唯一可满足参数。
          let cand := pool ++ t.toList.filter (fun a => !(pool.contains a))
          let live := cand.filter (fun a => t == some a)
          record r cand.length live.length (live.all (fun a =>
            if id == 12 then a.source.first == 0 else a.source.last+1 == n))
        | 14 => one r (z.all fun a => decide (a.source.first ≤ a.lowAt ∧ a.lowAt ≤ a.source.last)
                  && (xs[a.lowAt]?).any (·.lo == a.range.lo))
        | 15 => one r (z.all fun a => decide (a.source.first ≤ a.highAt ∧ a.highAt ≤ a.source.last)
                  && (xs[a.highAt]?).any (·.hi == a.range.hi))
        | 16 => one r (z.all fun a =>
                  let indices := List.range xs.length
                  indices.any (fun i => decide (a.source.first ≤ i ∧ i ≤ a.source.last)
                    && (xs[i]?).any (fun b => decide (b.lo ≤ a.range.lo))) &&
                  indices.any (fun i => decide (a.source.first ≤ i ∧ i ≤ a.source.last)
                    && (xs[i]?).any (fun b => decide (a.range.hi ≤ b.hi))))
        | 18 | 19 =>
          let t := z.getLast?
          let cand := pool ++ t.toList.filter (fun a => !(pool.contains a))
          let live := cand.filter (fun a => t == some a)
          for b in bs do
            let matched := live.filter (fun a => decide (hasInclusion a.range b) == (id == 18))
            record r cand.length matched.length (matched.all fun a =>
              let next := MergedBar.singleton b n
              let actual := klineNormalize p (xs ++ [b])
              if id == 18 then actual == z.dropLast ++ [mergePair (lastDir p z) a next]
              else actual == z ++ [next])
        | 20 | 21 | 22 =>
          for split in [:n+1] do
            let pre := xs.take split
            let old := klineNormalize p pre
            if id == 20 then one r (old.dropLast.isPrefixOf z)
            else if id == 21 then one r (decide (old.length ≤ z.length))
            else
              let t := old.getLast?
              -- ha 完全确定 a；池内每个不等值都是前件为假。
              let extra := t.any (fun a => !(pool.contains a))
              let good := t.all (fun a => (z[old.length-1]?).any (fun b =>
                b.source.first == a.source.first && decide (a.source.last ≤ b.source.last)))
              record r (pool.length+extra.toNat) t.isSome.toNat good
        | 23 =>
          -- xs 是 rest，首两根单独枚举。
          for a in bs do
            for b in bs do
              let inc := decide (hasInclusion a b)
              if inc then record r policies.length 0 true
              else
                let ys := a :: b :: xs
                let ans := klineNormalize p ys
                for q in policies do one r (ans == klineNormalize q ys)
        | 26 => for f in fs do
                  one r (klineNormalize p (xs.map (mapBarEmb f)) == z.map (mapMergedBar f))
        | 28 =>
          for q in policies do
            one r (klineNormalize q (z.map (·.range)) ==
                z.zipIdx.map (fun t => MergedBar.singleton t.1.range t.2))
        | _ => throw (IO.userError "未知原始列检查")

def direct (id : Nat) (bs : List (Bar P)) (fs : List (OrderEmb P Q)) (r : IO.Ref Count) : IO Unit := do
  let pool := fieldPool bs
  match id with
  | 3 => for a in bs do
           for b in bs do one r (decide ((¬ hasInclusion a b) ↔ strictly a b))
  | 4 | 17 => for p in policies do
                for b in bs do
                  let xs := if id == 4 then [b] else [] ++ [b]
                  one r (klineNormalize p xs == [MergedBar.singleton b 0])
  | 24 => for f in fs do
            for a in bs do
              for b in bs do one r (decide (hasInclusion (mapBarEmb f a) (mapBarEmb f b) ↔ hasInclusion a b))
  | 25 => for f in fs do
            for d in dirs do
              for a in pool do
                for b in pool do one r (mergePair d (mapMergedBar f a) (mapMergedBar f b) ==
                                           mapMergedBar f (mergePair d a b))
  | 27 =>
    for f in fs do
      for n in [:3] do
        for xs in words pool n do
          one r (decide (IsInclusionFree (xs.map (mapMergedBar f)) ↔ IsInclusionFree xs))
      -- 对 3 至 5 项以「表头、原列链是否成立、像列链是否成立」合并相同的后缀状态。
      -- 每个状态有四格计数，前置一个任意字段项后，两侧各新增一条相邻边。
      let mut states := pool.map fun a => (a, [0,0,0,1])
      for n in [2:6] do
        let mut nw := []
        for a in pool do
          let mut cnt := #[0,0,0,0]
          for (b,weights) in states do
            let l := decide (IsInclusionFree [a,b])
            let v := decide (IsInclusionFree ([a,b].map (mapMergedBar f)))
            for (w,j) in weights.zipIdx do
              let k := (l && (j / 2 == 1)).toNat * 2 + (v && (j % 2 == 1)).toNat
              cnt := cnt.modify k (·+w)
          if n ≥ 3 then record r cnt.toList.sum cnt.toList.sum (cnt[1]! + cnt[2]! == 0)
          nw := (a,cnt.toList) :: nw
        states := nw
  | _ => throw (IO.userError "未知直接检查")

def runId (id : Nat) (prices : List P) (fs : List (OrderEmb P Q)) : IO Unit := do
  let r ← IO.mkRef ({} : Count)
  let bs := bars prices
  if [3,4,17,24,25,27].contains id then direct id bs fs r else rawTest id bs fs r
  let z ← r.get
  IO.println s!"{id} {prices.length} {z.total} {z.live}"

def run (id : Nat) : IO Unit := do
  runId id (List.finRange 4) [embA 4,embB 4]
  runId id ((List.finRange 3).map OrderDual.toDual) [revEmb (embA 3),revEmb (embB 3)]
end FM30
