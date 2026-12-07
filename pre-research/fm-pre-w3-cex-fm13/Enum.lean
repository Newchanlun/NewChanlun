import Chan.Defs.Path.History

open Chan.Defs.Path
namespace FM13
abbrev V := Fin 3
abbrev H := History Unit
abbrev T := List V
def vs : List V := [0,1,2]
def words (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => xs.flatMap fun x => (words xs n).map (x :: ·)
def upto (xs : List α) (n : Nat) := (List.range (n+1)).flatMap (words xs)
def hs : List H := upto [()] 3
def samples : List (List H) := upto hs 3
def tabs := words vs 4
def laws := words [false,true] 4
def st (n : Nat) := if n = 0 then 0 else 1 + (n-1)%3
def obs (t : T) (h : H) := t.getD (st h.length) 0
def legal (l : List Bool) (h : H) := l.getD (st h.length) false
def conf (t : T) (h : H) := hs.all fun u => obs t (h++u) == obs t h
def img (t : T) (l : List Bool) (h : H) := vs.filter fun b => hs.any fun u => legal l (h++u) && obs t (h++u) == b
abbrev C := Nat × Nat × Nat
def chk (pre res : Bool) : C := (1, if pre then 1 else 0, if pre && !res then 1 else 0)
def sc (xs : List α) (f : α → C) : C :=
  xs.foldl (fun (acc : C) x => let (n,p,b) := f x; (acc.1+n, acc.2.1+p, acc.2.2+b)) (0,0,0)
def t1 := sc tabs fun t => sc hs fun h => sc hs fun u => chk (conf t h) (conf t (h++u))
def t2 := sc tabs fun t => sc hs fun h => sc (upto [()] 6) fun v =>
  chk (conf t h && decide (IsPrefix h v)) (conf t v && obs t v == obs t h)
def t3 := sc tabs fun t => sc hs fun h =>
  chk true (conf t h == (upto [()] 6).all (fun v => !decide (IsPrefix h v) || obs t v == obs t h))
def t4 := sc tabs fun t => sc hs fun h => sc samples fun s =>
  chk (conf t h) (decide (ConfirmedOn s (obs t) h))
def t5 := sc tabs fun t => sc hs fun h =>
  chk true (conf t h == samples.all (fun s => decide (ConfirmedOn s (obs t) h)))
def contexts (q : T → List Bool → H → List V → C) : C := sc tabs fun t =>
  sc laws fun l => sc hs fun h => sc (img t l h).permutations (q t l h)
def t6 := contexts fun t l h vals => sc hs fun u =>
  chk (legal l (h++u)) (vals.contains (obs t (h++u)))
def t7 := contexts fun t l h vals => sc vs fun b => chk (vals.contains b)
    (hs.any fun u => legal l (h++u) && obs t (h++u) == b)
def t8 := sc vs.sublists fun sub => sc sub.permutations fun left => sc sub.permutations fun right =>
  chk true (decide (left.Perm right))
def t9 := sc tabs fun t => sc hs fun h => sc (img t [true,true,true,true] h).permutations fun vals =>
  chk true (conf t h == (vals == [obs t h]))
def t10 := contexts fun t l h vals => sc samples fun s =>
  chk true ((sampleCandidatesOn (legal l) (obs t) h s).all vals.contains)
def t11 := sc tabs fun t => sc laws fun l => sc hs fun h => sc samples fun s =>
  chk true (decide (sampleCandidatesOn (legal l) (obs t) h s).Nodup)

abbrev PH := History V
def phs : List PH := upto vs 3
def keys : List {ks : List V // ks.Nodup} := phs.filterMap fun ks =>
  if h : ks.Nodup then some ⟨ks,h⟩ else none
def levels : List (V → Nat) := [fun k => k.val, fun k => 2-k.val, fun _ => 1]
def readers : List (PH → V → Option V) := [
  fun _ k => some k,
  fun h k => if h.contains k then some k else none,
  fun h k => if h.getLast? == some k then none else some (h.headD k),
  fun h k => some (k + h.getLastD 0)]
abbrev R := PH → V → Option V
def rev (id : Nat) := sc phs fun h => sc (if id == 15 then [[]] else phs) fun u =>
  sc keys fun ks => sc levels fun lv => sc readers fun r =>
    let m := RevisionCount.measure h u ks.val ks.property lv r
    let fixedOld := ks.val.all fun k => !(r h k).isSome || r (h++u) k == r h k
    let changed := fun k => (r h k).isSome && r h k != r (h++u) k
    match id with
    | 12 => chk true ((m.rewritten == 0) == fixedOld)
    | 13 => chk true ((m.deepest == none) == (m.rewritten == 0))
    | 14 => chk (ks.val.all fun k => phs.all fun v => r (h++v) k == r h k)
          (decide (m = ⟨0,none⟩))
    | 15 => chk true (decide (m = ⟨0,none⟩))
    | 16 => chk true (decide (m.rewritten ≤ ks.val.length))
    | _ => sc (List.range 4) fun d => chk (m.deepest == some d)
          ((ks.val.any fun k => lv k == d && changed k) &&
           ks.val.all fun k => !changed k || decide (lv k ≤ d))

def t18 := sc (List.range 4) fun n => chk true (hs.any fun h => keys.any fun ks =>
  (RevisionCount.measure h [()] (ks.val.map Fin.val)
    (ks.property.map (f := Fin.val) (fun _ _ e => Fin.ext e)) (fun k => k)
    (fun x k => if k < x.length then some x.length else none)).rewritten == n)

def g (t : T) (h : H) (i : Nat) := if i%2 == 0 then obs t h else obs t (h.take i)
def long := upto [()] 10
def ns := List.range 4
def dc (t : T) (k : Nat) := long.all fun h => ns.all fun i =>
  !(decide (i+k < h.length)) || g t (h.take (i+k+1)) i == g t h i
def t19 := sc tabs fun t => sc ns fun k => chk (dc t k) (dc t (k+1))
def t20 := sc tabs fun t => sc ns fun k => sc ns fun k' => chk (dc t k && decide (k ≤ k')) (dc t k')
def t21 := sc tabs fun t => sc ns fun k => chk true (dc t k == long.all (fun h => ns.all fun i =>
  !(decide (i+k < h.length)) || hs.all fun u => g t (h++u) i == g t h i))
def t22 := sc tabs fun t => sc ns fun k => sc samples fun s =>
  chk (dc t k) (decide (DelayedCausalOn s (g t) k))
def t23 := sc ns fun k => chk true (long.any fun h => ns.any fun i =>
  decide (i+k < h.length) && (h.take (i+k+1)).length != h.length)

abbrev S := Nat → V
def streams : List S := (words vs 3).map fun l i => l.getD (i%3) 0
def obsP (t : T) (h : PH) := t.getD (st h.length) 0 + h.headD 0
def pref (s : S) (n : Nat) : PH := List.ofFn (fun i : Fin n => s i.val)
def lim (t : T) (s : S) (v : V) := ns.any fun n => (List.range 7).all fun m =>
  decide (m < n) || obsP t (pref s m) == v
def t24 := sc tabs fun t => sc streams fun s => sc vs fun v => sc vs fun w =>
  chk (lim t s v && lim t s w) (v == w)
def t25 := sc tabs fun t => sc streams fun s => sc ns fun n =>
  let h := pref s n
  chk (phs.all fun u => obsP t (h++u) == obsP t h) (lim t s (obsP t h))
def t26 := sc tabs fun t => sc streams fun s => sc vs fun v => chk true (lim t s v ==
  ns.any (fun n => obsP t (pref s n) == v && (List.range 8).all fun m =>
    decide (StableBetween (obsP t) s n m)))
def t27 := sc tabs fun t => sc streams fun s => sc vs fun v =>
  let cycle := ([1,2,3].map fun n => obsP t (pref s n)).dedup
  sc cycle.permutations fun vals => chk true (lim t s v == (vals == [v]))
end FM13
open FM13
def suite (n : Nat) : C := match n with
    | 1 => t1
    | 2 => t2
    | 3 => t3
    | 4 => t4
    | 5 => t5
    | 6 => t6
    | 7 => t7
    | 8 => t8
    | 9 => t9
    | 10 => t10
    | 11 => t11
    | 12 => rev 12
    | 13 => rev 13
    | 14 => rev 14
    | 15 => rev 15
    | 16 => rev 16
    | 17 => rev 17
    | 18 => t18
    | 19 => t19
    | 20 => t20
    | 21 => t21
    | 22 => t22
    | 23 => t23
    | 24 => t24
    | 25 => t25
    | 26 => t26
    | 27 => t27
    | _ => (0,0,1)
def main (args : List String) : IO Unit := do
  let ids := if args.isEmpty then (List.range 27).map (· + 1) else args.map String.toNat!
  for n in ids do
    let (a,p,b) := suite n
    IO.println s!"{n} {a} {p} {b}"
    (← IO.getStdout).flush
