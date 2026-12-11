import X46.Stream
import ChanLab.Proved.Signal.Certifier
namespace TO43
open Chan.Defs Chan.Defs.Order Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal
open Chan.Exec ChanLab.Signal R2.TopCase
abbrev Engine := execMachine (P:=Int) (cfg rC)
abbrev H := X46.H
structure Event where
  cut : Nat
  gg : Int
  zg : Int
  zd : Int
  outer : Int
  level : Nat
  key : X46.Key
  deriving Repr, DecidableEq

def eventAt (z : Center Int) (cut level : Nat) : Event :=
  ⟨cut,z.zZone.hull.hi,z.core.hi,z.core.lo,z.zone.hull.hi,level,X46.key z⟩

def side? (d : Decomposition Int) (up : Bool) : Option Event := do
  let c ← (List.range (d.steps.length+1)).find? (if up then isThirdBuy d else isThirdSell d)
  let z ← d.recent d.origin c
  return eventAt z c d.depth

structure Reading where
  buyKey : Option Event := none
  sellKey : Option Event := none
  listed : List X46.Key := []
  marks : List Nat := []
  deriving Repr, DecidableEq

def summarize (d : Decomposition Int) : Reading :=
  ⟨side? d true,side? d false,d.ledger.centers.map X46.key,d.marks⟩

def cert := certifyStage (P:=Int) .maxExt rC 1 0

def fromBars (xs : H) := execDecomposition? (cfg rC) xs 1 cert

def readRaw (xs : H) : Reading := ((fromBars xs).map summarize).getD {}

/-- 从这同一前缀的原始线段起，按默认九段而不是 X46 示范的 rS 升层。 -/
def readBase (base : AltSeq Int) : Reading :=
  let t := tryTower (cfg rC).rule (cfg rC).dir base (execTower rC (cfg rC).dir base)
  ((t.bind (fun t => Decomposition.ofTowerStage? t 1 cert)).map summarize).getD {}

def readState (s : Engine.State) : Reading :=
  readBase (parseSegments (cfg rC).seg (s.read (cfg rC).pen) (cfg rC).start)

theorem direct_prefix (xs : H) : readState (Engine.run xs) = readRaw xs := by
  unfold readRaw fromBars execDecomposition? execLevelTower? readState readBase
  dsimp only [Machine.eval,execMachine,cfg]
  rfl

theorem source (d : Decomposition Int) (up : Bool) (s : Event) (h : side? d up = some s) :
    ∃ z : Center Int, d.recent d.origin s.cut = some z ∧
      (if up then isThirdBuy d s.cut else isThirdSell d s.cut) = true ∧ s = eventAt z s.cut d.depth := by
  unfold side? at h
  cases hc : (List.range (d.steps.length+1)).find? (if up then isThirdBuy d else isThirdSell d) with
  | none => simp [hc] at h
  | some c =>
    cases hz : d.recent d.origin c with
    | none => simp [hc,hz] at h
    | some z =>
      have eq : eventAt z c d.depth = s := by simpa [hc,hz] using h
      subst s
      refine ⟨z,hz,?_,rfl⟩
      have yes := List.find?_some hc
      cases up <;> exact yes

/-- 只缓存真正相等的完整底段（包括方向、价域、端点、源范围）；从不以同价或同段数代替。 -/
structure Cache where
  base : AltSeq Int
  reading : Reading
  good : reading = readBase base

private theorem seqEq {a b : AltSeq Int} (h : a.items = b.items) : a = b := by
  cases a; cases b; congr

def update (b : AltSeq Int) (cache : Option Cache) : Cache :=
  match cache with
  | none => ⟨b,readBase b,rfl⟩
  | some c =>
    if eq : b.items = c.base.items then
      ⟨b,c.reading,by rw [seqEq eq,c.good]⟩
    else ⟨b,readBase b,rfl⟩

def cachedAt (s : Engine.State) (old : Option Cache) :=
  update (parseSegments (cfg rC).seg (s.read (cfg rC).pen) (cfg rC).start) old

theorem update_ok (b : AltSeq Int) (cache : Option Cache) :
    (update b cache).reading = readBase b := by
  cases cache with
  | none => rfl
  | some c =>
    by_cases h : b.items = c.base.items
    · simpa only [update,dite_eq_left h] using c.good.trans (congrArg readBase (seqEq h).symm)
    · simp [update,h]

theorem cached_prefix (xs : H) (cache : Option Cache) :
    (cachedAt (Engine.run xs) cache).reading = readRaw xs :=
  (update_ok _ cache).trans (direct_prefix xs)

def knots : List Int :=
  [20,10,16,8,15,9,14,3,8,2,7,1,19,15,24,20,29,21,
   33,28,31,26,30,25,28,23,27,10,15,8,13,5,9,3,7,2,6,1]
def raw := make (word knots [0,7,2]) [0,6,3,7,5,9,7]
def pt (n : Int) : Bar Int := ⟨n,n,le_rfl⟩
/-- 行情发生器：每当相邻原报价向下严格跨过指定格点，插入格点的可交易公开报价。
不调用交易策略；整条行情从头按这些原 K 重新分型、成笔、成段、建塔。 -/
def bridge (mark : Int) : H → H
  | [] => []
  | [a] => [a]
  | a :: b :: xs =>
    a :: ((if b.lo < mark ∧ mark < a.lo then [pt mark] else []) ++ bridge mark (b::xs))
def tape := bridge 19000 raw
end TO43
