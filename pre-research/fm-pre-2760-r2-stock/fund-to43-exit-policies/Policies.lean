import TO43.Quantifier
import SecondPointCandidatesDefs
namespace Policies
open TO43 R2.TopCase Chan.Exec Chan.Defs Chan.Defs.Order Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal ChanLab.Signal
open ChanLab.Fin.FundPriceExit

structure Bits where
  available : Bool := false
  first : Option Nat := none
  second : Option Nat := none
  third : Option Nat := none
  c5pos : Option Nat := none
  c5upper : Option Nat := none
  max1 : Option Nat := none
  max2 : Option Nat := none
  upFinished : Bool := false
  oldListed : Bool := false
  oldBuy : Bool := false
  next : Option (Nat × Nat) := none
  deriving Repr, DecidableEq

def shifted (d : Decomposition Int) (o : Nat) := ChanLab.Signal.withOrigin? d o
def anyForce : StrengthJudge Int := fun _ _ _ _ => true

def test1 (d : Decomposition Int) (j : StrengthJudge Int) (c : Nat) :=
  (shifted d c).any (fun v => isFirstSell v j c)
def test2 (d : Decomposition Int) (j : StrengthJudge Int) (c : Nat) :=
  (shifted d (c-2)).any (fun v => isSecondSell v j c)
/-- #2597 C5a专项，固定在买入时的切点观察；锚点的原始右端须晚于买入。
lower 只收“不创新高”分支，upper 将盘背门放到全真，只用于排除。 -/
def c5 (e : Entry) (d : Decomposition Int) (upper : Bool) (c : Nat) : Bool :=
  (shifted d e.sig.cut).any fun v =>
    (d.steps[c-3]?).any (fun s => e.n ≤ s.source.last) &&
      Chan.Proofs.SecondPointCandidatesDefs.secondPointCore
        Chan.Proofs.SecondPointCandidatesDefs.cfgC5a v ampStrengthInt (fun _ _ _ _ => upper) none .down c

def read (e : Entry) (d : Decomposition Int) : Bits :=
  let cs := List.range (d.steps.length+1)
  let old := d.ledger.centers.find? (fun z => X46.key z == e.sig.key)
  let newZ := d.ledger.centers.find? (fun z => e.sig.key.b ≤ z.start)
  let anchor := d.recent d.origin e.sig.cut
  ⟨true,cs.find? (test1 d ampStrengthInt),cs.find? (test2 d ampStrengthInt),
    cs.find? (isThirdSell d),cs.find? (c5 e d false),cs.find? (c5 e d true),cs.find? (test1 d anyForce),cs.find? (test2 d anyForce),
    d.ledger.completed.any (fun b => decide (classifyTrend b = some .uptrend)),
    old.isSome, isThirdBuy d e.sig.cut && anchor.any (fun z => X46.key z == e.sig.key),
    if old.isSome then newZ.map (fun z => (z.start,z.stop)) else none⟩

def byBase (e : Entry) (b : AltSeq Int) : Bits :=
  let t := tryTower (cfg rC).rule (cfg rC).dir b (execTower rC (cfg rC).dir b)
  ((t.bind (fun t => Decomposition.ofTowerStage? t 1 TO43.cert)).map (read e)).getD {}
def baseOf (s : Engine.State) := parseSegments (cfg rC).seg (s.read (cfg rC).pen) (cfg rC).start
theorem from_prefix (e : Entry) (xs : H) : byBase e (baseOf (Engine.run xs)) =
    ((fromBars xs).map (read e)).getD {} := by
  unfold byBase baseOf fromBars execDecomposition? execLevelTower?
  dsimp only [Machine.eval,execMachine,cfg]
  rfl

structure C (e : Entry) where
  base : AltSeq Int
  bits : Bits
  correct : bits = byBase e base
def refresh (e : Entry) (b : AltSeq Int) (memo : Option (C e)) : C e :=
  match memo with
  | some last =>
    if h : b.items = last.base.items then
      have eq : b = last.base := by cases b; cases last; congr
      ⟨b,last.bits,by rw [eq,last.correct]⟩
    else ⟨b,byBase e b,rfl⟩
  | none => ⟨b,byBase e b,rfl⟩

structure Row where
  n : Nat
  bar : Bar Int
  bits : Bits

/-- 分段只分配计算：原机由市场自始预热，分段点不是新的观察起点。 -/
def chunk (xs : H) (e : Entry) (start len : Nat) : Array Row := Id.run do
  let mut s := Engine.run (xs.take start)
  let mut memo : Option (C e) := none
  let mut rows := #[]
  for (b,i) in ((xs.drop start).take len).zipIdx do
    s := Engine.step s b
    let c := refresh e (baseOf s) memo
    memo := some c
    rows := rows.push ⟨start+i+1,b,c.bits⟩
  return rows

def entryAt (xs : H) (n : Nat) : Option Entry := do
  guard (0 < n)
  let b ← xs[n-1]?
  buy? ⟨n,b,readRaw (xs.take n)⟩

inductive Rule | allPoints | formed | third | either | withC5 deriving Repr, DecidableEq
def allows (s : Rule) (bits : Bits) :=
  let allP := bits.first.isSome || bits.second.isSome || bits.third.isSome
  match s with
  | .allPoints => allP | .formed => bits.next.isSome | .third => bits.third.isSome
  | .either => allP || bits.next.isSome
  | .withC5 => allP || bits.c5pos.isSome

structure Permit where
  owner : String
  rule : Rule
  deriving Repr
def order (e : Entry) (a : Option Permit) (f : Row) : Option Match := do
  let permit ← a
  guard (permit.owner = e.pos.name ∧ e.n < f.n ∧ allows permit.rule f.bits)
  return sale unitVenue e.pos.purchase.account 0 ⟨(f.bar.lo:ℚ),1⟩

def earliest (e : Entry) (a : Permit) (rs : Array Row) : Option (Row × Match) := do
  let f ← rs.find? (fun f => allows a.rule f.bits)
  let m ← order e (some a) f
  return (f,m)

end Policies
