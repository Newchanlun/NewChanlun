import TO43.Read
import ChanLab.Proved.Fin.FundPriceExit.Bounds
import Mathlib.Tactic.Linarith
namespace TO43
open Chan.Defs Chan.Defs.Order Chan.Defs.Level Chan.Defs.Signal
open Chan.Exec R2.TopCase
open ChanLab.Fin.FundPriceExit FundFills

theorem event_source (xs : H) (up : Bool) (e : Event)
    (he : (if up then (readRaw xs).buyKey else (readRaw xs).sellKey) = some e) :
    ∃ d z, fromBars xs = some d ∧ d.recent d.origin e.cut = some z ∧
      (if up then isThirdBuy d e.cut else isThirdSell d e.cut) = true ∧
      e.gg = z.zZone.hull.hi ∧ e.key = X46.key z := by
  cases hx : fromBars xs with
  | none => cases up <;> simp [readRaw,hx] at he
  | some d =>
    have gate : side? d up = some e := by cases up <;> simpa [readRaw,hx,summarize] using he
    obtain ⟨z,hz,hg,eq⟩ := source d up e gate
    exact ⟨d,z,rfl,hz,hg,congrArg Event.gg eq,congrArg Event.key eq⟩

structure Frame where
  n : Nat
  bar : Bar Int
  read : Reading

/-- 同一条原 K 按次序推进。行情公布后、下一报价前，本重买/卖各可分得一股。 -/
def Frame.quote (f : Frame) : Quote := ⟨(f.bar.lo : ℚ),1⟩

structure EngineState where
  pen : Engine.State := Engine.init
  cache : Option Cache := none
  n : Nat := 0

def advance (s : EngineState) (b : Bar Int) : EngineState × Frame :=
  let pen := Engine.step s.pen b
  let c := cachedAt pen s.cache
  (⟨pen,some c,s.n+1⟩,⟨s.n+1,b,c.reading⟩)

def history (xs : H) : EngineState :=
  xs.foldl (fun s b => (advance s b).1) {}

theorem history_pen (xs : H) : (history xs).pen = Engine.run xs := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    simp only [history,List.foldl_append,List.foldl_cons,List.foldl_nil] at *
    change Engine.step _ b = _
    rw [ih]
    simp [Machine.run]

theorem advance_source (xs : H) (b : Bar Int) :
    (advance (history xs) b).2.read = readRaw (xs ++ [b]) := by
  change (cachedAt (Engine.step (history xs).pen b) _).reading = _
  rw [history_pen]
  have eq : Engine.run (xs ++ [b]) = Engine.step (Engine.run xs) b := by
    simp [Machine.run]
  rw [←eq]
  exact cached_prefix .. 

def name := "TO43/正股甲/级1"
def capital : ℚ := 60000
structure StructPermit where
  ref : String
  owner : String
  deriving DecidableEq, Repr
def structPermit : StructPermit := ⟨"sim:同级首次正式三卖/v1",name⟩

/-- 已成买单，冻结原枢、旧 GG、首次可知拍。未成的申报不能占仓。 -/
structure Entry where
  sig : Event
  n : Nat
  pos : Position
  deriving Repr

def buy? (f : Frame) : Option Entry := do
  let sig ← f.read.buyKey
  let pos := enter unitVenue name capital 1 f.quote.px f.quote
  guard (pos.purchase.qty = 1)
  return ⟨sig,f.n,pos⟩

structure Sale where
  permission : StructPermit
  sig : Event
  n : Nat
  trade : Match
  deriving Repr

/-- 已实买的同一重，按委托预定的同级正式三卖卖出。没有比较 G 的分支。 -/
def structural? (permit : Option StructPermit) (e : Entry) (f : Frame) : Option Sale := do
  let a ← permit
  guard (a.owner = e.pos.name ∧ e.n < f.n)
  let sig ← f.read.sellKey
  return ⟨a,sig,f.n,sale unitVenue e.pos.purchase.account 0 f.quote⟩

theorem structural_source (permit : Option StructPermit) (e : Entry) (f : Frame) (s : Sale)
    (h : structural? permit e f = some s) :
    permit = some s.permission ∧ s.permission.owner = e.pos.name ∧ e.n < f.n ∧
    f.read.sellKey = some s.sig ∧ s.trade = sale unitVenue e.pos.purchase.account 0 f.quote := by
  cases permit with
  | none => simp [structural?] at h
  | some a =>
    by_cases ok : a.owner = e.pos.name ∧ e.n < f.n
    · cases hx : f.read.sellKey with
      | none => simp [structural?,ok,guard, hx] at h
      | some x =>
        have out : (⟨a,x,f.n,sale unitVenue e.pos.purchase.account 0 f.quote⟩ : Sale) = s := by
          simpa [structural?,ok,guard,hx] using h
        subst s
        exact ⟨rfl,ok.1,ok.2,rfl,rfl⟩
    · simp [structural?,ok,guard] at h

/-- 只把实成额当卖款，未平仓不返回整仓亏损，适用从 fresh 起一买一卖的专账。 -/
def structLoss (e : Entry) (s : Sale) : Option ℚ :=
  if e.pos.purchase.account.shares > 0 ∧ s.trade.account.shares = 0 then
    some (e.pos.purchase.account.bought - (s.trade.account.received-e.pos.purchase.account.received))
  else none

/-- 结构许可和触价许可的关键差异。对任意真实返回的同股单片，
全量已清仓时守界当且仅当该成交价 ≥ 当初冻结的 GG，不取段端点。 -/
theorem single_share_test (e : Entry) (s : Sale) (f : Frame) {permit : Option StructPermit}
    (h : structural? permit e f = some s)
    (hb : e.pos.purchase.account.shares = 1)
    (hc : e.pos.purchase.account.bought = e.pos.purchase.quote.px)
    (hs : s.trade.qty = 1) :
    ∃ loss, structLoss e s = some loss ∧
      (loss > e.pos.purchase.quote.px - (e.sig.gg:ℚ) ↔ f.quote.px < (e.sig.gg:ℚ)) := by
  obtain ⟨_,_,_,_,ht⟩ := structural_source _ _ _ _ h
  have q : (sale unitVenue e.pos.purchase.account 0 f.quote).qty = 1 := ht ▸ hs
  have sh : s.trade.account.shares = 0 := by
    rw [ht]; change e.pos.purchase.account.shares - (sale unitVenue e.pos.purchase.account 0 f.quote).qty = 0
    rw [q,hb]
  have proceeds : s.trade.account.received = e.pos.purchase.account.received + f.quote.px := by
    rw [ht]; change _ + ((sale unitVenue e.pos.purchase.account 0 f.quote).qty:ℚ)*f.quote.px = _
    rw [q]; simp
  refine ⟨e.pos.purchase.quote.px - f.quote.px,?_,?_⟩
  · simp [structLoss,hb,sh,hc,proceeds]
  · constructor <;> intro hi <;> linarith

end TO43
