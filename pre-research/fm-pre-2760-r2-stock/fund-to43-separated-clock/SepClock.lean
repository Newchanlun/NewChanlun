import BranchProof
import Chan.Proofs.CenterBasics
import Chan.Proofs.OrderIntervals
namespace SepClock
open TO43 Policies Chan.Defs Chan.Defs.Order Chan.Defs.Center Chan.Defs.Signal ChanLab.Fin.FundPriceExit FundFills

/-- 价格与区间在此一次给定，不读任何许可或权益；30 拍从 26470 分步报到 19000。 -/
def shelf : H := (List.range 30).map fun (j : Nat) =>
  let n : Int := (j: Int)+1
  ⟨26470-249*n,26470,by have hj : (0:Int) ≤ (j:Int) := Int.natCast_nonneg j; dsimp [n]; omega⟩
def stem := tape.take 1951 ++ shelf
def lowerBar : Bar Int := ⟨18751,19000,by decide⟩
def upperBar := pt 19249
def market (b : Bar Int) : H := stem ++ [b]
theorem shared (b : Bar Int) (n : Nat) (h : n ≤ stem.length) :
    (market b).take n = stem.take n := List.take_append_of_le_length h

def qualifies (o z : Center Int) : Bool :=
  decide (o.stop ≤ z.start ∧ relPos o.zZone z.zZone = .separatedUp)

/-- 按在册顺序筛全部原枢之后的窗口；不能只要求首个无条件新枢符合。 -/
def pair? (e : Entry) (d : Decomposition Int) : Option (Center Int × Center Int) := do
  let o ← d.ledger.centers.find? (fun z => X46.key z == e.sig.key)
  guard (o.zZone.hull.hi = e.sig.gg)
  let z ← d.ledger.centers.find? (qualifies o)
  return (o,z)

theorem pair_source {e : Entry} {d : Decomposition Int} {o z : Center Int}
    (yes : pair? e d = some (o,z)) :
    o ∈ d.ledger.centers ∧ X46.key o = e.sig.key ∧ o.zZone.hull.hi = e.sig.gg ∧
    z ∈ d.ledger.centers ∧ o.stop ≤ z.start ∧ relPos o.zZone z.zZone = .separatedUp ∧
    Center.window? d.steps z.start z.stop = some z := by
  unfold pair? at yes
  cases ho : d.ledger.centers.find? (fun w => X46.key w == e.sig.key) with
  | none => simp [ho] at yes
  | some u =>
    by_cases hg : u.zZone.hull.hi = e.sig.gg
    · cases hz : d.ledger.centers.find? (qualifies u) with
      | none => simp [ho,hg,hz] at yes
      | some v =>
        have he : u = o ∧ v = z := by simpa [ho,hg,hz] using yes
        obtain ⟨rfl,rfl⟩ := he
        have hv := List.mem_of_find?_eq_some hz
        have hb : qualifies u v = true := List.find?_some hz
        have both : u.stop ≤ v.start ∧ relPos u.zZone v.zZone = .separatedUp := of_decide_eq_true hb
        have hop := List.find?_some ho
        exact ⟨List.mem_of_find?_eq_some ho,beq_iff_eq.mp hop,hg,
          hv,both.1,both.2,Chan.Exec.ledgerWindow d v hv⟩
    · simp [ho,hg] at yes

/-- 欲把 R3 传给一个当拍报价，需要把报价确实接到一个属于该枢的 Z 段上。
这是有原段归属时的保证，不假定该拍价已经高过旧 GG。 -/
theorem covered_quote {o z : Center Int} {s : Chan.Defs.Alt.Seg Int} {p : Int}
    (sep : relPos o.zZone z.zZone = .separatedUp) (member : s ∈ z.zSegs)
    (contained : s.range.lo ≤ p) : o.zZone.hull.hi < p :=
  lt_of_lt_of_le ((Chan.Proofs.OrderIntervals.relPos_separatedUp_iff _ _).mp sep)
    (le_trans (Chan.Proofs.CenterBasics.zZone_hull_contains_zSegs z s member).1 contained)

/-- 许可来自同一前缀的完整原账；时标和可成交报价也取自这个前缀。
额外几何筛选只是本研究的观测条件，仍交给已审 .formed 具名订单。 -/
def release (e : Entry) (a : Option Policies.Permit) (h : H) : Option NewExit.Released := do
  let a ← a
  guard (a.rule = .formed)
  let b ← h.getLast?
  match fromBars h with
  | none => none
  | some d => do
    let _ ← pair? e d
    NewExit.settleAt e (some a) ⟨h.length,b,Policies.read e d⟩

def observations (e : Entry) (xs : H) : List Quote :=
  ((xs.drop e.n).zipIdx).map (fun (b,j) => Frame.quote ⟨e.n+j+1,b,{}⟩)
def priceDesk (e : Entry) (xs : H) :=
  execute unitVenue e.pos (some ⟨"sim:冻结GG价单/v1",e.pos.name,e.sig.gg,e.sig.gg⟩) (observations e xs)

set_option maxRecDepth 80000
set_option maxHeartbeats 4000000
theorem lengths : stem.length = 1981 ∧ shelf.length = 30 := by decide +kernel
theorem touches_and_never_skips : (stem.drop 1196).findIdx? (fun b => decide (b.lo ≤ 19000)) = some 784 ∧
  NewExit.noLeap 19000 22152 ((market lowerBar).drop 1196) = true ∧
  NewExit.noLeap 19000 22152 ((market upperBar).drop 1196) = true := by decide +kernel
end SepClock
