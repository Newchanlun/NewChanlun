import ActualRows
import FeedbackCases
import ChanLab.Proved.TrendType.Defs
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Proofs.CanonicalTower ChanLab.Signal ChanLab.Tower
open R2.Directional R2.TypedGlue R2.Interval ChanLab.TrendType
namespace R2.RuleView.Cases
set_option synthInstance.maxSize 512
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

def old (xs : List (Seg Nat)) := confirmedRow (carryNineRule CarryNineParams.default) 0 xs
def ledger (xs : List (Seg Nat)) := readCertified .maxExt xs 0 (old xs)
def coords {xs : List (Seg Nat)} (f : Finished xs) :=
  f.centers.map fun z=>(z.start,z.stop,z.zZone.hull.lo,z.zZone.hull.hi)
def kinds {xs : List (Seg Nat)} (l r m : Finished xs) := (classifyTrend l,classifyTrend r,classifyTrend m)
def seamStep {xs : List (Seg Nat)} (l r : Finished xs) (k : TrendKind) := 
  ((l.centers.getLast?).bind (fun a => r.centers.head?.map (joinStep true k a))).getD false
def fixed (xs : List (Seg Nat)) : Option (Finished xs × Finished xs × Finished xs) := do
  let [l,r] ← ledger xs | none
  let m ← glue? l r
  return (l,r,m)
theorem fixed_sound {xs : List (Seg Nat)} {l r m : Finished xs} (h : fixed xs=some (l,r,m)) :
    ledger xs=some [l,r] ∧ l.stop=r.first ∧ Matches m l r := by
  unfold fixed at h
  cases cs : ledger xs with
  | none=>simp [cs] at h
  | some fs=>
    cases fs with
    | nil=>simp [cs] at h
    | cons a fs=>
      cases fs with
      | nil=>simp [cs] at h
      | cons b fs=>
        cases fs with
        | cons=>simp [cs] at h
        | nil=>
          rw [cs] at h
          change ((glue? a b).bind fun z=>some (a,b,z))=some (l,r,m) at h
          unfold glue? at h
          split at h <;> rename_i adj
          · split at h <;> rename_i se
            · cases h;exact ⟨rfl,adj,rfl,rfl,rfl⟩
            · contradiction
          · contradiction

structure Seen where
  first : Nat
  cut : Nat
  stop : Nat
  types : Option TrendKind × Option TrendKind × Option TrendKind
  windows : List (Nat × Nat × Nat × Nat)
  joinUp : Bool
  joinDown : Bool
  deriving DecidableEq
def readPair (ps : List Nat) : Option Seen := (fixed (prices ps)).map fun (l,r,m) =>
  ⟨l.first,l.stop,r.stop,kinds l r m,coords m,seamStep l r .uptrend,seamStep l r .downtrend⟩
def rowPair (ps : List Nat) := let xs:=prices ps; (old xs,row .maxExt 0 xs)
def strict (ps : List Nat) := let xs:=prices ps; xs.all (fun s=>s.priceDir?.isSome) &&
    decide (xs.IsChain (fun s t=>s.dir ≠ t.dir ∧ s.exit=t.entry))
def up16 : List Nat := [100,105,103,110,103,109,107,112,111,117,115,122,117,120,118,126,119]
def down21 : List Nat := [100,102,94,99,97,99,97,98,91,93,91,94,87,89,82,88,83,89,81,84,79,83]
def doubleDown21 : List Nat := [100,102,94,99,97,99,97,98,91,93,91,94,86,88,86,90,85,86,83,85,79,83]
def flat18 : List Nat := (List.range 19).map (· % 2)
/-- 保留原九段规则的已确认界，不需换账；两盘整可合法合上涨，连接段也非空。 -/
theorem up_obstruction :
    strict up16=true ∧ rowPair (up16.take 10)=([9],[0,9]) ∧ rowPair up16=([9,16],[0,9,16]) ∧
    readPair up16=some ⟨0,9,16,(some .consolidation,some .consolidation,some .uptrend),
      [(2,7,103,112),(10,14,115,122)],true,false⟩ := by decide +kernel
/-- 已经完成的下跌再接盘整、保持原账仍为下跌；不是事后补选切点。 -/
theorem down_obstruction :
    strict down21=true ∧ rowPair (down21.take 12)=([11],[0,11]) ∧
    (ledger (prices (down21.take 12))).map (fun fs=>fs.map (fun f=>(classifyTrend f,coords f))) =
      some [(some .downtrend,[(3,6,97,99),(8,11,91,94)])] ∧
    rowPair down21=([11,21],[0,11,21]) ∧ readPair down21=some
      ⟨0,11,21,(some .downtrend,some .consolidation,some .downtrend),
        [(3,6,97,99),(8,11,91,94),(13,19,81,89)],false,true⟩ := by decide +kernel
/-- 同一已确认的 11 段下跌，换一种真实延长：两个相邻的下跌可原账合成一个下跌。 -/
theorem same_kind :
    strict doubleDown21=true ∧ doubleDown21.take 12=down21.take 12 ∧
    rowPair doubleDown21=([11,21],[0,11,21]) ∧ readPair doubleDown21=some
      ⟨0,11,21,(some .downtrend,some .downtrend,some .downtrend),
        [(3,6,97,99),(8,11,91,94),(12,16,86,90),(18,21,79,85)],false,true⟩ := by decide +kernel

theorem two_down_fixed :
    ∃ l r m : Finished (prices doubleDown21), ledger (prices doubleDown21)=some [l,r] ∧
      l.stop=r.first ∧ Matches m l r ∧ classifyTrend l=some .downtrend ∧
      classifyTrend r=some .downtrend ∧ classifyTrend m=some .downtrend := by
  have h := same_kind.2.2.2
  unfold readPair at h
  cases e : fixed (prices doubleDown21) with
  | none=>simp [e] at h
  | some ts=>
    obtain ⟨l,r,m⟩:=ts
    simp only [e,Option.map_some,Option.some.injEq,Seen.mk.injEq] at h
    obtain ⟨a,b,c⟩:=fixed_sound e
    rcases h with ⟨_,_,_,kk,_⟩
    have q : kinds l r m=(some .downtrend,some .downtrend,some .downtrend) := kk
    simp only [kinds,Prod.mk.injEq] at q
    exact ⟨l,r,m,a,b,c,q⟩

/-- 两本书确可原样拼为 Finished，却不分类；另一本同端点合法单枢账补回盘整。 -/
theorem changed_book :
    strict flat18=true ∧ rowPair flat18=([9,18],[0,9,18]) ∧ readPair flat18=some
      ⟨0,9,18,(some .consolidation,some .consolidation,none),[(0,7,0,1),(9,16,0,1)],false,false⟩ ∧
    (search (prices flat18) 0 18 .consolidation).map (fun f=>(f.first,f.stop,classifyTrend f,coords f)) =
      some (0,18,some .consolidation,[(0,16,0,1)]) := by decide +kernel

open R2.Feedback.Cases in
theorem actual_two_rows :
    canonicalCuts (rowAdapter .maxExt) .firstSegment base61 =
      [[0,9,14,17,26,35,40,43,52,61],[0,61]] ∧
    confirmedCuts (rowAdapter .maxExt) .firstSegment base61 =
      [[0,9,14,17,26,35,40,43,52,61],[0,61]] := by
  rw [(publicTowers .maxExt base61).1,(publicTowers .maxExt base61).2]
  simp only [and_self]
  decide +kernel
open R2.Feedback.Cases in
def base26 : AltSeq Nat := ⟨(stage 26).items,by decide +kernel⟩

/-- 14 是反馈真补切，不是子规则当行的规范或已确认界，故反馈并非总由完整子规则块串成。 -/
theorem not_whole_subblocks :
    (canonicalCuts (carryNineRule CarryNineParams.default) .firstSegment base26).head?=some [0,9,17,26] ∧
    (confirmedCuts (carryNineRule CarryNineParams.default) .firstSegment base26).head?=some [0,9,17,26] ∧
    (confirmedCuts (rowAdapter .maxExt) .firstSegment base26).head?=some [0,9,14,17,26] := by
  rw [(publicTowers .maxExt base26).2]
  decide +kernel

#print axioms fixed_sound
#print axioms up_obstruction
#print axioms down_obstruction
#print axioms same_kind
#print axioms two_down_fixed
#print axioms changed_book
#print axioms actual_two_rows
#print axioms not_whole_subblocks
end R2.RuleView.Cases
