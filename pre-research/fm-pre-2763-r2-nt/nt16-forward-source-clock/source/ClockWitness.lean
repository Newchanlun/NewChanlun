import Readouts

namespace IndependentNT16
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Limits
open Chan.Proofs.CanonicalTower ChanLab.Signal ChanLab.Tower Reversal Forward
set_option maxHeartbeats 0
set_option maxRecDepth 200000

-- 只在带头补 72 个 40，后面与原带相同；命名最后一笔，供原有定理消费。
def beforeClose : List ℚ := List.replicate 72 40 ++ (left ++ right)
def shifted := beforeClose ++ [32]
abbrev bs := extract shifted
def tw : LevelTower R dir bs :=
  ⟨⟨[⟨row,by decide +kernel,by decide +kernel,by decide +kernel⟩,
     ⟨[0,71,141],by decide +kernel,by decide +kernel,by decide +kernel⟩],
    by decide +kernel⟩,by decide +kernel,by decide +kernel⟩
theorem actualShift : canonicalTower? R dir bs = some tw := by
  obtain ⟨w,hw,_,hc⟩ := canonicalTower?_isSome R dir carry_det carry_minThree bs
  have cuts : canonicalCuts R dir bs = rows := by decide +kernel
  have eq : w = tw := levelTower_eq_of_sameCuts (hc.trans cuts : w.cuts = tw.cuts)
  exact eq ▸ hw

abbrev bookS := Decomposition.ofTowerStage? tw 1 (certifyStage pol R 1 0)
theorem bookOk : bookS.isSome := by decide +kernel
def acct := bookS.get bookOk
def l := acct.ledger.completed[0]'(by decide +kernel)
def r := acct.ledger.completed[1]'(by decide +kernel)
theorem turn71 : TurnAt bs 1 71 := by
  have read : decompAtDepth? pol R dir 1 0 bs = some acct := by
    unfold decompAtDepth?
    rw [actualShift]
    exact (Option.some_get bookOk).symm
  refine ⟨tw,0,acct,actualShift,read,(l,r),?_,?_,?_,?_,?_,?_,?_,?_,141,?_,by decide,by decide⟩ <;> decide +kernel

-- 对一个内部底摆界 b，从左右两段分别读来源和端点价，二者必须指同一原报价。
def AtQuote (s : AltSeq ℚ) (b t : Nat) (v : ℚ) : Prop :=
  b > 0 ∧ ((s.items[b-1]?).map (fun a => (a.source.last,a.exit))) = some (t,v) ∧
    ((s.items[b]?).map (fun a => (a.source.first,a.entry))) = some (t,v)

theorem originalAligned : AtQuote (extract history) 71 71 2 := by
  unfold AtQuote; decide +kernel
-- 原带来源对齐在每条后市上保留：已封的两个底摆含完整 source、entry、exit。
theorem originalAlignedLater {x : InfPath ℚ} (h : Compatible x history) (n : Nat) (hn : 143 ≤ n) :
    AtQuote (extract (prefixOf x n)) 71 71 2 := by
  have hp := grow x (n:=history.length) (k:=n) (historyLen ▸ hn)
  rw [show prefixOf x history.length = history from h] at hp
  have pre := extractPre hp
  have h70 := getElem?_of_prefix pre (i:=70) (by decide +kernel)
  have h71 := getElem?_of_prefix pre (i:=71) (by decide +kernel)
  change 71 > 0 ∧ _ = _ ∧ _ = _
  exact ⟨by decide, h70 ▸ originalAligned.2.1, h71 ▸ originalAligned.2.2⟩

theorem shiftedAligned : AtQuote bs 71 143 2 := by
  unfold AtQuote; decide +kernel
theorem priceReads :
    shifted.length = 215 ∧ bs.items.length = 141 ∧
    shifted[71]? = some 40 ∧ shifted[143]? = some 2 ∧ shifted[144]? = some 16 ∧
    (∀ v ∈ shifted, v ≤ 40) := by decide +kernel

-- 两种时钟分开：Q 可读来源，点价由原报价 t 读取。保持末价强迫当前见证。
theorem twoClockCriterion (qs : List ℚ) (v : ℚ) (t : Fin (qs ++ [v]).length)
    (Q : AltSeq ℚ → Nat → Nat → Prop) :
    Safe (fun x m i => ∃ n ≥ qs.length+1, Q (extract (prefixOf x n)) m i)
      (fun _ => True) (qs ++ [v]) t.val ↔
      (∃ m, Q (extract (qs ++ [v])) m t.val) ∧ SeenHigher (qs ++ [v]) t := by
  constructor
  · intro h
    constructor
    · apply (allEventuallyIffNow qs v (fun b => ∃ m, Q b m t.val)).mp
      intro x hx
      obtain ⟨m,⟨n,hn,a⟩,_⟩ := h x hx trivial
      exact ⟨n,hn,m,a⟩
    · exact (forcedPrice _ t).mp fun x hx => (h x hx trivial).choose_spec.2
  · rintro ⟨⟨m,a⟩,hi⟩ x hx _
    refine ⟨m,⟨(qs ++ [v]).length,by simp,?_⟩,(forcedPrice _ t).mpr hi x hx⟩
    rwa [show prefixOf x (qs ++ [v]).length = qs ++ [v] from hx]

-- 以实际来源 t 取价；是否能在现在/将来读到，仍由送审件的全路径 Safe 量化。
def turnBySource (v : ℚ) (x : InfPath ℚ) (m t : Nat) : Prop :=
  ∃ n ≥ shifted.length, ∃ b,
    TurnAt (extract (prefixOf x n)) m b ∧ AtQuote (extract (prefixOf x n)) b t v

theorem sourcedSafe : Safe (turnBySource 2) (fun _ => True) shifted 143 := by
  intro x hc _
  refine ⟨1,⟨shifted.length,le_rfl,71,?_,?_⟩,144,by decide,?_⟩
  · rw [show prefixOf x shifted.length = shifted from hc]; exact turn71
  · rw [show prefixOf x shifted.length = shifted from hc]; exact shiftedAligned
  · rw [seenValue hc 143 (by decide +kernel),seenValue hc 144 (by decide +kernel)]
    decide +kernel

def unbridged (x : InfPath ℚ) (m t : Nat) :=
  ∃ n ≥ beforeClose.length+1, TurnAt (extract (prefixOf x n)) m t

theorem unbridgedFalse143 : ¬ Safe unbridged (fun _ => True) shifted 143 := by
  intro h
  obtain ⟨⟨m,ht⟩,_⟩ := (localCriterion beforeClose 32 ⟨143,by decide +kernel⟩).mp h
  have bad := interior ht
  change 143 < bs.items.length at bad
  rw [priceReads.2.1] at bad
  omega

theorem unbridgedFalse71 : ¬ Safe unbridged (fun _ => True) shifted 71 := by
  intro h
  obtain ⟨_,e,_,higher⟩ := (localCriterion beforeClose 32 ⟨71,by decide +kernel⟩).mp h
  have cap := priceReads.2.2.2.2.2 _ (List.getElem_mem (l := shifted) e.isLt)
  have at71 := (List.getElem?_eq_some_iff.mp priceReads.2.2.1).2
  change shifted[71] < shifted[e.val] at higher
  rw [at71] at higher
  exact (not_lt_of_ge cap) higher

-- 可直接读出第 1 层实账的两块、底摆号与来源时钟。
#eval (shifted.length, desc shifted, (rawAt tw 1 8, rawAt tw 1 16))
#eval ((bs.items[70]?).map spanRead, (bs.items[71]?).map spanRead)
#eval ([71,143,144,214] : List Nat).map fun i => (i,shifted[i]?)
#print axioms originalAlignedLater
#print axioms twoClockCriterion
#print axioms originalAligned
#print axioms sourcedSafe
#print axioms unbridgedFalse143
#print axioms unbridgedFalse71
end IndependentNT16
