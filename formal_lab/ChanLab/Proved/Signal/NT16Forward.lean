module

public import ChanLab.Proved.Signal.NT16Forward.Clock
public import ChanLab.Proved.Signal.NT16Forward.Ledger
public import Chan.Proofs.RealEndpoints

/-! # NT-16：回看同一原报价上的已确认转折（#2763）
给定报价下标 `t`，用 `sourcedCriterion` 判断：每一条共享已见前缀的后市能否在当前或以后
读到该点的确认跌涨块，并在点后见到严格高价。块的位置是摆界 `b`；两侧的来源和端价
都指回这笔报价才算同一个点。`uniform143` 给出深度 1 在所有延拓上的实账。
这是第 21 课所述转折的一种事后结构读法；高价可能在决策之前已经发生。 -/

@[expose] public section

namespace ChanLab.Signal.NT16Forward

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Limits
open ChanLab.Tower ChanLab.Signal.NT17Reversal
set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- 左摆终点、右摆起点的来源时标和端点价都指向同一笔报价。 -/

def AtQuote (s : AltSeq ℚ) (b t : Nat) (v : ℚ) : Prop :=
  b > 0 ∧ (s.items[b-1]?.map fun a => (a.source.last,a.exit)) = some (t,v) ∧
    (s.items[b]?.map fun a => (a.source.first,a.entry)) = some (t,v)

def AtSource (v : ℚ) (s : AltSeq ℚ) (m t : Nat) : Prop :=
  ∃ b, TurnAt s m b ∧ AtQuote s b t v

def BuyAtSource (s : AltSeq ℚ) (J : StrengthJudge ℚ) (t : Nat) (v : ℚ) : Prop :=
  ∃ b, AtQuote s b t v ∧ BuyAt s J b

/-- H=True；读转折的窗口包含当下。价格见证只须严格晚于指定报价 t。 -/

def SourcedSafe (ps : List ℚ) (t : Fin ps.length) : Prop :=
  Safe (fun x m i => ∃ n ≥ ps.length, AtSource ps[t.val] (extract (prefixOf x n)) m i)
    (fun _ => True) ps t.val

theorem sourcedCriterion (qs : List ℚ) (last : ℚ) (t : Fin (qs ++ [last]).length) :
    SourcedSafe (qs ++ [last]) t ↔
      (∃ m, AtSource ((qs ++ [last])[t.val]) (extract (qs ++ [last])) m t.val) ∧
        SeenHigher (qs ++ [last]) t := by
  simpa [SourcedSafe] using twoClockCriterion qs last t (AtSource ((qs ++ [last])[t.val]))

/-- 比 SourcedSafe 要求更强：在每条后市都能选定一层，其后每一次取该层都仍见此转折。 -/

def PersistentlySafe (ps : List ℚ) (t : Fin ps.length) : Prop :=
  Safe (fun x m i => ∀ n ≥ ps.length, AtSource ps[t.val] (extract (prefixOf x n)) m i)
    (fun _ => True) ps t.val

theorem originalAligned : AtQuote (extract history) 71 71 2 := by
  unfold AtQuote; decide +kernel

/-- 在 143 笔带上可用同一个 71，是因为两摆都指向报价 71。反向也唯一，故其他摆界的
买信号不能用来补这个报价点。 -/

theorem originalBoundary {b : Nat} {v : ℚ} (h : AtQuote (extract history) b 71 v) : b = 71 := by
  change AtQuote base b 71 v at h
  have hr := h.2.2
  cases hb : base.items[b]? with
  | none => simp [hb] at hr
  | some a =>
    simp [hb] at hr
    have htime := tickRead.2.2.2.2.2.2.2.1 (a,b)
      (List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using hb))
    exact htime.1.symm.trans hr.1

theorem noBuy143 (J : StrengthJudge ℚ) : ¬ BuyAtSource (extract history) J 71 2 := by
  change ¬ BuyAtSource base J 71 2
  rintro ⟨b,hsrc,w,m,o,k,d,hw,hd,hk,hits⟩
  obtain rfl := originalBoundary hsrc
  have ht : canonicalTower? rule coarseDir base = some tower := canonical_tower.1
  rw [ht] at hw
  cases hw
  exact (reversalCounterexample J).2.1 ⟨m,o,k,d,.up,hd,hk,hits⟩

theorem historyLen : history.length = 143 := by decide +kernel

/-- 所有相容后市、每个 n≥143：实际存在深度一的起点零账；其他起点只在成功返账时断言。
两处块尾仍为 8、16，映回 71、141，完整中枢列和类别仍与 NT-17 相同。 -/

theorem uniform143 {x : InfPath ℚ} (h : Compatible x history) (n : Nat) (hn : 143 ≤ n) :
    let s := extract (prefixOf x n)
    (TurnAt s 1 71 ∧ AtQuote s 71 71 2) ∧ Retains s 71 0 ∧
      ∀ o d, decompAtDepth? centerPolicy rule coarseDir 1 o s = some d → Retains s 71 o := by
  have hp := grow x (n:=history.length) (k:=n) (historyLen ▸ hn)
  rw [show prefixOf x history.length = history from h] at hp
  have pre := extractPre hp
  have ⟨atZero,atReturned⟩ := retainedLedgers pre
  obtain ⟨hb,hl,hr⟩ := originalAligned
  have pl := getElem?_of_prefix pre (i:=70) (by decide +kernel)
  have pr := getElem?_of_prefix pre (i:=71) (by decide +kernel)
  exact ⟨⟨turnOfRetained atZero,hb,pl ▸ hl,pr ▸ hr⟩,atZero,atReturned⟩

/-- 同一 143 笔前缀上的三个读法：从现在起持久、截至现在曾见、严格晚于现在再读。
取同一深度 1；严格高价取已见的报价 72，价格 16 > 2。 -/

theorem readClocks143 :
    PersistentlySafe history ⟨71, by decide +kernel⟩ ∧
    Safe (fun x m t => ∃ n ≤ 143, AtSource 2 (extract (prefixOf x n)) m t)
      (fun _ => True) history 71 ∧
    Safe (fun x m t => ∃ n > 143, AtSource 2 (extract (prefixOf x n)) m t)
      (fun _ => True) history 71 := by
  have rise {x : InfPath ℚ} (hc : Compatible x history) : ∃ e, 71 < e ∧ x 71 < x e := by
    refine ⟨72,by decide,?_⟩
    rw [seenValue hc 71 (by decide +kernel),seenValue hc 72 (by decide +kernel)]
    decide +kernel
  have read {x} (hc : Compatible x history) (n hn) : AtSource 2 (extract (prefixOf x n)) 1 71 :=
    ⟨71,(uniform143 hc n hn).1⟩
  exact ⟨fun _ hc _ => ⟨1,fun n hn => read hc n (historyLen ▸ hn),rise hc⟩,
    fun _ hc _ => ⟨1,⟨143,le_rfl,read hc 143 le_rfl⟩,rise hc⟩,
    fun _ hc _ => ⟨1,⟨144,by decide,read hc 144 (by decide)⟩,rise hc⟩⟩

/-- 存在一条处处正价的相容后市，之后任一重算、任择力度，仍读不到该报价的买信号。 -/

theorem foreverBlind :
    ∃ x, Compatible x history ∧ (∀ n, 0 < x n) ∧
      ∀ n ≥ 143, AtSource 2 (extract (prefixOf x n)) 1 71 ∧
        ∀ J, ¬ BuyAtSource (extract (prefixOf x n)) J 71 2 := by
  let pre := left ++ right
  have len : pre.length+1 = 143 := by decide +kernel
  let x := stopped pre 32
  have adm : Compatible x history := fullCylinder (pre ++ [32]) (fun _ => 32)
  refine ⟨x,adm,?_,?_⟩
  · intro n
    by_cases hn : n < history.length
    · rw [seenValue adm n hn]
      exact (show ∀ q ∈ history, 0 < q by decide +kernel) _ (List.getElem_mem hn)
    · change 0 < (history[n]?).getD 32
      rw [List.getElem?_eq_none (Nat.le_of_not_gt hn)]; decide
  · intro n hn
    refine ⟨⟨71,(uniform143 adm n hn).1⟩,?_⟩
    rw [show extract (prefixOf x n) = extract history from stoppedBase pre 32 n (len ▸ hn)]
    exact noBuy143

open Chan.Proofs.RealEndpoints

theorem rawCutBound {b' : AltSeq ℚ} {w : LevelTower rule coarseDir b'} {m k e : Nat} (h : rawAt w m k = some e) : e ≤ b'.items.length := by
  unfold rawAt at h
  cases ht : w.stages? with
  | none => simp [ht] at h
  | some pair =>
    obtain ⟨ls,top⟩ := pair
    simp only [ht,Option.bind_some] at h
    split at h
    · simp only [Option.bind_some] at h
      exact (tower_allStages_base_endpoints w ht top (by simp)).choose_spec.2.1 e (List.mem_of_getElem? h)
    · cases hi : ls[m]? with
      | none => simp [hi] at h
      | some q =>
        simp only [hi,Option.bind_some] at h
        exact (tower_allStages_base_endpoints w ht q.1 (List.mem_append_left _ (List.mem_map_of_mem (f:=Prod.fst) (List.mem_of_getElem? hi)))).choose_spec.2.1 e (List.mem_of_getElem? h)

theorem interior {b' : AltSeq ℚ} {m p : Nat} (h : TurnAt b' m p) : p < b'.items.length := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,e,he,_,hlt⟩ := h
  exact lt_of_lt_of_le hlt (rawCutBound he)

def before := history.take 72

theorem earlyPrefix : before ++ [16] = history.take 73 ∧ before.length = 72 ∧ (extract (before ++ [16])).items.length = 71 := by decide +kernel

/-- 第 73 笔已经高于旧点，但续报 16 的账永远没有右块；同一前缀另有后市在深度一确认。 -/

theorem twoFutures73 :
    Compatible (stopped before 16) (before ++ [16]) ∧
    (∀ n ≥ 73, ∀ m, ¬ TurnAt (extract (prefixOf (stopped before 16) n)) m 71) ∧
    (∃ y, Compatible y (before ++ [16]) ∧ TurnAt (extract (prefixOf y 143)) 1 71) := by
  refine ⟨fullCylinder _ _,?_,?_⟩
  · intro n hn m ht
    rw [stoppedBase before 16 n (by simpa [earlyPrefix.2.1] using hn)] at ht
    have h := interior ht; rw [earlyPrefix.2.2] at h; omega
  · let y := extendWith history (fun _ => 32)
    have hy : Compatible y history := fullCylinder _ _
    refine ⟨y,?_,(uniform143 hy 143 le_rfl).1.1⟩
    rw [earlyPrefix.1]
    apply List.ext_getElem
    · simp [prefixOf]
    · intro i hi hi'
      have iLt : i < history.length := by simp at hi'; omega
      simp [prefixOf,y,extendWith,iLt]

def lowFuture := extendWith history (fun _ => 1)

def highFuture := extendWith history (fun _ => 100)

theorem positiveTails :
    Compatible lowFuture history ∧ Compatible highFuture history ∧
    (∀ n, 0 < lowFuture n ∧ 0 < highFuture n) ∧
    (∀ n ≥ 143, lowFuture n = 1 ∧ highFuture n = 100) ∧
    lowFuture 71 = 2 ∧ lowFuture 72 = 16 ∧ lowFuture 142 = 32 := by
  have pos : ∀ q ∈ history, 0 < q := by decide +kernel
  refine ⟨fullCylinder _ _,fullCylinder _ _,?_,?_,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · intro n
    by_cases hn : n < history.length
    · simpa [lowFuture,highFuture,extendWith,List.getElem?_eq_getElem hn] using pos _ (List.getElem_mem hn)
    · simp [lowFuture,highFuture,extendWith,List.getElem?_eq_none (Nat.le_of_not_gt hn)]; decide
  · intro n hn
    have h : history.length ≤ n := by rwa [historyLen]
    simp [lowFuture,highFuture,extendWith,List.getElem?_eq_none h]

end ChanLab.Signal.NT16Forward
