module

public import ChanLab.Proved.Signal.NT17Technical.Raw
public import ChanLab.Proved.Signal.NT17Technical.Observation
import Chan.Proofs.CanonicalTowerExistence

/-! # 技术线段界 71 是确认的跌转涨，对任意力度均无当前三类点（#2763 NT-17）。 -/
namespace ChanLab.Signal.NT17Technical
open Chan.Defs Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower ChanLab.Tower
open NT17Reversal (rule coarseDir centerPolicy lowerCuts rawCuts noShape)
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 4096

private def w : LevelTower rule coarseDir base :=
  ⟨⟨[⟨lowerCuts, by decide +kernel, by decide +kernel, by decide +kernel⟩,
      ⟨[0,71,141], by decide +kernel, by decide +kernel, by decide +kernel⟩], by decide +kernel⟩,
    by decide +kernel, by decide +kernel⟩

private abbrev stageBook (m o : Nat) :=
  Decomposition.ofTowerStage? w m (certifyStage centerPolicy rule m o)

private def depthOne := (stageBook 1 0).get (by decide +kernel)

/-- 调用者只给力度 J。反转和无信号取同一段界；两处正控来自同塔深度 1 的同一本账。 -/
public theorem parsedWithControls (J : StrengthJudge ℚ) :
    turnAt (closed quotes) 71 ∧ ¬ hasSignal (closed quotes) J 71 ∧ thirdControls (closed quotes) := by
  rw [rawToCert]
  have actual : canonicalTower? rule coarseDir base = some w := by
    obtain ⟨t,ht,_,hc⟩ := canonicalTower?_isSome rule coarseDir carry_det carry_minThree base
    have cuts : canonicalCuts rule coarseDir base = w.cuts := by decide +kernel
    exact (levelTower_eq_of_sameCuts (hc.trans cuts) : t = w) ▸ ht
  have readBook (m o : Nat) : book base m o = stageBook m o := by simp [decompAtDepth?,actual]
  have one : book base 1 0 = some depthOne :=
    (readBook 1 0).trans (Option.some_get _).symm
  have coord (m k : Nat) : cutAt base m k = (rawCuts m)[k]? := by
    rw [cutAt,actual,Option.bind_some]
    -- 只比较各层的段界；两种 NT-17 底座的原始时间窗不同，不拿旧塔充当本塔。
    let rows := w.stages?.map fun (ls,top) => (ls.map (fun x : Stage ℚ × List Nat => x.1.raw),top.raw)
    have cert : rows = some ([List.range 142,lowerCuts],[0,71,141]) := by decide +kernel
    unfold NT16Forward.rawAt
    cases hs : w.stages? with
    | none => simp [rows, hs] at cert
    | some st =>
      obtain ⟨ls,top⟩ := st
      simp only [rows, hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at cert
      obtain ⟨hm,ht⟩ := cert
      have len : ls.length = 2 := by simpa using congrArg List.length hm
      simp only [Option.bind_some]
      simp only [beq_iff_eq]
      by_cases h : m = ls.length
      · simp [h,len,ht,rawCuts]
      · simp only [h, ↓reduceIte]
        have eq := congrArg (fun l : List (List Nat) => l[m]?) hm
        simp only [List.getElem?_map] at eq
        trans ((ls[m]?).map (fun x : Stage ℚ × List Nat => x.1.raw)).bind (fun xs => xs[k]?)
        · cases ls[m]? <;> rfl
        rw [eq]
        rcases m with _ | _ | _ | m
        · rfl
        · rfl
        · omega
        · simp [rawCuts]
  refine ⟨?_, ?_, ?_⟩
  · let left := depthOne.ledger.completed[0]'(by decide +kernel)
    let right := depthOne.ledger.completed[1]'(by decide +kernel)
    exact ⟨1,w,0,depthOne,actual,one,(left,right),by decide +kernel,
      by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      by decide +kernel,by decide +kernel,141,by decide +kernel,by decide,by decide⟩
  · rintro ⟨m,o,k,d,s,hd,hk,hit⟩
    rw [readBook] at hd
    have bound : w.stages?.all (fun (ls,top) =>
      decide (top.items.length < 142) && ls.all (fun x => decide (x.1.items.length < 142))) = true := by decide +kernel
    obtain ⟨⟨ho,_⟩,hl⟩ := NT17Reversal.certifiedBookBounds w bound hd
    have checked : ∀ o : Fin 142,
        (stageBook 0 o).all (noShape · 71) = true ∧
        (stageBook 1 o).all (noShape · 8) = true ∧
        (stageBook 2 o).all (noShape · 1) = true := by decide +kernel
    obtain ⟨c0,c1,c2⟩ := checked ⟨o,by omega⟩
    rw [coord] at hk
    have shut : noShape d k = true := by
      rcases NT17Reversal.locations71 hk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simpa [hd] using c0
      · simpa [hd] using c1
      · simpa [hd] using c2
    obtain ⟨h1,h2,h3⟩ := NT17Reversal.noPointsOfNoShape J s shut
    simp [h1,h2,h3] at hit
  · exact ⟨depthOne,one,(coord 1 6).trans (by decide +kernel),by decide +kernel,
      (coord 1 14).trans (by decide +kernel),by decide +kernel⟩

/-- 原研究件的四项读法：任意 J，一处确认反转无信号，同塔另外两处有信号。 -/
public theorem parsed (J : StrengthJudge ℚ) :
    turnAt (closed quotes) 71 ∧ ¬ hasSignal (closed quotes) J 71 ∧
    hasSignal (closed quotes) J 52 ∧ hasSignal (closed quotes) J 123 := by
  obtain ⟨turn,miss,d,bookEq,c52,sell,c123,buy⟩ := parsedWithControls J
  exact ⟨turn,miss,⟨1,0,6,d,.down,bookEq,c52,Or.inr (Or.inr (Bool.and_eq_true_iff.mp sell).2)⟩,
    ⟨1,0,14,d,.up,bookEq,c123,Or.inr (Or.inr (Bool.and_eq_true_iff.mp buy).2)⟩⟩

/-- 对照输入也可以使用可执行证书：比较全部技术段字段，成功才交付该输入上的证明。 -/
@[expose] public def certificate (q : List ℚ) : Option (PLift (∀ J : StrengthJudge ℚ,
    turnAt (closed q) 71 ∧ ¬ hasSignal (closed q) J 71 ∧
    hasSignal (closed q) J 52 ∧ hasSignal (closed q) J 123)) :=
  if h : closed q = base then some ⟨fun J => (h.trans rawToCert.symm) ▸ parsed J⟩ else none

end ChanLab.Signal.NT17Technical
