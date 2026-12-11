import NT17Input

namespace NT17
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open ChanLab.Signal ChanLab.Tower
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem towerSome : (canonicalTower? R dir base).isSome = true := by decide +kernel
def t : LevelTower R dir base := (canonicalTower? R dir base).get towerSome
theorem actualTower : canonicalTower? R dir base = some t :=
  (Option.eq_some_iff_get_eq).2 ⟨towerSome,rfl⟩
theorem validCanonical : ValidDecomp t = true ∧ IsCanonical t = true := by decide +kernel

/-- 与 ofTowerStage? 取层相同：依次取 levels 和 top，超过 top 没有坐标。 -/
def rawRows {r : BlockRule} {c : CoarseDirPolicy} {b : AltSeq ℚ} (tower : LevelTower r c b) : List (List Nat) :=
  match tower.stages? with
  | none => []
  | some (ls,top) => (ls.map (fun (x : Stage ℚ × List Nat) => x.1.raw)) ++ [top.raw]

def coordAt {r : BlockRule} {c : CoarseDirPolicy} {b : AltSeq ℚ} (tower : LevelTower r c b) (m k : Nat) : Option Nat :=
  (rawRows tower)[m]?.bind (fun row => row[k]?)

theorem layers : t.cuts = [[0,8,16]] ∧ rawRows t = [List.range 18, [0,8,16]] := by decide +kernel
theorem confirmations : confirmedRow R 0 base.items = [8,16] ∧
    confirmedCuts R dir base = [[0,8,16]] := by decide +kernel

/-- 校验声明的底层段确实取自同一价格历史；原始段编号 i 对应报价下标 3*i。 -/
theorem rawTrace : base.items.length = 17 ∧ history.length = 52 ∧
    traces.IsChain (fun q q' => q.e = q'.a) ∧
    (∀ x ∈ traces.zipIdx,
      history.extract (3*x.2) (3*x.2+4) = [x.1.a,x.1.b,x.1.c,x.1.e] ∧ x.1.a ≠ x.1.b) ∧
    (∀ x ∈ base.items.zipIdx,
      x.1.source.first = 3*x.2 ∧ x.1.source.last = 3*(x.2+1) ∧
      history[x.1.source.first]? = some x.1.entry ∧ history[x.1.source.last]? = some x.1.exit) := by
  decide +kernel

theorem decSome : (dec 0 0).isSome = true := by decide +kernel
def d0 := (dec 0 0).get decSome
theorem observed : dec 0 0 = some d0 := Option.eq_some_iff_get_eq.mpr ⟨decSome,rfl⟩
theorem hasBlocks : d0.ledger.completed ≠ [] := by decide +kernel
def b0 := d0.ledger.completed.head hasBlocks
theorem blockRead :
    d0.marks = [0,8,16] ∧ b0.first = 0 ∧ b0.stop = 8 ∧ classifyTrend b0 = some .downtrend ∧
    b0.centers.map (fun z => (z.start,z.stop)) = [(0,4),(4,8)] ∧
    b0.centers.map (fun z => (z.zZone.hull.lo,z.zZone.hull.hi)) = [(55,69),(34,39)] ∧
    (d0.ledger.completed.map classifyTrend) = [some .downtrend,some .downtrend] := by decide +kernel
/-- 该点还是另一真实下跌块的起点；后块自身是严格更晚的已确认有向块。 -/
def b1 := d0.ledger.completed[1]'(by decide +kernel)
theorem laterTrend : b1 ∈ d0.ledger.completed ∧ b1.first = 8 ∧ b1.stop = 16 ∧
    classifyTrend b1 = some .downtrend ∧ b1.centers.map (fun z => (z.start,z.stop)) = [(8,12),(12,16)] ∧
    b1.centers.map (fun z => (z.zZone.hull.lo,z.zZone.hull.hi)) = [(26,40),(5,10)] := by decide +kernel
theorem ticks : history[24]? = some 40 ∧ history[48]? = some 11 ∧ history[51]? = some 9 ∧
    (history.zip history.tail).IsChain (fun x y => (x.1 < x.2) ≠ (y.1 < y.2)) ∧
    (history.zip history.tail).all (fun x => decide (x.1 ≠ x.2)) = true := by decide +kernel
theorem ruleRead : earlyTimingPullback base.items 0 8 = true ∧
    R.rank 0 base.items [] 0 8 = some 2 ∧ R.confirmed 0 base.items [] 0 8 = true ∧
    earlyTimingPullback base.items 8 16 = true ∧ R.confirmed 0 base.items [0] 8 16 = true := by decide +kernel

theorem location {m k : Nat} (h : coordAt t m k = some 8) :
    (m = 0 ∧ k = 8) ∨ (m = 1 ∧ k = 1) := by
  unfold coordAt at h
  rw [layers.2] at h
  cases m with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.bind_some] at h
    exact Or.inl ⟨rfl, by
      obtain ⟨hn,hval⟩ := List.getElem?_eq_some_iff.mp h
      simpa using hval⟩
  | succ m =>
    cases m with
    | zero =>
      cases k with
      | zero => contradiction
      | succ k =>
        cases k with
        | zero => exact Or.inr ⟨rfl,rfl⟩
        | succ k =>
          cases k <;> simp at h
    | succ m => simp at h

/-- 成功认证必须满足真实层长界，不从 origin 裁切数据。 -/
private theorem boundOfCert {P : Type} [LinearOrder P] {policy : CenterPolicy} {r : BlockRule}
    {m o : Nat} {xs : List (Seg P)} {marks : List Nat} {L : StageLedger r m xs marks}
    (h : certifyStage policy r m o xs marks = some L) : o ≤ xs.length := by
  by_contra hn
  simp [certifyStage, hn] at h

private theorem origins {m o : Nat} {d : Decomposition ℚ} (hd : dec m o = some d) : o < 18 := by
  have lengths : t.stages?.all (fun (ls,top) =>
    decide (top.items.length < 18) && ls.all (fun x => decide (x.1.items.length < 18))) = true := by decide +kernel
  unfold dec decompAtDepth? at hd
  rw [actualTower] at hd
  change Decomposition.ofTowerStage? t m (certifyStage pol R m o) = some d at hd
  unfold Decomposition.ofTowerStage? at hd
  split at hd
  · contradiction
  · rename_i ls top hst
    rw [hst] at lengths
    obtain ⟨ht,hl⟩ := Bool.and_eq_true_iff.mp lengths
    split at hd
    · contradiction
    · rename_i stage marks hsel
      split at hd
      · contradiction
      · rename_i ledger hc
        have ho := boundOfCert hc
        suffices ht' : stage.items.length < 18 by omega
        split at hsel
        · cases hsel; exact of_decide_eq_true ht
        · have hm := List.mem_of_getElem? hsel
          exact of_decide_eq_true (List.all_eq_true.mp hl _ hm)

/-- 越过本塔的顶层时，返回值本身为 none；不依赖坐标或观察起点。 -/
theorem noHigher (m o : Nat) : dec (m + 2) o = none := by
  have lens : t.stages?.all (fun (ls,_) => decide (ls.length = 1)) = true := by decide +kernel
  unfold dec decompAtDepth?
  rw [actualTower]
  change Decomposition.ofTowerStage? t (m+2) _ = none
  unfold Decomposition.ofTowerStage?
  split
  · rfl
  · rename_i ls top hst
    have hl : ls.length = 1 := of_decide_eq_true (by simpa [hst] using lens)
    have hne : ¬ m+2 = ls.length := by omega
    have hnone : ls[m+2]? = none := List.getElem?_eq_none (by omega)
    split
    · rfl
    · rename_i st cuts h
      simp [hne, hnone] at h

/-- origin 只改观测起点，不重编号 steps 或 marks。给出两个实际层的所有成功返回。 -/
theorem observedIndexing {m o : Nat} {d : Decomposition ℚ} (hd : dec m o = some d) :
    d.origin = o ∧
    ((m = 0 ∧ d.steps = base.items ∧ d.marks = [0,8,16]) ∨
     (m = 1 ∧ d.steps.length = 2 ∧ d.marks = [0])) := by
  have bounds := origins hd
  have chk : ∀ i : Fin 18,
      (dec 0 i).all (fun v => decide (v.origin = i.val ∧ v.steps = base.items ∧ v.marks = [0,8,16])) = true ∧
      (dec 1 i).all (fun v => decide (v.origin = i.val ∧ v.steps.length = 2 ∧ v.marks = [0])) = true := by decide +kernel
  obtain ⟨h0,h1⟩ := chk ⟨o,bounds⟩
  cases m with
  | zero =>
    simp [hd] at h0
    exact ⟨h0.1, Or.inl ⟨rfl,h0.2⟩⟩
  | succ m =>
    cases m with
    | zero =>
      simp [hd] at h1
      exact ⟨h1.1, Or.inr ⟨rfl,h1.2⟩⟩
    | succ m => rw [noHigher] at hd; contradiction

/-- 一类点的必要结构：该切点为结束边界，且末枢在此前已闭合。 -/
def tailRoom (d : Decomposition ℚ) (k : Nat) : Bool :=
  d.ledger.completed.any fun b => decide (b.stop = k) && b.centers.reverse.head?.any (fun z => decide (z.stop < k))

private theorem firstOff {d : Decomposition ℚ} {k : Nat} (hr : tailRoom d k = false)
    (J : StrengthJudge ℚ) (s : Dir) : firstPoint d J s k = false := by
  unfold tailRoom at hr
  unfold firstPoint
  apply Bool.and_eq_false_iff.mpr; right
  apply List.any_eq_false.mpr
  intro b hb
  have h := List.any_eq_false.mp hr b hb
  by_cases he : b.stop = k
  · simp only [he,decide_true,Bool.true_and] at h
    cases hc : b.centers.reverse with
    | nil => simp
    | cons z rest =>
      have hz : ¬ z.stop < k := by simpa [hc] using h
      cases rest <;> cases d.closingDir? (k-1) <;> cases d.prices? (k-1) <;> simp [hz]
  · simp [he]

def noShape (d : Decomposition ℚ) (k : Nat) : Bool :=
  !tailRoom d k && !tailRoom d (k-2) && !thirdPoint d .up k && !thirdPoint d .down k

private theorem allFinite : ∀ o : Fin 18,
    ((dec 0 o).all (noShape · 8) && (dec 1 o).all (noShape · 1)) = true := by decide +kernel

theorem noSignal (J : StrengthJudge ℚ) (s : Dir) {m o k : Nat} {d : Decomposition ℚ}
    (hd : dec m o = some d) (hc : coordAt t m k = some 8) :
    firstPoint d J s k = false ∧ secondStrength? d J s k = none ∧ thirdPoint d s k = false := by
  have hf := Bool.and_eq_true_iff.mp (allFinite ⟨o,origins hd⟩)
  have hn : noShape d k = true := by
    rcases location hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simpa [hd] using hf.1
    · simpa [hd] using hf.2
  simp only [noShape, Bool.and_eq_true, Bool.not_eq_true'] at hn
  have hprior := firstOff hn.1.1.2 J s
  exact ⟨firstOff hn.1.1.1 J s, by simp [secondStrength?, hprior], by cases s <;> tauto⟩
end NT17
