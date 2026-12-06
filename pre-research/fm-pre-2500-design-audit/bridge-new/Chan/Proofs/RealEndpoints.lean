module

public import Chan.Defs.Base.Segment
public import Chan.Defs.Dynamics.Divergence
public import Chan.Proofs.CanonicalTowerExistence

/-!
# FM-Seg 真实端价主证明模块（#2500）

本模块证明以下五组一般定理，全部不使用 `sorry`、`native_decide` 或新增公理：

1. 第 0 层精确透传：`parse_records_exact` 证明公开入口 `parseSegments` 逐字段保留
   `segmentTrace.map Segment.toSeg` 的起笔方向与真实首尾端价。
2. 净价格方向与有向端点：`Seg.priceDir?` 在严格保序嵌入下不变、在序对偶下翻转、在平端取 `none`；
   任意 `Seg P` 因内嵌段内界证书而无条件存在绑定自身真实端价的 `DirectedEndpoints`。
3. 任意合法塔的全层端价继承、全层有向端点与真实共端上载：对任意块规则 `r`、任意线序载体 `P`、
   任意有限交替基底 `base` 与任意合法塔 `t : LevelTower r .firstSegment base`，全部已实现层
   （含顶层）的每段入口价等于对应底层块首段入口价、出口价等于末段出口价，且均满足改写后的
   `DirectedEndpoints`；真实端点的共端以基底真实共端为前提。
4. 全层 `DivFrame` 构帧存在性：在无间断历史绑定 `HistoryBoundContig h base.items` 下，
   任意合法塔的每一层与塔顶均可构造绑定同一历史与该层段表的 `DivFrame`。
   限定：构出帧不等于接通背驰信号；帧用的是指定段表，不保证用的是该层的规范切点或完成块账本。
5. 改动前后不变量：在仅变动 `entry`/`exit` 而保持 `(dir, range)` 相同的任意两基底上，
   成核判定、`Center.zZone` 教义外缘、三条现行块规则（任意参数九段、无上限、同级别）的
   评分与确认、合法塔 `ValidDecomp`、局部规范性 `IsLocalCanonical` 与规范塔切点表完全相同。
-/

@[expose] public section

namespace Chan.Proofs.RealEndpoints

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Dynamics
open Chan.Proofs.CanonicalTower
open DivGeometry

universe u

section ParseExact

variable {P : Type _} [LinearOrder P]

private theorem ofPens {i : Nat} {r : Option SegTermKind} {l : List (Pen P)} {s : Segment P}
    (h : segmentOfPens i r l = some s) :
    l = s.a :: s.b :: s.c :: s.more ∧ s.endedBy = r := by
  unfold segmentOfPens at h
  split at h
  · split at h <;> simp_all
    subst s
    simp
  · contradiction

private theorem ofBreak {cfg : SegRuleConfig} {d : Dir} {b a : List (Pen P)} {k : SegTermKind}
    (h : segmentBreak cfg d b a = some k) : ∃ f rest, a = f :: rest ∧ f.dir ≠ d := by
  cases ha : a with
  | nil => simp [segmentBreak, ha] at h
  | cons f rest =>
    refine ⟨f, rest, rfl, ?_⟩
    cases rest with
    | nil => simp [segmentBreak, ha] at h
    | cons s rest2 =>
      cases rest2 with
      | nil => simp [segmentBreak, ha] at h
      | cons t rest3 =>
        intro he
        unfold segmentBreak at h
        rw [ha] at h
        cases hlast : (stdFeatureSeq d (featureSeq d b)).getLast? with
        | none => simp [hlast] at h
        | some l => simp [hlast, he] at h

private theorem found {α β : Type _} {l : List α} {f : α → Option β} {b : β}
    (h : l.findSome? f = some b) : ∃ a, f a = some b := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    change (match f a with | some v => some v | none => _) = some b at h
    cases e : f a with
    | some v => exact ⟨a, by simpa [e] using h⟩
    | none => exact ih (by simpa [e] using h)

private theorem next_spec {cfg : SegRuleConfig} {i : Nat} {l : List (Pen P)} {s : Segment P}
    (h : nextSegment cfg i l = some s) :
    l.head? = some s.a ∧ (s.endedBy.isSome = true →
      ∃ f rest, l.drop (3 + s.more.length) = f :: rest ∧ f.dir ≠ s.a.dir) := by
  cases l with
  | nil => simp [nextSegment] at h
  | cons p ps =>
    unfold nextSegment at h
    dsimp only at h
    generalize e : List.findSome? _ _ = ans at h
    cases ans with
    | none =>
      simp only [Option.orElse_none] at h
      obtain ⟨n, hn⟩ := found h
      obtain ⟨hc, hr⟩ := ofPens hn
      have hp : p = s.a := by
        cases n with
        | zero => simp at hc
        | succ n => simpa using (congrArg List.head? hc)
      exact ⟨by simp [hp], by simp [hr]⟩
    | some y =>
      change some y = some s at h
      cases h
      obtain ⟨n, hn⟩ := found e
      split at hn
      · contradiction
      · split at hn
        · contradiction
        · rename_i k hk
          obtain ⟨hc, _⟩ := ofPens hn
          obtain ⟨f, rest, hd, hne⟩ := ofBreak hk
          have hpos : p = s.a := by
            cases n with
            | zero => simp at hc
            | succ n => simpa using congrArg List.head? hc
          refine ⟨by simp [hpos], fun _ => ⟨f, rest, ?_, hpos ▸ hne⟩⟩
          have hlen := congrArg List.length hc
          simp at hlen
          have hlt : n < (p :: ps).length := by
            by_contra! hge
            rw [List.drop_eq_nil_iff.mpr hge] at hd
            contradiction
          have : n = 3 + s.more.length := by
            simp at hlt
            omega
          simpa [this] using hd

private theorem walk_ok (cfg : SegRuleConfig) (i : Nat) (l : List (Pen P)) (n : Nat) :
    (segmentTrace.walk cfg i l n).IsChain (fun s t => s.a.dir ≠ t.a.dir) ∧
    ∀ s ∈ (segmentTrace.walk cfg i l n).head?, l.head? = some s.a := by
  induction n generalizing i l with
  | zero => simp [segmentTrace.walk]
  | succ n ih =>
    cases hn : nextSegment cfg i l with
    | none => simp [segmentTrace.walk, hn]
    | some s =>
      obtain ⟨hs, hd⟩ := next_spec hn
      by_cases h : s.endedBy.isSome = true
      · simp only [segmentTrace.walk, hn, h, ↓reduceIte]
        refine ⟨?_, by simpa using hs⟩
        obtain ⟨f, rest, hl, hne⟩ := hd h
        let u := segmentTrace.walk cfg (i + (3 + s.more.length)) (l.drop (3 + s.more.length)) n
        have ht := ih (i + (3 + s.more.length)) (l.drop (3 + s.more.length))
        change u.IsChain _ ∧ (∀ t ∈ u.head?, _) at ht
        change (s :: u).IsChain _
        cases he : u with
        | nil => simp
        | cons t ts =>
          rw [List.isChain_cons_cons]
          rw [he] at ht
          have hh := ht.2 t (by simp)
          rw [hl] at hh
          have hft : f = t.a := by simpa using hh
          exact ⟨fun h' => hne (hft ▸ h'.symm), ht.1⟩
      · simp [segmentTrace.walk, hn, h, hs]

private theorem go_ok (xs : List (Seg P)) (d : Dir)
    (ha : xs.IsChain (fun a b => a.dir ≠ b.dir))
    (hh : ∀ a ∈ xs.head?, a.dir = d) :
    (parseSegments.go d xs).val.items = xs := by
  induction xs generalizing d with
  | nil => rfl
  | cons a rest ih =>
    have had := hh a (by simp)
    have hn : ∀ b ∈ rest.head?, b.dir = d.flip := by
      cases rest with
      | nil => simp
      | cons b bs =>
        simp only [List.head?_cons, Option.mem_some_iff]
        have hne := (List.isChain_cons_cons.mp ha).1
        rw [had] at hne
        cases hd : d <;> cases hb : b.dir <;> simp_all [Dir.flip]
    have tail := ih d.flip ha.tail hn
    change { a with dir := d } :: (parseSegments.go d.flip rest).val.items = a :: rest
    rw [tail]
    cases a
    dsimp only at had
    subst had
    rfl

/-- 公开入口 `parseSegments` 精确透传 `segmentTrace.map Segment.toSeg`，不篡改任何段的起笔方向或真实端价。 -/
theorem parse_records_exact (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat) :
    (parseSegments cfg pens start).items = (segmentTrace cfg pens start).map Segment.toSeg := by
  have ht := (walk_ok cfg start (pens.drop start) (pens.drop start).length).1
  change (segmentTrace cfg pens start).IsChain _ at ht
  have ha : ((segmentTrace cfg pens start).map Segment.toSeg).IsChain (fun a b => a.dir ≠ b.dir) :=
    List.isChain_map_of_isChain Segment.toSeg (fun _ _ h => h) ht
  unfold parseSegments
  cases he : (segmentTrace cfg pens start).map Segment.toSeg with
  | nil => rfl
  | cons s ss =>
    rw [he] at ha
    exact go_ok _ _ ha (by simp)

end ParseExact

section PriceDirAndDirectedEndpoints

variable {P Q : Type u} [LinearOrder P] [LinearOrder Q]

/-- `Seg.priceDir? = none` 当且仅当该段为平端（`s.entry = s.exit`）。 -/
theorem priceDir?_eq_none_iff (s : Seg P) : s.priceDir? = none ↔ s.entry = s.exit := by
  unfold Seg.priceDir?
  by_cases h1 : s.entry < s.exit
  · simp [h1, ne_of_lt h1]
  · by_cases h2 : s.exit < s.entry
    · simp [h1, h2, ne_of_gt h2]
    · have he : s.entry = s.exit := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      simp [he]

/-- 严格保序换价保持净价格方向 `Seg.priceDir?` 不变。 -/
theorem priceDir?_mapEmb (f : OrderEmb P Q) (s : Seg P) :
    (s.mapEmb f).priceDir? = s.priceDir? := by
  have hlt : ∀ a b : P, f.apply a < f.apply b ↔ a < b := fun a b => by
    simp only [lt_iff_le_not_ge, f.le_iff]
  unfold Seg.priceDir?
  simp only [Seg.mapEmb, hlt]

/-- 序对偶精确翻转净价格方向（升变降、降变升、平端保持 `none`）。 -/
theorem priceDir?_dualSeg (s : Seg P) :
    (dualSeg s).priceDir? = s.priceDir?.map Dir.flip := by
  unfold Seg.priceDir?
  by_cases h1 : s.entry < s.exit
  · have h2 : ¬ s.exit < s.entry := not_lt_of_gt h1
    have hd1 : ¬ (OrderDual.toDual s.entry < OrderDual.toDual s.exit) := by
      simpa [OrderDual.toDual_lt_toDual] using h2
    have hd2 : OrderDual.toDual s.exit < OrderDual.toDual s.entry :=
      OrderDual.toDual_lt_toDual.mpr h1
    simp [dualSeg, h1, hd1, hd2, Dir.flip]
  · by_cases h2 : s.exit < s.entry
    · have hd1 : OrderDual.toDual s.entry < OrderDual.toDual s.exit :=
        OrderDual.toDual_lt_toDual.mpr h2
      simp [dualSeg, h1, h2, hd1, Dir.flip]
    · have hd1 : ¬ (OrderDual.toDual s.entry < OrderDual.toDual s.exit) := by
        simpa [OrderDual.toDual_lt_toDual] using h2
      have hd2 : ¬ (OrderDual.toDual s.exit < OrderDual.toDual s.entry) := by
        simpa [OrderDual.toDual_lt_toDual] using h1
      simp [dualSeg, h1, h2, hd1, hd2]

/-- 任意 `Seg P` 均可无条件构造绑定自身真实端价的 `DirectedEndpoints` 证书。 -/
def segDirectedEndpoints (s : Seg P) : DirectedEndpoints s :=
  ⟨s.entry, s.exit, s.entryInside, s.exitInside, ⟨rfl, rfl⟩, by
    unfold Seg.priceDir?
    by_cases h1 : s.entry < s.exit
    · simp [h1, le_of_lt h1]
    · by_cases h2 : s.exit < s.entry
      · simp [h1, h2, le_of_lt h2]
      · have he : s.entry = s.exit := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        simp [he]⟩

end PriceDirAndDirectedEndpoints

section TowerAllStagesEndpoints

variable {P : Type u} [LinearOrder P]

private theorem extract_getElem_eq {α : Type _} (xs : List α) {i j k : Nat}
    (hk : k < (xs.extract i j).length) :
    (xs.extract i j)[k] = xs[i + k]'(by simp [List.extract] at hk; omega) := by
  simp [List.extract]

private theorem extract_head_last {α : Type _} (xs : List α) {i j : Nat}
    (hij : i < j) (hj : j ≤ xs.length) :
    ∃ (a : α) (tail : List α),
      xs.extract i j = a :: tail ∧
      a = xs[i]'(by omega) ∧
      (a :: tail).getLast (List.cons_ne_nil a tail) = xs[j - 1]'(by omega) := by
  have hlen : (xs.extract i j).length = j - i := by simp [List.extract]; omega
  cases hx : xs.extract i j with
  | nil => rw [hx] at hlen; simp at hlen; omega
  | cons a tail =>
    refine ⟨a, tail, rfl, ?_, ?_⟩
    · have h0 : (xs.extract i j)[0]'(by omega) = xs[i + 0]'(by omega) :=
        extract_getElem_eq xs (by omega)
      simp only [hx, List.getElem_cons_zero, Nat.add_zero] at h0
      exact h0
    · have hlast_idx : (a :: tail).length - 1 < (a :: tail).length := by simp
      have hl : (a :: tail).getLast (List.cons_ne_nil a tail) =
          (a :: tail)[(a :: tail).length - 1]'hlast_idx := List.getLast_eq_getElem _
      rw [hl]
      have hlen' : (a :: tail).length = j - i := by rw [← hx]; exact hlen
      have hget : (xs.extract i j)[j - i - 1]'(by omega) = xs[i + (j - i - 1)]'(by omega) :=
        extract_getElem_eq xs (by omega)
      have hidx : (a :: tail).length - 1 = j - i - 1 := by omega
      have hsum : i + (j - i - 1) = j - 1 := by omega
      simp only [hx] at hget
      have hget2 : (a :: tail)[(a :: tail).length - 1]'hlast_idx =
          (a :: tail)[j - i - 1]'(by omega) := by
        congr 1
      rw [hget2, hget]
      congr 1

/-- 单块粗化保留首段起笔方向、首段入口价与末段出口价。 -/
theorem coarsen_first_endpoints {xs : List (Seg P)} {i j : Nat} {u : Seg P}
    (hc : BlockRule.coarsen xs i j .firstSegment = some u) :
    ∃ (hi : i < xs.length) (hj1 : j - 1 < xs.length),
      i < j ∧ j ≤ xs.length ∧
      u.entry = (xs[i]'hi).entry ∧
      u.exit = (xs[j - 1]'hj1).exit ∧
      u.dir = CoarseDirPolicy.firstSegment.dirOf (xs[i]'hi) := by
  unfold BlockRule.coarsen at hc
  split at hc
  · rename_i hcond
    obtain ⟨hij, hj⟩ := hcond
    obtain ⟨a, tail, hx, ha, hz⟩ := extract_head_last xs hij hj
    rw [hx] at hc
    simp only [Option.some.injEq] at hc
    subst u
    refine ⟨by omega, by omega, hij, hj, ?_, ?_, ?_⟩
    · simp [ha]
    · simp [hz]
    · dsimp only
      rw [ha]
  · contradiction

/-- 某层段表的每段首尾端价均严格对齐对应底层块首段入口价与末段出口价。 -/
def StageEndpointsAligned (base : AltSeq P) (st : Stage P) : Prop :=
  ∃ hlen : st.raw.length = st.items.length + 1,
    st.raw.Pairwise (· < ·) ∧
    (∀ r ∈ st.raw, r ≤ base.items.length) ∧
    ∀ (k : Nat) (hk : k < st.items.length),
      let r0 := st.raw[k]'(by omega)
      let r1 := st.raw[k + 1]'(by omega)
      ∃ (h0 : r0 < base.items.length) (h1 : r1 - 1 < base.items.length),
        r0 < r1 ∧
        st.items[k].entry = (base.items[r0]'h0).entry ∧
        st.items[k].exit = (base.items[r1 - 1]'h1).exit

/-- 真实端点相邻共端：每一对相邻段满足前段出口价等于后段入口价。 -/
def TrueJoined (xs : List (Seg P)) : Prop :=
  xs.IsChain (fun a b => a.exit = b.entry)

private theorem stage_bottom_aligned (base : AltSeq P) :
    StageEndpointsAligned base (Stage.bottom base) := by
  refine ⟨by simp [Stage.bottom], by simp [Stage.bottom, List.pairwise_lt_range], ?_, ?_⟩
  · intro r hr
    simp only [Stage.bottom, List.mem_range] at hr
    omega
  · intro k hk
    have hk' : k < base.items.length := hk
    refine ⟨by simp [Stage.bottom]; exact hk', by simp [Stage.bottom]; exact hk',
      by simp [Stage.bottom], ?_, ?_⟩
    · simp [Stage.bottom]
    · simp [Stage.bottom]

private theorem zip_getElem_aux {α : Type _} (l : List α) {k : Nat}
    (hk : k + 1 < l.length) :
    (l.zip l.tail)[k]'(by simp; omega) = (l[k]'(by omega), l[k + 1]'hk) := by
  simp [List.getElem_zip, List.getElem_tail]

private theorem mapM_coarsen_spec {xs ys : List (Seg P)} {pairs : List (Nat × Nat)}
    (hm : pairs.mapM (fun p => BlockRule.coarsen xs p.1 p.2 .firstSegment) = some ys) :
    ∃ hlen : ys.length = pairs.length,
      ∀ (k : Nat) (hk : k < pairs.length),
        BlockRule.coarsen xs pairs[k].1 pairs[k].2 .firstSegment = some (ys[k]'(by omega)) := by
  induction pairs generalizing ys with
  | nil =>
    simp at hm
    subst ys
    exact ⟨rfl, fun k hk => by simp at hk⟩
  | cons p ps ih =>
    simp only [List.mapM_cons, bind, Option.bind] at hm
    cases hc : BlockRule.coarsen xs p.1 p.2 .firstSegment with
    | none => simp [hc] at hm
    | some u =>
      rw [hc] at hm
      cases hrest : ps.mapM (fun q => BlockRule.coarsen xs q.1 q.2 .firstSegment) with
      | none => simp [hrest] at hm
      | some us =>
        rw [hrest] at hm
        simp only [pure, Option.some.injEq] at hm
        subst ys
        obtain ⟨hlen, hget⟩ := ih hrest
        refine ⟨by simp [hlen], ?_⟩
        intro k hk
        cases k with
        | zero => exact hc
        | succ k' => exact hget k' (by simp at hk; omega)

private theorem map_idxOf_getElem {raw marks : List Nat}
    (hsub : ∀ m ∈ marks, m ∈ raw) {k : Nat} (hk : k < marks.length) :
    raw[(marks.map raw.idxOf)[k]'(by simp; exact hk)]'(by
      simp only [List.getElem_map]
      exact List.idxOf_lt_length_of_mem (hsub _ (List.getElem_mem hk))) = marks[k] := by
  simp only [List.getElem_map]
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (hsub _ (List.getElem_mem hk)))

private theorem pairwise_strict_of_idxOf_chain {raw marks : List Nat}
    (hp : raw.Pairwise (· < ·)) (hsub : ∀ m ∈ marks, m ∈ raw)
    (hch : (marks.map raw.idxOf).IsChain (· < ·)) :
    marks.Pairwise (· < ·) := by
  have hp_idx : (marks.map raw.idxOf).Pairwise (· < ·) :=
    List.isChain_iff_pairwise.mp hch
  rw [List.pairwise_iff_getElem] at hp_idx ⊢
  intro i j hi hj hij
  have hlt : raw.idxOf marks[i] < raw.idxOf marks[j] := by
    have h := hp_idx i j (by simp; exact hi) (by simp; exact hj) hij
    rw [List.getElem_map, List.getElem_map] at h
    exact h
  have hi_raw := map_idxOf_getElem hsub hi
  have hj_raw := map_idxOf_getElem hsub hj
  simp only [List.getElem_map] at hi_raw hj_raw
  rw [← hi_raw, ← hj_raw]
  exact (List.pairwise_iff_getElem.mp hp) _ _
    (List.idxOf_lt_length_of_mem (hsub _ (List.getElem_mem hi)))
    (List.idxOf_lt_length_of_mem (hsub _ (List.getElem_mem hj)))
    hlt

/-- 单层粗化升级保持端价与底层块首尾对齐。 -/
theorem stage_ascend_aligned {base : AltSeq P} {st up : Stage P} {marks localCuts : List Nat}
    (hal : StageEndpointsAligned base st)
    (hasc : st.ascend .firstSegment marks = some (localCuts, up)) :
    StageEndpointsAligned base up := by
  obtain ⟨hst_len, hst_pw, hst_bnd, hst_al⟩ := hal
  unfold Stage.ascend at hasc
  split at hasc
  · contradiction
  · rename_i hok
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, not_lt,
      Bool.not_eq_false] at hok
    have hsub : ∀ m ∈ marks, m ∈ st.raw := fun m hm => by
      simpa using List.all_eq_true.mp hok.2 m hm
    simp only [bind, Option.bind] at hasc
    set lc := marks.map (fun j => st.raw.idxOf j)
    cases hm : (lc.zip lc.tail).mapM (fun p => BlockRule.coarsen st.items p.1 p.2 .firstSegment) with
    | none => simp [hm] at hasc
    | some ys =>
      rw [hm] at hasc
      simp only [Option.some.injEq, Prod.mk.injEq] at hasc
      obtain ⟨hlc, hup⟩ := hasc
      subst up
      subst localCuts
      obtain ⟨hylen, hyget⟩ := mapM_coarsen_spec hm
      have hlc_len : lc.length = marks.length := List.length_map _
      have hpair_len : (lc.zip lc.tail).length = marks.length - 1 := by
        simp [List.length_zip, List.length_tail, hlc_len]
      have hmarks_len : marks.length = ys.length + 1 := by omega
      have hch : lc.IsChain (· < ·) := by
        rw [List.isChain_iff_getElem]
        intro k hk
        have hkp : k < (lc.zip lc.tail).length := by omega
        have hck := hyget k hkp
        rw [zip_getElem_aux lc hk] at hck
        exact (coarsen_first_endpoints hck).2.2.1
      have hmarks_pw : marks.Pairwise (· < ·) :=
        pairwise_strict_of_idxOf_chain hst_pw hsub hch
      refine ⟨hmarks_len, hmarks_pw, fun r hr => hst_bnd r (hsub r hr), ?_⟩
      intro k hk
      change k < ys.length at hk
      have hkp : k < (lc.zip lc.tail).length := by omega
      have hck := hyget k hkp
      have hpair_k : (lc.zip lc.tail)[k]'hkp = (lc[k]'(by omega), lc[k + 1]'(by omega)) :=
        zip_getElem_aux lc (by omega)
      rw [hpair_k] at hck
      obtain ⟨hi_st, hj1_st, hij, hj_st, hent, hext, _⟩ := coarsen_first_endpoints hck
      set i0 := lc[k]'(by omega)
      set j0 := lc[k + 1]'(by omega)
      have hraw_i0 : st.raw[i0]'(by omega) = marks[k]'(by omega) :=
        map_idxOf_getElem hsub (by omega)
      have hraw_j0 : st.raw[j0]'(by omega) = marks[k + 1]'(by omega) :=
        map_idxOf_getElem hsub (by omega)
      obtain ⟨hb0, _, _, hst_en, _⟩ := hst_al i0 hi_st
      obtain ⟨_, hb1, _, _, hst_ex⟩ := hst_al (j0 - 1) hj1_st
      have hj1_succ : j0 - 1 + 1 = j0 := by omega
      have hr1_eq : st.raw[j0 - 1 + 1]'(by omega) = marks[k + 1]'(by omega) := by
        simpa [hj1_succ] using hraw_j0
      have hlt_marks : marks[k]'(by omega) < marks[k + 1]'(by omega) :=
        (List.pairwise_iff_getElem.mp hmarks_pw) k (k + 1) (by omega) (by omega) (by omega)
      refine ⟨hraw_i0 ▸ hb0, hr1_eq ▸ hb1, hlt_marks, ?_, ?_⟩
      · rw [hent, hst_en]
        congr 1
        simp [hraw_i0]
      · rw [hext, hst_ex]
        congr 1
        simp [hr1_eq]

private theorem realize_aligned {base : AltSeq P} {st top : Stage P} {cuts : List (List Nat)}
    {levels : List (Stage P × List Nat)}
    (hal : StageEndpointsAligned base st)
    (hreal : realize .firstSegment st cuts = some (levels, top)) :
    (∀ entry ∈ levels, StageEndpointsAligned base entry.1) ∧ StageEndpointsAligned base top := by
  induction cuts generalizing st levels with
  | nil =>
    simp [realize] at hreal
    obtain ⟨rfl, rfl⟩ := hreal
    exact ⟨by simp, hal⟩
  | cons row rows ih =>
    simp only [realize, bind, Option.bind] at hreal
    cases ha : st.ascend .firstSegment row with
    | none => simp [ha] at hreal
    | some p =>
      obtain ⟨lc, up⟩ := p
      simp only [ha] at hreal
      cases hr : realize .firstSegment up rows with
      | none => simp [hr] at hreal
      | some q =>
        obtain ⟨more, last⟩ := q
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at hreal
        obtain ⟨rfl, rfl⟩ := hreal
        have hup := stage_ascend_aligned hal ha
        obtain ⟨hmore, htop⟩ := ih hup hr
        refine ⟨?_, htop⟩
        intro entry hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hm
        · exact hal
        · exact hmore entry hm

/-- 任意合法塔的全部已实现层（含顶层）均保持真实端价与底层块首尾对齐。
真实端点的共端以基底真实共端为前提。 -/
theorem tower_allStages_base_endpoints {r : BlockRule.{u}} {base : AltSeq P}
    (t : LevelTower r .firstSegment base) {levels : List (Stage P × List Nat)} {top : Stage P}
    (hs : t.stages? = some (levels, top)) :
    ∀ st ∈ levels.map Prod.fst ++ [top], StageEndpointsAligned base st := by
  obtain ⟨hlev, htop⟩ := realize_aligned (stage_bottom_aligned base) hs
  intro st hmem
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hmem
  rcases hmem with ⟨entry, hentry, rfl⟩ | rfl
  · exact hlev entry hentry
  · exact htop

/-- 任意合法塔的全部已实现层（含顶层）的每一段都满足改写后的 `DirectedEndpoints` 条件，
且其端价精确等于对应底层块首段入口价与末段出口价。 -/
theorem tower_allStages_directedEndpoints {r : BlockRule.{u}} {base : AltSeq P}
    (t : LevelTower r .firstSegment base) {levels : List (Stage P × List Nat)} {top : Stage P}
    (hs : t.stages? = some (levels, top)) :
    ∀ st ∈ levels.map Prod.fst ++ [top],
      ∃ hlen : st.raw.length = st.items.length + 1,
        ∀ (k : Nat) (hk : k < st.items.length),
          let s := st.items[k]'hk
          let r0 := st.raw[k]'(by omega)
          let r1 := st.raw[k + 1]'(by omega)
          ∃ (h0 : r0 < base.items.length) (h1 : r1 - 1 < base.items.length)
            (p : DirectedEndpoints s),
            p.entry = (base.items[r0]'h0).entry ∧
            p.exit = (base.items[r1 - 1]'h1).exit := by
  intro st hmem
  obtain ⟨hlen, _, _, hal⟩ := tower_allStages_base_endpoints t hs st hmem
  refine ⟨hlen, ?_⟩
  intro k hk
  obtain ⟨h0, h1, _, hen, hex⟩ := hal k hk
  refine ⟨h0, h1, segDirectedEndpoints (st.items[k]'hk), ?_, ?_⟩
  · exact hen
  · exact hex

/-- 真实端点的共端以基底真实共端为前提：若基底段列满足 `TrueJoined base.items`，
则任意合法塔全部已实现层（含顶层）均满足 `TrueJoined st.items`。 -/
theorem tower_allStages_trueJoined {r : BlockRule.{u}} {base : AltSeq P}
    (htj : TrueJoined base.items)
    (t : LevelTower r .firstSegment base) {levels : List (Stage P × List Nat)} {top : Stage P}
    (hs : t.stages? = some (levels, top)) :
    ∀ st ∈ levels.map Prod.fst ++ [top], TrueJoined st.items := by
  intro st hmem
  obtain ⟨hlen, hpw, _, hal⟩ := tower_allStages_base_endpoints t hs st hmem
  unfold TrueJoined
  rw [List.isChain_iff_getElem]
  intro k hk
  obtain ⟨_, h1, hlt0, _, hex0⟩ := hal k (by omega)
  obtain ⟨h0', _, _, hen1, _⟩ := hal (k + 1) hk
  rw [hex0, hen1]
  have hpos : 0 < st.raw[k + 1]'(by omega) := by omega
  have hchain := List.isChain_iff_getElem.mp htj (st.raw[k + 1]'(by omega) - 1) (by omega)
  simpa [show st.raw[k + 1]'(by omega) - 1 + 1 = st.raw[k + 1]'(by omega) by omega] using hchain

end TowerAllStagesEndpoints

section HistoryBoundAndDivFrame

/-- 指定段表 `xs` 可以绑定到历史 `h` 上的 `DivFrame r d h` 的精确充要条件。
限定：构出帧不等于接通背驰信号；帧用的是指定段表，不保证用的是该层的规范切点或完成块账本。 -/
theorem frame_iff (r : BlockRule.{0}) (d : Nat) (h : List ℚ) (xs : List (Seg ℚ)) :
    (∃ f : DivFrame r d h, f.stage.steps = xs) ↔
    xs.Pairwise (fun a b => a.source.last ≤ b.source.first) ∧
    (∀ i : Fin xs.length, let s := xs[i.val]
      ∃ p : DirectedEndpoints s, s.source.last < h.length ∧
        bounds? h s.source = some (s.range.lo, s.range.hi) ∧
        h[s.source.first]? = some p.entry ∧ h[s.source.last]? = some p.exit) := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f.chronological, fun i => ⟨f.stage.ledger.price i, f.observed i⟩⟩
  · rintro ⟨ht, hp⟩
    classical
    let l : StageLedger r d xs [0] := {
      price := fun i => Classical.choose (hp i)
      validMarks := by simp
      legal := by simp
      completed := []
      aligned := by simp
      centers := []
      chronological := by simp
      actual := by simp
      respectsCuts := by simp
      accounts := by simp
      origin := 0
      originBounded := by omega
    }
    let de : Decomposition ℚ := ⟨d, r, xs, [0], l, fun i => xs[i]?.map Seg.dir, by simp⟩
    exact ⟨⟨de, rfl, rfl, fun i => Classical.choose_spec (hp i), ht, none, by simp⟩, rfl⟩

/-- 无间断历史绑定：段表按来源时序排列、相邻段来源跨度不漏原始采样点，
且每段的闭跨度极值与首尾采样价分别等于该段的 `range`、`entry`、`exit`。 -/
def HistoryBoundContig (h : List ℚ) (xs : List (Seg ℚ)) : Prop :=
  xs.Pairwise (fun a b => a.source.last ≤ b.source.first) ∧
  xs.IsChain (fun a b => b.source.first ≤ a.source.last + 1) ∧
  ∀ s ∈ xs,
    s.source.last < h.length ∧
    bounds? h s.source = some (s.range.lo, s.range.hi) ∧
    h[s.source.first]? = some s.entry ∧
    h[s.source.last]? = some s.exit

private theorem samples_nonempty {h : List ℚ} {w : Span} (hl : w.last < h.length) :
    samples h w ≠ [] := by
  intro hem
  have hlen : (samples h w).length = w.last + 1 - w.first := by
    simp [samples, List.extract]
    have := w.ordered
    omega
  rw [hem] at hlen
  have := w.ordered
  simp at hlen
  omega

private theorem mem_samples_iff {h : List ℚ} {w : Span} (hl : w.last < h.length) (x : ℚ) :
    x ∈ samples h w ↔ ∃ k, w.first ≤ k ∧ k ≤ w.last ∧ h[k]? = some x := by
  have hord := w.ordered
  unfold samples
  constructor
  · intro hm
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hm
    have hidx' : idx < w.last + 1 - w.first := by simp [List.extract] at hidx; omega
    refine ⟨w.first + idx, by omega, by omega, ?_⟩
    have hlt : w.first + idx < h.length := by omega
    rw [List.getElem?_eq_getElem hlt]
    congr 1
    simpa [List.extract] using hget
  · rintro ⟨k, h1, h2, hk⟩
    have hlt : k < h.length := (List.getElem?_eq_some_iff.mp hk).1
    have hval : h[k]'hlt = x := (List.getElem?_eq_some_iff.mp hk).2
    have hidx : k - w.first < (h.extract w.first (w.last + 1)).length := by
      simp [List.extract]; omega
    have hget : (h.extract w.first (w.last + 1))[k - w.first]'hidx = h[k]'hlt := by
      simp [List.extract, show w.first + (k - w.first) = k by omega]
    rw [← hval, ← hget]
    exact List.getElem_mem hidx

/-- 闭跨度 `bounds? h w = some (lo, hi)` 等价于 `lo` 为采样最小值且 `hi` 为采样最大值。 -/
theorem bounds_eq_some_iff {h : List ℚ} {w : Span} {lo hi : ℚ} (hl : w.last < h.length) :
    bounds? h w = some (lo, hi) ↔
      (lo ∈ samples h w ∧ ∀ x ∈ samples h w, lo ≤ x) ∧
      (hi ∈ samples h w ∧ ∀ x ∈ samples h w, x ≤ hi) := by
  unfold bounds?
  have hnot : ¬ (w.last ≥ h.length) := by omega
  simp only [hnot, ↓reduceIte, bind, Option.bind, pure]
  cases hmn : (samples h w).min? with
  | none =>
    have hem := List.min?_eq_none_iff.mp hmn
    exact False.elim (samples_nonempty hl hem)
  | some m =>
    cases hmx : (samples h w).max? with
    | none =>
      have hem := List.max?_eq_none_iff.mp hmx
      exact False.elim (samples_nonempty hl hem)
    | some M =>
      have hm_spec := List.min?_eq_some_iff.mp hmn
      have hM_spec := List.max?_eq_some_iff.mp hmx
      simp only [Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨hm_spec, hM_spec⟩
      · rintro ⟨⟨hm_in, hm_le⟩, ⟨hM_in, hM_ge⟩⟩
        exact ⟨le_antisymm (hm_spec.2 lo hm_in) (hm_le m hm_spec.1),
               le_antisymm (hM_ge M hM_spec.1) (hM_spec.2 hi hM_in)⟩

private theorem bounds_join_contig {h : List ℚ} {w1 w2 : Span} {lo1 hi1 lo2 hi2 : ℚ}
    (h1l : w1.last < h.length) (h2l : w2.last < h.length)
    (hord : w1.last ≤ w2.first) (hcontig : w2.first ≤ w1.last + 1)
    (hb1 : bounds? h w1 = some (lo1, hi1)) (hb2 : bounds? h w2 = some (lo2, hi2)) :
    bounds? h (w1.join w2) = some (min lo1 lo2, max hi1 hi2) := by
  have hj_first : (w1.join w2).first = w1.first := by
    simp [Span.join]
    have := w1.ordered; have := w2.ordered; omega
  have hj_last : (w1.join w2).last = w2.last := by
    simp [Span.join]
    have := w1.ordered; have := w2.ordered; omega
  have hjl : (w1.join w2).last < h.length := hj_last ▸ h2l
  have hmem_union : ∀ x, x ∈ samples h (w1.join w2) ↔ x ∈ samples h w1 ∨ x ∈ samples h w2 := by
    intro x
    rw [mem_samples_iff hjl, mem_samples_iff h1l, mem_samples_iff h2l, hj_first, hj_last]
    constructor
    · rintro ⟨k, hk1, hk2, hxk⟩
      by_cases hle : k ≤ w1.last
      · exact Or.inl ⟨k, hk1, hle, hxk⟩
      · exact Or.inr ⟨k, by omega, hk2, hxk⟩
    · rintro (⟨k, hk1, hk2, hxk⟩ | ⟨k, hk1, hk2, hxk⟩)
      · have := w2.ordered; exact ⟨k, hk1, by omega, hxk⟩
      · have := w1.ordered; exact ⟨k, by omega, hk2, hxk⟩
  obtain ⟨⟨m1_in, m1_le⟩, ⟨M1_in, M1_ge⟩⟩ := (bounds_eq_some_iff h1l).mp hb1
  obtain ⟨⟨m2_in, m2_le⟩, ⟨M2_in, M2_ge⟩⟩ := (bounds_eq_some_iff h2l).mp hb2
  refine (bounds_eq_some_iff hjl).mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rcases min_choice lo1 lo2 with hmin | hmin <;> rw [hmin, hmem_union]
    · exact Or.inl m1_in
    · exact Or.inr m2_in
  · intro x hx
    rcases (hmem_union x).mp hx with h1 | h2
    · exact le_trans (min_le_left _ _) (m1_le x h1)
    · exact le_trans (min_le_right _ _) (m2_le x h2)
  · rcases max_choice hi1 hi2 with hmax | hmax <;> rw [hmax, hmem_union]
    · exact Or.inl M1_in
    · exact Or.inr M2_in
  · intro x hx
    rcases (hmem_union x).mp hx with h1 | h2
    · exact le_trans (M1_ge x h1) (le_max_left _ _)
    · exact le_trans (M2_ge x h2) (le_max_right _ _)

private theorem foldl_span_bounds {h : List ℚ} (a : Seg ℚ) (tail : List (Seg ℚ))
    (hpw : (a :: tail).Pairwise (fun x y => x.source.last ≤ y.source.first))
    (hch : (a :: tail).IsChain (fun x y => y.source.first ≤ x.source.last + 1))
    (hb : ∀ s ∈ a :: tail,
      s.source.last < h.length ∧
      bounds? h s.source = some (s.range.lo, s.range.hi)) :
    let sp := tail.foldl (fun source s => source.join s.source) a.source
    let hull := hullInterval a.range (tail.map Seg.range)
    let z := (a :: tail).getLast (List.cons_ne_nil a tail)
    sp.first = a.source.first ∧
    sp.last = z.source.last ∧
    sp.last < h.length ∧
    bounds? h sp = some (hull.lo, hull.hi) := by
  suffices ∀ (accSp : Span) (accBar : Bar ℚ) (prevLast : Span) (rest : List (Seg ℚ)),
      accSp.last = prevLast.last →
      accSp.last < h.length →
      bounds? h accSp = some (accBar.lo, accBar.hi) →
      (∀ s ∈ rest, prevLast.last ≤ s.source.first) →
      rest.Pairwise (fun x y => x.source.last ≤ y.source.first) →
      (∀ b bs, rest = b :: bs → b.source.first ≤ prevLast.last + 1) →
      rest.IsChain (fun x y => y.source.first ≤ x.source.last + 1) →
      (∀ s ∈ rest, s.source.last < h.length ∧ bounds? h s.source = some (s.range.lo, s.range.hi)) →
      let sp := rest.foldl (fun source s => source.join s.source) accSp
      let hull := hullInterval accBar (rest.map Seg.range)
      sp.first = accSp.first ∧
      sp.last = (match rest with | [] => prevLast.last | b :: bs => ((b :: bs).getLast (List.cons_ne_nil b bs)).source.last) ∧
      sp.last < h.length ∧
      bounds? h sp = some (hull.lo, hull.hi) by
    have ha := hb a List.mem_cons_self
    have hpw_c := List.pairwise_cons.mp hpw
    have hch_hd : ∀ b bs, tail = b :: bs → b.source.first ≤ a.source.last + 1 := by
      intro b bs ht; subst ht; exact (List.isChain_cons_cons.mp hch).1
    have hch_tl : tail.IsChain (fun x y => y.source.first ≤ x.source.last + 1) := by
      cases tail with
      | nil => exact .nil
      | cons b bs => exact (List.isChain_cons_cons.mp hch).2
    have hres := this a.source a.range a.source tail rfl ha.1 ha.2 hpw_c.1 hpw_c.2 hch_hd hch_tl
      (fun s hs => hb s (List.mem_cons_of_mem _ hs))
    cases tail with
    | nil => simpa using hres
    | cons b bs => simpa using hres
  intro accSp accBar prevLast rest
  induction rest generalizing accSp accBar prevLast with
  | nil =>
    intro hlast hal hba _ _ _ _ _
    exact ⟨rfl, hlast, hal, hba⟩
  | cons b bs ih =>
    intro hlast hal hba hle_rest hpw_rest hcont_b hch_rest hb_rest
    have hb0 := hb_rest b List.mem_cons_self
    have hord_ab : accSp.last ≤ b.source.first := hlast ▸ hle_rest b List.mem_cons_self
    have hcont_ab : b.source.first ≤ accSp.last + 1 := hlast ▸ hcont_b b bs rfl
    let nextSp := accSp.join b.source
    let nextBar : Bar ℚ := ⟨min accBar.lo b.range.lo, max accBar.hi b.range.hi,
      le_trans (min_le_left _ _) (le_trans accBar.ordered (le_max_left _ _))⟩
    have hn_first : nextSp.first = accSp.first := by
      simp [nextSp, Span.join]; have := accSp.ordered; have := b.source.ordered; omega
    have hn_last : nextSp.last = b.source.last := by
      simp [nextSp, Span.join]; have := accSp.ordered; have := b.source.ordered; omega
    have hn_bounds : bounds? h nextSp = some (nextBar.lo, nextBar.hi) :=
      bounds_join_contig hal hb0.1 hord_ab hcont_ab hba hb0.2
    have hpw_b := List.pairwise_cons.mp hpw_rest
    have hch_next_hd : ∀ c cs, bs = c :: cs → c.source.first ≤ b.source.last + 1 := by
      intro c cs hbs; subst hbs; exact (List.isChain_cons_cons.mp hch_rest).1
    have hch_next_tl : bs.IsChain (fun x y => y.source.first ≤ x.source.last + 1) := by
      cases bs with
      | nil => exact .nil
      | cons c cs => exact (List.isChain_cons_cons.mp hch_rest).2
    have hrec := ih nextSp nextBar b.source hn_last (hn_last ▸ hb0.1) hn_bounds
      hpw_b.1 hpw_b.2 hch_next_hd hch_next_tl (fun s hs => hb_rest s (List.mem_cons_of_mem _ hs))
    cases bs with
    | nil => simpa [nextSp, nextBar, hullInterval, hn_first] using hrec
    | cons c cs => simpa [nextSp, nextBar, hullInterval, hn_first] using hrec

private theorem pairwise_extract {α : Type _} {R : α → α → Prop} {xs : List α}
    (h : xs.Pairwise R) (i j : Nat) : (xs.extract i j).Pairwise R := by
  rw [List.extract_eq_take_drop]
  exact (h.drop (i := i)).take

private theorem isChain_extract {α : Type _} {R : α → α → Prop} {xs : List α}
    (h : xs.IsChain R) (i j : Nat) : (xs.extract i j).IsChain R := by
  rw [List.extract_eq_take_drop]
  exact (h.drop i).take (j - i)

private theorem mem_extract_imp {α : Type _} {xs : List α} {i j : Nat} {x : α}
    (hx : x ∈ xs.extract i j) : x ∈ xs := by
  rw [List.extract_eq_take_drop] at hx
  exact List.mem_of_mem_drop (List.mem_of_mem_take hx)

/-- 单块粗化在无间断历史绑定下精确保持闭跨度极值与首尾采样价。 -/
theorem coarsen_preserves_historyBound {h : List ℚ} {xs : List (Seg ℚ)} {i j : Nat} {u : Seg ℚ}
    (hb : HistoryBoundContig h xs)
    (hc : BlockRule.coarsen xs i j .firstSegment = some u) :
    ∃ (hi : i < xs.length) (hj1 : j - 1 < xs.length),
      u.source.first = (xs[i]'hi).source.first ∧
      u.source.last = (xs[j - 1]'hj1).source.last ∧
      u.source.last < h.length ∧
      bounds? h u.source = some (u.range.lo, u.range.hi) ∧
      h[u.source.first]? = some u.entry ∧
      h[u.source.last]? = some u.exit := by
  unfold BlockRule.coarsen at hc
  split at hc
  · rename_i hcond
    obtain ⟨hij, hj⟩ := hcond
    obtain ⟨a, tail, hx, ha, hz⟩ := extract_head_last xs hij hj
    rw [hx] at hc
    simp only [Option.some.injEq] at hc
    subst u
    have hpw_ex : (a :: tail).Pairwise (fun x y => x.source.last ≤ y.source.first) := by
      rw [← hx]; exact pairwise_extract hb.1 i j
    have hch_ex : (a :: tail).IsChain (fun x y => y.source.first ≤ x.source.last + 1) := by
      rw [← hx]; exact isChain_extract hb.2.1 i j
    have hb_ex : ∀ s ∈ a :: tail,
        s.source.last < h.length ∧ bounds? h s.source = some (s.range.lo, s.range.hi) := by
      intro s hs
      have hm : s ∈ xs := mem_extract_imp (hx ▸ hs)
      have hms := hb.2.2 s hm
      exact ⟨hms.1, hms.2.1⟩
    have hfold := foldl_span_bounds a tail hpw_ex hch_ex hb_ex
    have ha_mem : a ∈ xs := mem_extract_imp (by rw [hx]; exact List.mem_cons_self)
    have hz_mem : (a :: tail).getLast (List.cons_ne_nil a tail) ∈ xs :=
      mem_extract_imp (by rw [hx]; exact List.getLast_mem (List.cons_ne_nil a tail))
    have ha_info := hb.2.2 a ha_mem
    have hz_info := hb.2.2 _ hz_mem
    refine ⟨by omega, by omega, ?_, ?_, hfold.2.2.1, hfold.2.2.2, ?_, ?_⟩
    · simpa [ha] using hfold.1
    · simpa [hz] using hfold.2.1
    · simpa [hfold.1] using ha_info.2.2.1
    · simpa [hfold.2.1] using hz_info.2.2.2
  · contradiction

/-- 单层粗化升级保持无间断历史绑定 `HistoryBoundContig`。 -/
theorem stage_ascend_historyBoundContig {h : List ℚ} {st up : Stage ℚ} {marks localCuts : List Nat}
    (hb : HistoryBoundContig h st.items)
    (hasc : st.ascend .firstSegment marks = some (localCuts, up)) :
    HistoryBoundContig h up.items := by
  unfold Stage.ascend at hasc
  split at hasc
  · contradiction
  · rename_i hok
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, not_lt,
      Bool.not_eq_false] at hok
    simp only [bind, Option.bind] at hasc
    set lc := marks.map (fun j => st.raw.idxOf j)
    cases hm : (lc.zip lc.tail).mapM (fun p => BlockRule.coarsen st.items p.1 p.2 .firstSegment) with
    | none => simp [hm] at hasc
    | some ys =>
      rw [hm] at hasc
      simp only [Option.some.injEq, Prod.mk.injEq] at hasc
      obtain ⟨_, hup⟩ := hasc
      subst up
      obtain ⟨hylen, hyget⟩ := mapM_coarsen_spec hm
      have hlc_len : lc.length = marks.length := List.length_map _
      have hpair_len : (lc.zip lc.tail).length = lc.length - 1 := by
        simp [List.length_zip, List.length_tail]
      have hch : lc.IsChain (· < ·) := by
        rw [List.isChain_iff_getElem]
        intro k hk
        have hkp : k < (lc.zip lc.tail).length := by omega
        have hck := hyget k hkp
        rw [zip_getElem_aux lc hk] at hck
        exact (coarsen_first_endpoints hck).2.2.1
      have hlc_pw : lc.Pairwise (· < ·) := List.isChain_iff_pairwise.mp hch
      have hseg_spec : ∀ (k : Nat) (hk : k < ys.length),
          let i := lc[k]'(by omega)
          let j := lc[k + 1]'(by omega)
          ∃ (hi : i < st.items.length) (hj1 : j - 1 < st.items.length),
            i < j ∧ j ≤ st.items.length ∧
            ys[k].source.first = (st.items[i]'hi).source.first ∧
            ys[k].source.last = (st.items[j - 1]'hj1).source.last ∧
            ys[k].source.last < h.length ∧
            bounds? h ys[k].source = some (ys[k].range.lo, ys[k].range.hi) ∧
            h[ys[k].source.first]? = some ys[k].entry ∧
            h[ys[k].source.last]? = some ys[k].exit := by
        intro k hk
        have hkp : k < (lc.zip lc.tail).length := by omega
        have hck := hyget k hkp
        have hpair_k : (lc.zip lc.tail)[k]'hkp = (lc[k]'(by omega), lc[k + 1]'(by omega)) :=
          zip_getElem_aux lc (by omega)
        rw [hpair_k] at hck
        obtain ⟨hi, hj1, hf, hl, hlt, hbd, hen, hex⟩ := coarsen_preserves_historyBound hb hck
        obtain ⟨_, _, hij, hjle, _, _, _⟩ := coarsen_first_endpoints hck
        exact ⟨hi, hj1, hij, hjle, hf, hl, hlt, hbd, hen, hex⟩
      change HistoryBoundContig h ys
      refine ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_iff_getElem]
        intro p q hp hq hpq
        obtain ⟨_, hp_j1, _, _, _, hp_last, _, _, _, _⟩ := hseg_spec p hp
        obtain ⟨hq_i, _, _, _, hq_first, _, _, _, _, _⟩ := hseg_spec q hq
        rw [hp_last, hq_first]
        have hle_idx : lc[p + 1]'(by omega) - 1 < lc[q]'(by omega) := by
          by_cases heq : p + 1 = q
          · subst heq
            have hpos : 0 < lc[p + 1]'(by omega) := by
              have := (List.pairwise_iff_getElem.mp hlc_pw) p (p + 1) (by omega) (by omega) (by omega)
              omega
            omega
          · have hlt_pq : lc[p + 1]'(by omega) < lc[q]'(by omega) :=
              (List.pairwise_iff_getElem.mp hlc_pw) (p + 1) q (by omega) (by omega) (by omega)
            omega
        exact (List.pairwise_iff_getElem.mp hb.1) _ _ hp_j1 hq_i hle_idx
      · rw [List.isChain_iff_getElem]
        intro k hk
        obtain ⟨_, hk_j1, _, _, _, hk_last, _, _, _, _⟩ := hseg_spec k (by omega)
        obtain ⟨hk1_i, _, _, _, hk1_first, _, _, _, _, _⟩ := hseg_spec (k + 1) hk
        rw [hk_last, hk1_first]
        have hpos : 0 < lc[k + 1]'(by omega) := by
          have := (List.pairwise_iff_getElem.mp hlc_pw) k (k + 1) (by omega) (by omega) (by omega)
          omega
        have hch_st := List.isChain_iff_getElem.mp hb.2.1 (lc[k + 1]'(by omega) - 1) (by omega)
        simpa [show lc[k + 1]'(by omega) - 1 + 1 = lc[k + 1]'(by omega) by omega] using hch_st
      · intro s hs
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
        obtain ⟨_, _, _, _, _, _, hlt, hbd, hen, hex⟩ := hseg_spec k hk
        exact ⟨hlt, hbd, hen, hex⟩

private theorem realize_historyBoundContig {h : List ℚ} {st top : Stage ℚ} {cuts : List (List Nat)}
    {levels : List (Stage ℚ × List Nat)}
    (hb : HistoryBoundContig h st.items)
    (hreal : realize .firstSegment st cuts = some (levels, top)) :
    (∀ entry ∈ levels, HistoryBoundContig h entry.1.items) ∧ HistoryBoundContig h top.items := by
  induction cuts generalizing st levels with
  | nil =>
    simp [realize] at hreal
    obtain ⟨rfl, rfl⟩ := hreal
    exact ⟨by simp, hb⟩
  | cons row rows ih =>
    simp only [realize, bind, Option.bind] at hreal
    cases ha : st.ascend .firstSegment row with
    | none => simp [ha] at hreal
    | some p =>
      obtain ⟨lc, up⟩ := p
      simp only [ha] at hreal
      cases hr : realize .firstSegment up rows with
      | none => simp [hr] at hreal
      | some q =>
        obtain ⟨more, last⟩ := q
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at hreal
        obtain ⟨rfl, rfl⟩ := hreal
        have hup := stage_ascend_historyBoundContig hb ha
        obtain ⟨hmore, htop⟩ := ih hup hr
        refine ⟨?_, htop⟩
        intro entry hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hm
        · exact hb
        · exact hmore entry hm

/-- 满足无间断历史绑定的指定段表必存在绑定同一历史与段表的 `DivFrame`。
限定：构出帧不等于接通背驰信号；帧用的是指定段表，不保证用的是该层的规范切点或完成块账本。 -/
theorem divFrame_exists_of_historyBoundContig (r : BlockRule.{0}) (d : Nat)
    {h : List ℚ} {xs : List (Seg ℚ)} (hb : HistoryBoundContig h xs) :
    ∃ f : DivFrame r d h, f.stage.steps = xs := by
  refine (frame_iff r d h xs).mpr ⟨hb.1, fun i => ?_⟩
  have hi := hb.2.2 xs[i.val] (List.getElem_mem i.isLt)
  exact ⟨segDirectedEndpoints xs[i.val], hi.1, hi.2.1, hi.2.2.1, hi.2.2.2⟩

/-- 全层构帧定理：只要基底满足无间断历史绑定，对任意规则 `r` 与任意合法塔
`t : LevelTower r .firstSegment base`，全部已实现层（各中间层及塔顶）均存在绑定该层段表的 `DivFrame`。
限定：构出帧不等于接通背驰信号；帧用的是指定段表，不保证用的是该层的规范切点或完成块账本。 -/
theorem tower_allStages_divFrame_exists {r : BlockRule.{0}} {h : List ℚ} {base : AltSeq ℚ}
    (hb : HistoryBoundContig h base.items)
    (t : LevelTower r .firstSegment base) {levels : List (Stage ℚ × List Nat)} {top : Stage ℚ}
    (hs : t.stages? = some (levels, top)) :
    (∀ d, ∀ st marks, levels[d]? = some (st, marks) →
      ∃ f : DivFrame r d h, f.stage.steps = st.items) ∧
    (∃ f : DivFrame r levels.length h, f.stage.steps = top.items) := by
  obtain ⟨hlev, htop⟩ := realize_historyBoundContig hb hs
  refine ⟨?_, divFrame_exists_of_historyBoundContig r levels.length htop⟩
  intro d st marks hget
  have hmem : (st, marks) ∈ levels := List.mem_of_getElem? hget
  exact divFrame_exists_of_historyBoundContig r d (hlev (st, marks) hmem)

end HistoryBoundAndDivFrame

section InvariantsUnderRealEndpoints

variable {P : Type u} [LinearOrder P]

/-- 两条段列在 `(dir, range)` 上逐项相同（忽略 `source`、`entry`、`exit`）。 -/
def SameDirRange (xs ys : List (Seg P)) : Prop :=
  xs.map (fun s => (s.dir, s.range)) = ys.map (fun s => (s.dir, s.range))

/-- 两个中枢起点相同且覆盖段满足 `SameDirRange`。 -/
def SameCenterDR (z1 z2 : Center P) : Prop :=
  z1.start = z2.start ∧ SameDirRange z1.cover z2.cover

private theorem sameDirRange_length {xs ys : List (Seg P)} (h : SameDirRange xs ys) :
    xs.length = ys.length := by
  have := congrArg List.length h
  simpa using this

private theorem sameDirRange_getElem? {xs ys : List (Seg P)} (h : SameDirRange xs ys) (i : Nat) :
    xs[i]?.map (fun s => (s.dir, s.range)) = ys[i]?.map (fun s => (s.dir, s.range)) := by
  have := congrArg (fun l => l[i]?) h
  simpa [List.getElem?_map] using this

private theorem opt_rel_elim {α β : Type _} {R : α → α → Prop} {o1 o2 : Option α}
    (h : Option.Rel R o1 o2) (f1 f2 : Option α → β)
    (hn : f1 none = f2 none)
    (hs : ∀ a b, R a b → f1 (some a) = f2 (some b)) :
    f1 o1 = f2 o2 := by
  cases h with
  | none => exact hn
  | some hab => exact hs _ _ hab

private theorem opt_rel_isSome {α : Type _} {R : α → α → Prop} {o1 o2 : Option α}
    (h : Option.Rel R o1 o2) : o1.isSome = o2.isSome := by
  cases h <;> rfl

private theorem opt_rel_bind {α β : Type _} {R : α → α → Prop} {S : β → β → Prop}
    {o1 o2 : Option α} {f1 f2 : α → Option β}
    (h : Option.Rel R o1 o2) (hf : ∀ a b, R a b → Option.Rel S (f1 a) (f2 b)) :
    Option.Rel S (o1.bind f1) (o2.bind f2) := by
  cases h with
  | none => exact Option.Rel.none
  | some hab => exact hf _ _ hab

private theorem sameDirRange_getElem?_rel {xs ys : List (Seg P)} (h : SameDirRange xs ys) (i : Nat) :
    Option.Rel (fun a b => a.dir = b.dir ∧ a.range = b.range) xs[i]? ys[i]? := by
  have h' := sameDirRange_getElem? h i
  cases hx : xs[i]? with
  | none =>
    cases hy : ys[i]? with
    | none => exact Option.Rel.none
    | some _ => simp [hx, hy] at h'
  | some a =>
    cases hy : ys[i]? with
    | none => simp [hx, hy] at h'
    | some b =>
      simp [hx, hy] at h'
      exact Option.Rel.some h'

private theorem sameDirRange_take {xs ys : List (Seg P)} (h : SameDirRange xs ys) (n : Nat) :
    SameDirRange (xs.take n) (ys.take n) := by
  unfold SameDirRange at h ⊢
  rw [List.map_take, List.map_take, h]

private theorem sameDirRange_drop {xs ys : List (Seg P)} (h : SameDirRange xs ys) (n : Nat) :
    SameDirRange (xs.drop n) (ys.drop n) := by
  unfold SameDirRange at h ⊢
  rw [List.map_drop, List.map_drop, h]

private theorem sameDirRange_extract {xs ys : List (Seg P)} (h : SameDirRange xs ys) (i j : Nat) :
    SameDirRange (xs.extract i j) (ys.extract i j) := by
  rw [List.extract_eq_take_drop, List.extract_eq_take_drop]
  exact sameDirRange_take (sameDirRange_drop h i) (j - i)

private theorem sameDirRange_ranges {xs ys : List (Seg P)} (h : SameDirRange xs ys) :
    xs.map Seg.range = ys.map Seg.range := by
  have := congrArg (List.map Prod.snd) h
  simpa [List.map_map, Function.comp_def] using this

private theorem sameDirRange_cons_iff {a b : Seg P} {as bs : List (Seg P)} :
    SameDirRange (a :: as) (b :: bs) ↔ (a.dir = b.dir ∧ a.range = b.range) ∧ SameDirRange as bs := by
  simp [SameDirRange, Prod.mk.injEq]

/-- 成核判定 `Center.CanSeedCenter` 在 `SameDirRange` 下逐点不变。 -/
theorem canSeedCenter_eq_of_sameDirRange {xs ys : List (Seg P)} (h : SameDirRange xs ys) (i : Nat) :
    Center.CanSeedCenter xs i = Center.CanSeedCenter ys i := by
  unfold Center.CanSeedCenter
  refine opt_rel_elim (sameDirRange_getElem?_rel h i)
    (fun o => match o, xs[i+1]?, xs[i+2]? with | some a, some b, some c => decide ((Center.seedBounds a b c).1 ≤ (Center.seedBounds a b c).2) | _, _, _ => false)
    (fun o => match o, ys[i+1]?, ys[i+2]? with | some a, some b, some c => decide ((Center.seedBounds a b c).1 ≤ (Center.seedBounds a b c).2) | _, _, _ => false)
    rfl ?_
  intro a1 a2 ha
  refine opt_rel_elim (sameDirRange_getElem?_rel h (i + 1))
    (fun o => match some a1, o, xs[i+2]? with | some a, some b, some c => decide ((Center.seedBounds a b c).1 ≤ (Center.seedBounds a b c).2) | _, _, _ => false)
    (fun o => match some a2, o, ys[i+2]? with | some a, some b, some c => decide ((Center.seedBounds a b c).1 ≤ (Center.seedBounds a b c).2) | _, _, _ => false)
    rfl ?_
  intro b1 b2 hb
  refine opt_rel_elim (sameDirRange_getElem?_rel h (i + 2))
    (fun o => match some a1, some b1, o with | some a, some b, some c => decide ((Center.seedBounds a b c).1 ≤ (Center.seedBounds a b c).2) | _, _, _ => false)
    (fun o => match some a2, some b2, o with | some a, some b, some c => decide ((Center.seedBounds a b c).1 ≤ (Center.seedBounds a b c).2) | _, _, _ => false)
    rfl ?_
  intro c1 c2 hc
  simp [Center.seedBounds, ha.2, hb.2, hc.2]

private theorem extRun_eq_of_sameDirRange {xs ys : List (Seg P)} (h : SameDirRange xs ys) (start : Nat) :
    extRun xs start = extRun ys start := by
  unfold extRun
  have hd := sameDirRange_drop h start
  cases hx : xs.drop start with
  | nil =>
    cases hy : ys.drop start with
    | nil => rfl
    | cons _ _ => rw [hx, hy] at hd; simp [SameDirRange] at hd
  | cons a1 r1 =>
    cases hy : ys.drop start with
    | nil => rw [hx, hy] at hd; simp [SameDirRange] at hd
    | cons a2 r2 =>
      rw [hx, hy] at hd
      obtain ⟨⟨_, hr1⟩, hd1⟩ := sameDirRange_cons_iff.mp hd
      cases r1 with
      | nil =>
        cases r2 with
        | nil => rfl
        | cons _ _ => simp [SameDirRange] at hd1
      | cons b1 r1' =>
        cases r2 with
        | nil => simp [SameDirRange] at hd1
        | cons b2 r2' =>
          obtain ⟨⟨_, hr2⟩, hd2⟩ := sameDirRange_cons_iff.mp hd1
          cases r1' with
          | nil =>
            cases r2' with
            | nil => rfl
            | cons _ _ => simp [SameDirRange] at hd2
          | cons c1 t1 =>
            cases r2' with
            | nil => simp [SameDirRange] at hd2
            | cons c2 t2 =>
              obtain ⟨⟨_, hr3⟩, hdt⟩ := sameDirRange_cons_iff.mp hd2
              have hsb : Center.seedBounds a1 b1 c1 = Center.seedBounds a2 b2 c2 := by
                simp [Center.seedBounds, hr1, hr2, hr3]
              simp only [hsb]
              split
              · rename_i hle
                congr 1
                have htw : ∀ (l1 l2 : List (Seg P)), SameDirRange l1 l2 →
                    (l1.takeWhile (fun s => decide (overlaps ⟨_, _, hle⟩ s.range))).length =
                    (l2.takeWhile (fun s => decide (overlaps ⟨_, _, hle⟩ s.range))).length := by
                  intro l1 l2 hl
                  induction l1 generalizing l2 with
                  | nil =>
                    cases l2 with
                    | nil => rfl
                    | cons _ _ => simp [SameDirRange] at hl
                  | cons u1 us1 ih =>
                    cases l2 with
                    | nil => simp [SameDirRange] at hl
                    | cons u2 us2 =>
                      obtain ⟨⟨_, hru⟩, hus⟩ := sameDirRange_cons_iff.mp hl
                      simp only [List.takeWhile_cons, hru]
                      split
                      · simp only [List.length_cons, ih us2 hus]
                      · rfl
                exact htw t1 t2 hdt
              · rfl

private theorem sameCenterDR_props {z1 z2 : Center P} (h : SameCenterDR z1 z2) :
    z1.start = z2.start ∧ z1.stop = z2.stop ∧ z1.core = z2.core ∧
    z1.zone = z2.zone ∧ z1.zZone = z2.zZone := by
  have hcov0 : SameDirRange z1.cover z2.cover := h.2
  obtain ⟨hst, hcov⟩ := h
  have hlen : z1.cover.length = z2.cover.length := sameDirRange_length hcov
  have hstop : z1.stop = z2.stop := by simp [Center.stop, hst, hlen]
  unfold Center.cover at hcov
  obtain ⟨⟨hda, hra⟩, hcov1⟩ := sameDirRange_cons_iff.mp hcov
  obtain ⟨⟨_, hrb⟩, hcov2⟩ := sameDirRange_cons_iff.mp hcov1
  obtain ⟨⟨_, hrc⟩, hmore⟩ := sameDirRange_cons_iff.mp hcov2
  have hsb : Center.seedBounds z1.a z1.b z1.c = Center.seedBounds z2.a z2.b z2.c := by
    simp [Center.seedBounds, hra, hrb, hrc]
  have hcore : z1.core = z2.core := by
    cases hc1 : z1.core
    cases hc2 : z2.core
    simp only [Center.core, Bar.mk.injEq] at hc1 hc2
    simp only [Bar.mk.injEq]
    have h1 : (Center.seedBounds z1.a z1.b z1.c).1 = (Center.seedBounds z2.a z2.b z2.c).1 :=
      congrArg Prod.fst hsb
    have h2 : (Center.seedBounds z1.a z1.b z1.c).2 = (Center.seedBounds z2.a z2.b z2.c).2 :=
      congrArg Prod.snd hsb
    exact ⟨hc1.1.symm.trans (h1.trans hc2.1), hc1.2.symm.trans (h2.trans hc2.2)⟩
  have hinit : ∀ (c1 c2 : Bar P) (p1 : c1.contains c1) (p2 : c2.contains c2),
      c1 = c2 → (⟨c1, c1, p1⟩ : CoreHull P) = ⟨c2, c2, p2⟩ := by
    rintro c _ p1 p2 rfl
    rfl
  have hfold_eq : ∀ (l1 l2 : List (Seg P)) (acc : CoreHull P),
      SameDirRange l1 l2 →
      l1.foldl (fun x s => ⟨x.core,
        ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
          le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
        le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩) acc =
      l2.foldl (fun x s => ⟨x.core,
        ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
          le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
        le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩) acc := by
    intro l1 l2 acc hl
    induction l1 generalizing l2 acc with
    | nil =>
      cases l2 with
      | nil => rfl
      | cons _ _ => simp [SameDirRange] at hl
    | cons u1 us1 ih =>
      cases l2 with
      | nil => simp [SameDirRange] at hl
      | cons u2 us2 =>
        obtain ⟨⟨_, hru⟩, hus⟩ := sameDirRange_cons_iff.mp hl
        simp only [List.foldl_cons, hru]
        exact ih us2 _ hus
  have hzone : z1.zone = z2.zone := by
    unfold Center.zone
    rw [hinit z1.core z2.core _ _ hcore]
    exact hfold_eq z1.cover z2.cover _ hcov0
  have hzsegs : SameDirRange z1.zSegs z2.zSegs := by
    unfold Center.zSegs
    rw [hda]
    have hfilt : ∀ (l1 l2 : List (Seg P)) (d : Dir), SameDirRange l1 l2 →
        SameDirRange (l1.filter fun s => decide (s.dir = d)) (l2.filter fun s => decide (s.dir = d)) := by
      intro l1 l2 d hl
      induction l1 generalizing l2 with
      | nil =>
        cases l2 with
        | nil => rfl
        | cons _ _ => simp [SameDirRange] at hl
      | cons u1 us1 ih =>
        cases l2 with
        | nil => simp [SameDirRange] at hl
        | cons u2 us2 =>
          obtain ⟨⟨hdu, hru⟩, hus⟩ := sameDirRange_cons_iff.mp hl
          simp only [List.filter_cons, hdu]
          split
          · exact sameDirRange_cons_iff.mpr ⟨⟨hdu, hru⟩, ih us2 hus⟩
          · exact ih us2 hus
    exact hfilt z1.cover z2.cover z2.a.dir hcov0
  have hzzone : z1.zZone = z2.zZone := by
    unfold Center.zZone
    rw [hinit z1.core z2.core _ _ hcore]
    exact hfold_eq z1.zSegs z2.zSegs _ hzsegs
  exact ⟨hst, hstop, hcore, hzone, hzzone⟩

/-- 中枢窗口存在性、核、全覆盖包络与教义外缘 `zZone` 在 `SameDirRange` 下完全相同。 -/
theorem window?_zZone_eq_of_sameDirRange {xs ys : List (Seg P)} (h : SameDirRange xs ys) (i j : Nat) :
    ((Center.window? xs i j).isSome = (Center.window? ys i j).isSome) ∧
    ∀ z1 z2, Center.window? xs i j = some z1 → Center.window? ys i j = some z2 →
      SameCenterDR z1 z2 ∧ z1.core = z2.core ∧ z1.zone = z2.zone ∧ z1.zZone = z2.zZone := by
  have hlen : xs.length = ys.length := sameDirRange_length h
  have hex : SameDirRange (xs.extract i j) (ys.extract i j) := sameDirRange_extract h i j
  have hrel : Option.Rel SameCenterDR (Center.window? xs i j) (Center.window? ys i j) := by
    unfold Center.window?
    rw [hlen]
    split
    · exact Option.Rel.none
    · cases hx : xs.extract i j with
      | nil =>
        cases hy : ys.extract i j with
        | nil => exact Option.Rel.none
        | cons _ _ => rw [hx, hy] at hex; simp [SameDirRange] at hex
      | cons a1 r1 =>
        cases hy : ys.extract i j with
        | nil => rw [hx, hy] at hex; simp [SameDirRange] at hex
        | cons a2 r2 =>
          rw [hx, hy] at hex
          obtain ⟨⟨hda, hra⟩, hex1⟩ := sameDirRange_cons_iff.mp hex
          cases r1 with
          | nil =>
            cases r2 with
            | nil => exact Option.Rel.none
            | cons _ _ => simp [SameDirRange] at hex1
          | cons b1 r1' =>
            cases r2 with
            | nil => simp [SameDirRange] at hex1
            | cons b2 r2' =>
              obtain ⟨⟨hdb, hrb⟩, hex2⟩ := sameDirRange_cons_iff.mp hex1
              cases r1' with
              | nil =>
                cases r2' with
                | nil => exact Option.Rel.none
                | cons _ _ => simp [SameDirRange] at hex2
              | cons c1 t1 =>
                cases r2' with
                | nil => simp [SameDirRange] at hex2
                | cons c2 t2 =>
                  obtain ⟨⟨hdc, hrc⟩, hext⟩ := sameDirRange_cons_iff.mp hex2
                  have hsb : Center.seedBounds a1 b1 c1 = Center.seedBounds a2 b2 c2 := by
                    simp [Center.seedBounds, hra, hrb, hrc]
                  have hbar_eq : ∀ {u v : P × P} (hu : u.1 ≤ u.2) (hv : v.1 ≤ v.2),
                      u = v → (⟨u.1, u.2, hu⟩ : Bar P) = ⟨v.1, v.2, hv⟩ := by
                    rintro u _ hu hv rfl
                    rfl
                  have hext_iff :
                      (∀ k : (Center.seedBounds a1 b1 c1).1 ≤ (Center.seedBounds a1 b1 c1).2,
                        (∀ s ∈ t1, overlaps ⟨_, _, k⟩ s.range) ↔
                        (∀ s ∈ t2, overlaps ⟨_, _, hsb ▸ k⟩ s.range)) := by
                    intro k
                    have hrm : t1.map Seg.range = t2.map Seg.range := sameDirRange_ranges hext
                    have hcore_eq := hbar_eq k (hsb ▸ k) hsb
                    rw [hcore_eq]
                    constructor
                    · intro h1 s hs
                      have hmr : s.range ∈ t1.map Seg.range := hrm ▸ List.mem_map_of_mem hs
                      obtain ⟨u, hu, hur⟩ := List.mem_map.mp hmr
                      exact hur ▸ h1 u hu
                    · intro h2 s hs
                      have hmr : s.range ∈ t2.map Seg.range := hrm ▸ List.mem_map_of_mem hs
                      obtain ⟨u, hu, hur⟩ := List.mem_map.mp hmr
                      exact hur ▸ h2 u hu
                  dsimp only
                  by_cases hk1 : (Center.seedBounds a1 b1 c1).1 ≤ (Center.seedBounds a1 b1 c1).2
                  · have hk2 : (Center.seedBounds a2 b2 c2).1 ≤ (Center.seedBounds a2 b2 c2).2 :=
                      hsb ▸ hk1
                    simp only [hk1, hk2, ↓reduceDIte]
                    split
                    · rename_i he1
                      split
                      · exact Option.Rel.some ⟨rfl, hex⟩
                      · rename_i he2
                        exact absurd ((hext_iff hk1).mp he1) he2
                    · rename_i he1
                      split
                      · rename_i he2
                        exact absurd ((hext_iff hk1).mpr he2) he1
                      · exact Option.Rel.none
                  · have hk2 : ¬ (Center.seedBounds a2 b2 c2).1 ≤ (Center.seedBounds a2 b2 c2).2 := by
                      rwa [← hsb]
                    simp only [hk1, hk2, ↓reduceDIte]
                    exact Option.Rel.none
  constructor
  · exact opt_rel_isSome hrel
  · intro z1 z2 h1 h2
    rw [h1, h2] at hrel
    cases hrel with
    | some hsdr =>
      have hp := sameCenterDR_props hsdr
      exact ⟨hsdr, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩

private theorem window?_actual_of_some {xs : List (Seg P)} {i j : Nat} {z : Center P}
    (h : Center.window? xs i j = some z) :
    xs.extract z.start z.stop = z.cover := by
  unfold Center.window? at h
  split at h
  · contradiction
  · rename_i hle
    cases hx : xs.extract i j with
    | nil => rw [hx] at h; contradiction
    | cons a r1 =>
      rw [hx] at h
      cases r1 with
      | nil => contradiction
      | cons b r2 =>
        cases r2 with
        | nil => contradiction
        | cons c tail =>
          simp only at h
          split at h
          · split at h
            · simp only [Option.some.injEq] at h
              subst z
              have hlen : (xs.extract i j).length = j - i := by simp [List.extract]; omega
              rw [hx] at hlen
              have hstop : i + (a :: b :: c :: tail).length = j := by
                simp at hlen ⊢
                omega
              change xs.extract i (i + (a :: b :: c :: tail).length) = a :: b :: c :: tail
              rw [hstop]
              exact hx
            · contradiction
          · contradiction

private theorem thirdAt_eq_of_sameCenterDR {xs ys : List (Seg P)} {z1 z2 : Center P}
    (h : SameDirRange xs ys) (hz : SameCenterDR z1 z2)
    (ha1 : xs.extract z1.start z1.stop = z1.cover)
    (ha2 : ys.extract z2.start z2.stop = z2.cover)
    (d : Dir) (k : Nat) :
    z1.thirdAt d xs k = z2.thirdAt d ys k := by
  have hp := sameCenterDR_props hz
  have hshape : ∀ m, z1.thirdShapeAt d xs m = z2.thirdShapeAt d ys m := by
    intro m
    unfold Center.thirdShapeAt
    rw [ha1, ha2]
    simp only [decide_true, Bool.true_and]
    refine opt_rel_elim (sameDirRange_getElem?_rel h m)
      (fun o => match o, xs[m+1]? with
        | some leave, some back =>
          match d with
          | .up => (m + 1 == z1.stop || (m == z1.stop && decide (z1.leavesUp leave))) && decide (z1.thirdBuyEvent leave back)
          | .down => (m + 1 == z1.stop || (m == z1.stop && decide (z1.leavesDown leave))) && decide (z1.thirdSellEvent leave back)
        | _, _ => false)
      (fun o => match o, ys[m+1]? with
        | some leave, some back =>
          match d with
          | .up => (m + 1 == z2.stop || (m == z2.stop && decide (z2.leavesUp leave))) && decide (z2.thirdBuyEvent leave back)
          | .down => (m + 1 == z2.stop || (m == z2.stop && decide (z2.leavesDown leave))) && decide (z2.thirdSellEvent leave back)
        | _, _ => false)
      rfl ?_
    intro l1 l2 hl
    refine opt_rel_elim (sameDirRange_getElem?_rel h (m + 1))
      (fun o => match some l1, o with
        | some leave, some back =>
          match d with
          | .up => (m + 1 == z1.stop || (m == z1.stop && decide (z1.leavesUp leave))) && decide (z1.thirdBuyEvent leave back)
          | .down => (m + 1 == z1.stop || (m == z1.stop && decide (z1.leavesDown leave))) && decide (z1.thirdSellEvent leave back)
        | _, _ => false)
      (fun o => match some l2, o with
        | some leave, some back =>
          match d with
          | .up => (m + 1 == z2.stop || (m == z2.stop && decide (z2.leavesUp leave))) && decide (z2.thirdBuyEvent leave back)
          | .down => (m + 1 == z2.stop || (m == z2.stop && decide (z2.leavesDown leave))) && decide (z2.thirdSellEvent leave back)
        | _, _ => false)
      rfl ?_
    intro b1 b2 hb
    cases d with
    | up => simp [hp.2.1, hp.2.2.1, Center.leavesUp, Center.thirdBuyEvent, strictAbove, hl.2, hb.1, hb.2]
    | down => simp [hp.2.1, hp.2.2.1, Center.leavesDown, Center.thirdSellEvent, strictBelow, hl.2, hb.1, hb.2]
  unfold Center.thirdAt Center.firstShapeIndex?
  rw [hp.1, hp.2.1]
  congr 1
  have hf : [z2.stop - 1, z2.stop].find? (z1.thirdShapeAt d xs) =
      [z2.stop - 1, z2.stop].find? (z2.thirdShapeAt d ys) := by
    simp only [List.find?, hshape]
  rw [hf]

private theorem departureIndex?_eq_of_sameCenterDR {xs ys : List (Seg P)} {z1 z2 : Center P}
    (h : SameDirRange xs ys) (hz : SameCenterDR z1 z2)
    (ha1 : xs.extract z1.start z1.stop = z1.cover)
    (ha2 : ys.extract z2.start z2.stop = z2.cover)
    (d : Dir) :
    z1.departureIndex? d xs = z2.departureIndex? d ys := by
  have hp := sameCenterDR_props hz
  unfold Center.departureIndex?
  rw [hp.2.1]
  simp only [List.find?, thirdAt_eq_of_sameCenterDR h hz ha1 ha2]

private theorem firstSeedFrom_eq_of_sameDirRange {xs ys : List (Seg P)} (h : SameDirRange xs ys) (start : Nat) :
    firstSeedFrom xs start = firstSeedFrom ys start := by
  unfold firstSeedFrom
  rw [sameDirRange_length h]
  congr 1
  funext n
  exact (window?_zZone_eq_of_sameDirRange h n (n + 3)).1

private theorem blockExtWithin_eq_of_sameDirRange {xs ys : List (Seg P)} (h : SameDirRange xs ys) (b : Nat) :
    blockExtWithin b xs = blockExtWithin b ys := by
  unfold blockExtWithin
  rw [sameDirRange_length h]
  congr 1
  funext s
  rw [extRun_eq_of_sameDirRange h s]

/-- 粗化保持 `SameDirRange`：若两段列 `(dir, range)` 逐项相同，则同切片粗化结果同步有值且 `(dir, range)` 相同。 -/
theorem coarsen_sameDirRange {xs ys : List (Seg P)} (h : SameDirRange xs ys) (i j : Nat) :
    Option.Rel (fun a b => a.dir = b.dir ∧ a.range = b.range)
      (BlockRule.coarsen xs i j .firstSegment)
      (BlockRule.coarsen ys i j .firstSegment) := by
  unfold BlockRule.coarsen
  rw [sameDirRange_length h]
  split
  · have hex := sameDirRange_extract h i j
    cases hx : xs.extract i j with
    | nil =>
      cases hy : ys.extract i j with
      | nil => exact Option.Rel.none
      | cons _ _ => rw [hx, hy] at hex; simp [SameDirRange] at hex
    | cons a1 t1 =>
      cases hy : ys.extract i j with
      | nil => rw [hx, hy] at hex; simp [SameDirRange] at hex
      | cons a2 t2 =>
        rw [hx, hy] at hex
        obtain ⟨⟨hd, hr⟩, ht⟩ := sameDirRange_cons_iff.mp hex
        have hrm := sameDirRange_ranges ht
        exact Option.Rel.some ⟨by simpa [CoarseDirPolicy.dirOf] using hd, by simp [hr, hrm]⟩
  · exact Option.Rel.none

private theorem nineAt_eq_of_sameDirRange {xs ys : List (Seg P)} (h : SameDirRange xs ys) (i : Nat) :
    nineAt xs i = nineAt ys i := by
  unfold nineAt
  rw [(window?_zZone_eq_of_sameDirRange h i (i + 9)).1]
  congr 1
  dsimp only
  refine opt_rel_elim (coarsen_sameDirRange h i (i + 3))
    (fun o => match o, BlockRule.coarsen xs (i+3) (i+6) .firstSegment, BlockRule.coarsen xs (i+6) (i+9) .firstSegment with
      | some a, some b, some c => decide (overlapsList a.range [b.range, c.range]) | _, _, _ => false)
    (fun o => match o, BlockRule.coarsen ys (i+3) (i+6) .firstSegment, BlockRule.coarsen ys (i+6) (i+9) .firstSegment with
      | some a, some b, some c => decide (overlapsList a.range [b.range, c.range]) | _, _, _ => false)
    rfl ?_
  intro a1 a2 ha
  refine opt_rel_elim (coarsen_sameDirRange h (i + 3) (i + 6))
    (fun o => match some a1, o, BlockRule.coarsen xs (i+6) (i+9) .firstSegment with
      | some a, some b, some c => decide (overlapsList a.range [b.range, c.range]) | _, _, _ => false)
    (fun o => match some a2, o, BlockRule.coarsen ys (i+6) (i+9) .firstSegment with
      | some a, some b, some c => decide (overlapsList a.range [b.range, c.range]) | _, _, _ => false)
    rfl ?_
  intro b1 b2 hb
  refine opt_rel_elim (coarsen_sameDirRange h (i + 6) (i + 9))
    (fun o => match some a1, some b1, o with
      | some a, some b, some c => decide (overlapsList a.range [b.range, c.range]) | _, _, _ => false)
    (fun o => match some a2, some b2, o with
      | some a, some b, some c => decide (overlapsList a.range [b.range, c.range]) | _, _, _ => false)
    rfl ?_
  intro c1 c2 hc
  simp [ha.2, hb.2, hc.2]

private theorem expandsWith_eq_of_sameCenterDR {z1 z2 w1 w2 : Center P}
    (hz : SameCenterDR z1 z2) (hw : SameCenterDR w1 w2) :
    expandsWith z1 w1 = expandsWith z2 w2 := by
  unfold expandsWith
  rw [(sameCenterDR_props hz).2.2.2.2, (sameCenterDR_props hw).2.2.2.2]

private theorem hasExpansionAfter_eq_of_sameCenterDR {xs ys : List (Seg P)} {z1 z2 : Center P}
    (h : SameDirRange xs ys) (hz : SameCenterDR z1 z2) (k : Nat) :
    hasExpansionAfter xs z1 k = hasExpansionAfter ys z2 k := by
  unfold hasExpansionAfter
  rw [firstSeedFrom_eq_of_sameDirRange h (k + 1)]
  cases firstSeedFrom ys (k + 1) with
  | none => rfl
  | some n =>
    dsimp only
    rw [extRun_eq_of_sameDirRange h n]
    congr 1
    funext extra
    have hw := window?_zZone_eq_of_sameDirRange h n (n + 3 + extra)
    cases hx : Center.window? xs n (n + 3 + extra) <;> cases hy : Center.window? ys n (n + 3 + extra)
    · rfl
    · have := hw.1; rw [hx, hy] at this; simp at this
    · have := hw.1; rw [hx, hy] at this; simp at this
    · rename_i w1 w2
      have hsdr := (hw.2 w1 w2 hx hy).1
      simp [expandsWith_eq_of_sameCenterDR hz hsdr]

private theorem earlyTimingPullback_eq_of_sameDirRange {xs ys : List (Seg P)}
    (h : SameDirRange xs ys) (seed j : Nat) :
    earlyTimingPullback xs seed j = earlyTimingPullback ys seed j := by
  unfold earlyTimingPullback
  dsimp only
  have ht := sameDirRange_take h j
  congr 1
  funext extra
  have hw := window?_zZone_eq_of_sameDirRange ht seed (seed + 3 + extra)
  cases hx : Center.window? (xs.take j) seed (seed + 3 + extra) <;>
  cases hy : Center.window? (ys.take j) seed (seed + 3 + extra)
  · rfl
  · have := hw.1; rw [hx, hy] at this; simp at this
  · have := hw.1; rw [hx, hy] at this; simp at this
  · rename_i z1 z2
    have hz := (hw.2 z1 z2 hx hy).1
    have ha1 := window?_actual_of_some hx
    have ha2 := window?_actual_of_some hy
    have hdu := departureIndex?_eq_of_sameCenterDR ht hz ha1 ha2 .up
    have hdd := departureIndex?_eq_of_sameCenterDR ht hz ha1 ha2 .down
    dsimp only
    rw [hdu, hdd]
    cases (z2.departureIndex? .up (ys.take j) <|> z2.departureIndex? .down (ys.take j)) with
    | none => rfl
    | some k =>
      simp only [Option.bind_some]
      rw [firstSeedFrom_eq_of_sameDirRange ht (k + 1)]
      cases firstSeedFrom (ys.take j) (k + 1) with
      | none => rfl
      | some n =>
        simp only [Option.any_some]
        have hw2 := window?_zZone_eq_of_sameDirRange ht n j
        cases hnx : Center.window? (xs.take j) n j <;> cases hny : Center.window? (ys.take j) n j
        · rfl
        · have := hw2.1; rw [hnx, hny] at this; simp at this
        · have := hw2.1; rw [hnx, hny] at this; simp at this
        · rename_i nxt1 nxt2
          have hnxt := (hw2.2 nxt1 nxt2 hnx hny).1
          have hclen : nxt1.cover.length = nxt2.cover.length := sameDirRange_length hnxt.2
          simp [hclen, expandsWith_eq_of_sameCenterDR hz hnxt]

private theorem firstBreakOrExpand?_eq_of_sameDirRange {A : Type} [LinearOrder A]
    {xs ys : List (Seg A)} (h : SameDirRange xs ys) (seed : Nat) (reqThird : Bool) :
    firstBreakOrExpand? xs seed reqThird = firstBreakOrExpand? ys seed reqThird := by
  unfold firstBreakOrExpand?
  rw [extRun_eq_of_sameDirRange h seed]
  have hw := window?_zZone_eq_of_sameDirRange h seed (seed + extRun ys seed)
  cases hx : Center.window? xs seed (seed + extRun ys seed) <;>
  cases hy : Center.window? ys seed (seed + extRun ys seed)
  · rfl
  · have := hw.1; rw [hx, hy] at this; simp at this
  · have := hw.1; rw [hx, hy] at this; simp at this
  · rename_i z1 z2
    have hz := (hw.2 z1 z2 hx hy).1
    have hp := sameCenterDR_props hz
    have ha1 := window?_actual_of_some hx
    have ha2 := window?_actual_of_some hy
    dsimp only [Bind.bind, Option.bind]
    rw [hp.2.1]
    refine opt_rel_elim (sameDirRange_getElem?_rel h z2.stop)
      (fun o => Option.bind o fun next =>
        if decide (z1.extendsWith next) then none else
          let start := z2.stop - 1
          ((List.range (xs.length - start)).map (start + ·)).findSome? fun k => do
            let leave ← xs[k]?
            let back ← xs[k+1]?
            let (crosses, gap) := match back.dir.flip with
              | .up => (decide (z1.core.hi < leave.range.hi), decide (z1.leavesUp leave))
              | .down => (decide (leave.range.lo < z1.core.lo), decide (z1.leavesDown leave))
            let third := z1.thirdAt back.dir.flip xs k
            let cutEnd := if gap then k else k + 1
            if third then some (cutEnd, hasExpansionAfter xs z1 k)
            else if !reqThird && decide (k ≤ z2.stop) && decide (z1.start + 3 ≤ k) &&
                crosses && hasExpansionAfter xs z1 k then
              some (cutEnd, true)
            else none)
      (fun o => Option.bind o fun next =>
        if decide (z2.extendsWith next) then none else
          let start := z2.stop - 1
          ((List.range (ys.length - start)).map (start + ·)).findSome? fun k => do
            let leave ← ys[k]?
            let back ← ys[k+1]?
            let (crosses, gap) := match back.dir.flip with
              | .up => (decide (z2.core.hi < leave.range.hi), decide (z2.leavesUp leave))
              | .down => (decide (leave.range.lo < z2.core.lo), decide (z2.leavesDown leave))
            let third := z2.thirdAt back.dir.flip ys k
            let cutEnd := if gap then k else k + 1
            if third then some (cutEnd, hasExpansionAfter ys z2 k)
            else if !reqThird && decide (k ≤ z2.stop) && decide (z2.start + 3 ≤ k) &&
                crosses && hasExpansionAfter ys z2 k then
              some (cutEnd, true)
            else none)
      rfl ?_
    intro n1 n2 hn
    dsimp only [Option.bind]
    have hext_eq : decide (z1.extendsWith n1) = decide (z2.extendsWith n2) := by
      simp [Center.extendsWith, hp.2.2.1, hn.2]
    rw [hext_eq]
    split
    · rfl
    · rw [sameDirRange_length h]
      congr 1
      funext k
      refine opt_rel_elim (sameDirRange_getElem?_rel h k)
        (fun o => Option.bind o fun leave => Option.bind xs[k+1]? fun back =>
          let (crosses, gap) := match back.dir.flip with
            | .up => (decide (z1.core.hi < leave.range.hi), decide (z1.leavesUp leave))
            | .down => (decide (leave.range.lo < z1.core.lo), decide (z1.leavesDown leave))
          let third := z1.thirdAt back.dir.flip xs k
          let cutEnd := if gap then k else k + 1
          if third then some (cutEnd, hasExpansionAfter xs z1 k)
          else if !reqThird && decide (k ≤ z2.stop) && decide (z1.start + 3 ≤ k) &&
              crosses && hasExpansionAfter xs z1 k then
            some (cutEnd, true)
          else none)
        (fun o => Option.bind o fun leave => Option.bind ys[k+1]? fun back =>
          let (crosses, gap) := match back.dir.flip with
            | .up => (decide (z2.core.hi < leave.range.hi), decide (z2.leavesUp leave))
            | .down => (decide (leave.range.lo < z2.core.lo), decide (z2.leavesDown leave))
          let third := z2.thirdAt back.dir.flip ys k
          let cutEnd := if gap then k else k + 1
          if third then some (cutEnd, hasExpansionAfter ys z2 k)
          else if !reqThird && decide (k ≤ z2.stop) && decide (z2.start + 3 ≤ k) &&
              crosses && hasExpansionAfter ys z2 k then
            some (cutEnd, true)
          else none)
        rfl ?_
      intro l1 l2 hl
      refine opt_rel_elim (sameDirRange_getElem?_rel h (k + 1))
        (fun o => Option.bind o fun back =>
          let (crosses, gap) := match back.dir.flip with
            | .up => (decide (z1.core.hi < l1.range.hi), decide (z1.leavesUp l1))
            | .down => (decide (l1.range.lo < z1.core.lo), decide (z1.leavesDown l1))
          let third := z1.thirdAt back.dir.flip xs k
          let cutEnd := if gap then k else k + 1
          if third then some (cutEnd, hasExpansionAfter xs z1 k)
          else if !reqThird && decide (k ≤ z2.stop) && decide (z1.start + 3 ≤ k) &&
              crosses && hasExpansionAfter xs z1 k then
            some (cutEnd, true)
          else none)
        (fun o => Option.bind o fun back =>
          let (crosses, gap) := match back.dir.flip with
            | .up => (decide (z2.core.hi < l2.range.hi), decide (z2.leavesUp l2))
            | .down => (decide (l2.range.lo < z2.core.lo), decide (z2.leavesDown l2))
          let third := z2.thirdAt back.dir.flip ys k
          let cutEnd := if gap then k else k + 1
          if third then some (cutEnd, hasExpansionAfter ys z2 k)
          else if !reqThird && decide (k ≤ z2.stop) && decide (z2.start + 3 ≤ k) &&
              crosses && hasExpansionAfter ys z2 k then
            some (cutEnd, true)
          else none)
        rfl ?_
      intro b1 b2 hb
      dsimp only [Option.bind]
      have hthird := thirdAt_eq_of_sameCenterDR h hz ha1 ha2 b2.dir.flip k
      have hexp := hasExpansionAfter_eq_of_sameCenterDR h hz k
      rw [hb.1, hp.1, hthird, hexp]
      cases b2.dir.flip <;> simp [Center.leavesUp, Center.leavesDown, strictAbove, strictBelow, hp.2.2.1, hl.2]

/-- 规则只依赖 `(dir, range)` 的不变量谓词。 -/
def DirRangeRule (r : BlockRule.{u}) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs ys : List (Seg A)) (past : List Nat) (i j : Nat),
    SameDirRange xs ys →
    r.rank k xs past i j = r.rank k ys past i j ∧
    r.confirmed k xs past i j = r.confirmed k ys past i j

/-- 任意参数九段规则仅依赖 `(dir, range)`，完全不受真实端价 `entry`/`exit` 影响。 -/
theorem carryNineRule_dirRangeRule (p : CarryNineParams) : DirRangeRule (carryNineRule.{u} p) := by
  intro A _ k xs ys past i j h
  have hseed : carrySeed? p xs (carryStart p i) = carrySeed? p ys (carryStart p i) := by
    unfold carrySeed?
    split
    · exact firstSeedFrom_eq_of_sameDirRange h _
    · rw [(window?_zZone_eq_of_sameDirRange h (carryStart p i) (carryStart p i + 3)).1]
  have hcls : ∀ t, carryClass p xs past i t = carryClass p ys past i t := by
    intro t
    unfold carryClass
    rw [hseed]
    cases carrySeed? p ys (carryStart p i) with
    | none => rfl
    | some s =>
      dsimp only [Bind.bind, Option.bind]
      rw [sameDirRange_length h]
      split
      · rfl
      · rw [(window?_zZone_eq_of_sameDirRange h s (s + 9)).1]
        split
        · split
          · rfl
          · have hnine : nineEnd? p xs s = nineEnd? p ys s := by
              unfold nineEnd?
              rw [nineAt_eq_of_sameDirRange h s]
            rw [hnine]
        · rw [earlyTimingPullback_eq_of_sameDirRange h s t,
              blockExtWithin_eq_of_sameDirRange (sameDirRange_extract h i t) p.carryBound]
          split
          · rfl
          · split
            · rfl
            · cases p.timing with
              | seeded => rfl
              | coreBroken =>
                have hw := window?_zZone_eq_of_sameDirRange h s t
                cases hwx : Center.window? xs s t <;> cases hwy : Center.window? ys s t
                · rfl
                · have := hw.1; rw [hwx, hwy] at this; simp at this
                · have := hw.1; rw [hwx, hwy] at this; simp at this
                · rename_i z1 z2
                  have hcore := (hw.2 z1 z2 hwx hwy).2.1
                  refine opt_rel_elim (sameDirRange_getElem?_rel h t)
                    (fun o => match some z1, o with
                      | some z, some leave => if decide (¬ z.extendsWith leave) then some 0 else none
                      | _, _ => none)
                    (fun o => match some z2, o with
                      | some z, some leave => if decide (¬ z.extendsWith leave) then some 0 else none
                      | _, _ => none)
                    rfl ?_
                  intro l1 l2 hl
                  simp [Center.extendsWith, hcore, hl.2]
  have hscore : carryScore p xs past i j = carryScore p ys past i j := by
    unfold carryScore
    simp only [hcls]
  have hcap : atCarryCap p xs i j = atCarryCap p ys i j := by
    unfold atCarryCap
    rw [hseed]
    cases carrySeed? p ys (carryStart p i) with
    | none => rfl
    | some s => simp [(window?_zZone_eq_of_sameDirRange h s j).1]
  refine ⟨hscore, ?_⟩
  simp only [carryNineRule, hscore, hcap, hcls]

/-- 无上限规则仅依赖 `(dir, range)`，完全不受真实端价 `entry`/`exit` 影响。 -/
theorem noCapRule_dirRangeRule : DirRangeRule noCapRule := by
  intro A _ k xs ys past i j h
  have hcomp : completesUncapped xs i j = completesUncapped ys i j := by
    unfold completesUncapped
    rw [firstSeedFrom_eq_of_sameDirRange h i]
    cases firstSeedFrom ys i with
    | none => rfl
    | some s =>
      dsimp only
      unfold firstOnlineBreakOrExpand?
      rw [sameDirRange_length h]
      have hfn : (fun t => firstBreakOrExpand? (xs.take t) s false) =
          (fun t => firstBreakOrExpand? (ys.take t) s false) := by
        funext t
        exact firstBreakOrExpand?_eq_of_sameDirRange (sameDirRange_take h t) s false
      rw [hfn]
  exact ⟨by simp [noCapRule, hcomp], hcomp⟩

/-- 同级别规则在子规则满足 `DirRangeRule` 时（或 `atDepth = 0` 时）同样满足 `DirRangeRule`。 -/
theorem sameLevelRule_dirRangeRule (atDepth : Nat) (sub : BlockRule.{u})
    (hsub : atDepth = 0 ∨ DirRangeRule sub) :
    DirRangeRule (sameLevelRule.{u} atDepth sub) := by
  intro A _ k xs ys past i j h
  by_cases hk : k < atDepth
  · rcases hsub with rfl | hs
    · omega
    · have hsr := hs k xs ys past i j h
      simp [sameLevelRule, hk, hsr.1, hsr.2]
  · simp [sameLevelRule, hk, (window?_zZone_eq_of_sameDirRange h i j).1]

private theorem ends_eq_of_dirRangeRule {r : BlockRule.{u}} (hr : DirRangeRule r)
    {xs ys : List (Seg P)} (h : SameDirRange xs ys) (k : Nat) (past : List Nat) (i : Nat) :
    r.ends k xs past i = r.ends k ys past i := by
  unfold BlockRule.ends
  rw [sameDirRange_length h]
  congr 1
  funext j
  split
  · rw [(hr k xs ys past i j h).1]
  · rfl

private theorem preferred_eq_of_dirRangeRule {r : BlockRule.{u}} (hr : DirRangeRule r)
    {xs ys : List (Seg P)} (h : SameDirRange xs ys) (k : Nat) (past : List Nat) (i j : Nat) :
    r.preferred k xs past i j = r.preferred k ys past i j := by
  unfold BlockRule.preferred
  rw [(hr k xs ys past i j h).1, sameDirRange_length h, ends_eq_of_dirRangeRule hr h]

private theorem detBlocks_eq_of_dirRangeRule {r : BlockRule.{u}} (hr : DirRangeRule r)
    {xs ys : List (Seg P)} (h : SameDirRange xs ys) (k : Nat) (marks : List Nat) :
    DeterministicBlocks r k xs marks = DeterministicBlocks r k ys marks := by
  unfold DeterministicBlocks
  congr 1
  congr 1
  funext p
  dsimp only
  rw [ends_eq_of_dirRangeRule hr h]
  cases marks[p.2 + 1]? with
  | none => rfl
  | some j =>
    have hf : (fun q : Nat × Nat => r.preferred k xs (marks.take p.2).reverse p.1 q.1) =
        (fun q : Nat × Nat => r.preferred k ys (marks.take p.2).reverse p.1 q.1) := by
      funext q
      exact preferred_eq_of_dirRangeRule hr h _ _ _ _
    rw [hf]

private theorem mapM_coarsen_sameDirRange {xs ys : List (Seg P)} (h : SameDirRange xs ys)
    (pairs : List (Nat × Nat)) :
    Option.Rel SameDirRange
      (pairs.mapM fun p => BlockRule.coarsen xs p.1 p.2 .firstSegment)
      (pairs.mapM fun p => BlockRule.coarsen ys p.1 p.2 .firstSegment) := by
  induction pairs with
  | nil => exact Option.Rel.some rfl
  | cons p ps ih =>
    simp only [List.mapM_cons, bind]
    exact opt_rel_bind (coarsen_sameDirRange h p.1 p.2) fun a b hpair =>
      opt_rel_bind ih fun t1 t2 htail =>
        Option.Rel.some (sameDirRange_cons_iff.mpr ⟨hpair, htail⟩)

private theorem ascend_sameDirRange {s1 s2 : Stage P} (h : SameDirRange s1.items s2.items)
    (hraw : s1.raw = s2.raw) (marks : List Nat) :
    Option.Rel (fun a b => a.1 = b.1 ∧ SameDirRange a.2.items b.2.items ∧ a.2.raw = b.2.raw)
      (s1.ascend .firstSegment marks) (s2.ascend .firstSegment marks) := by
  unfold Stage.ascend
  rw [hraw]
  split
  · exact Option.Rel.none
  · dsimp only [Bind.bind]
    have hm := mapM_coarsen_sameDirRange h ((marks.map fun j => s2.raw.idxOf j).zip
      (marks.map fun j => s2.raw.idxOf j).tail)
    exact opt_rel_bind hm fun _ _ hys => Option.Rel.some ⟨rfl, hys, rfl⟩

private theorem realize_sameDirRange {s1 s2 : Stage P} (h : SameDirRange s1.items s2.items)
    (hraw : s1.raw = s2.raw) (cuts : List (List Nat)) :
    Option.Rel
      (fun a b =>
        List.Forall₂ (fun x y => SameDirRange x.1.items y.1.items ∧ x.1.raw = y.1.raw ∧ x.2 = y.2) a.1 b.1 ∧
        SameDirRange a.2.items b.2.items ∧ a.2.raw = b.2.raw)
      (realize .firstSegment s1 cuts) (realize .firstSegment s2 cuts) := by
  induction cuts generalizing s1 s2 with
  | nil =>
    exact Option.Rel.some ⟨List.Forall₂.nil, h, hraw⟩
  | cons row rows ih =>
    simp only [realize, bind]
    exact opt_rel_bind (ascend_sameDirRange h hraw row) fun a b hup =>
      opt_rel_bind (ih hup.2.1 hup.2.2) fun r1 r2 hrest =>
        Option.Rel.some ⟨List.Forall₂.cons ⟨h, hraw, hup.1⟩ hrest.1, hrest.2⟩

/-- 塔不变量全称定理：对于任意满足 `DirRangeRule r` 的规则（涵盖任意参数九段、无上限与同级别规则），
若两交替基底 `b1`、`b2` 的 `(dir, range)` 逐项相同，则具有相同原始切点链的任意两座塔
`t1 : LevelTower r .firstSegment b1` 与 `t2 : LevelTower r .firstSegment b2` 具有完全相同的
`ValidDecomp` 与 `IsLocalCanonical` 判定；并且各自唯一局部规范塔的切点表逐项完全相同。 -/
theorem tower_valid_canonical_eq_of_sameDirRange {r : BlockRule.{u}} (hr : DirRangeRule r)
    {b1 b2 : AltSeq P} (hb : SameDirRange b1.items b2.items)
    (t1 : LevelTower r .firstSegment b1) (t2 : LevelTower r .firstSegment b2)
    (hcuts : t1.cuts = t2.cuts) :
    ValidDecomp t1 = ValidDecomp t2 ∧ IsLocalCanonical t1 = IsLocalCanonical t2 := by
  have hraw : (Stage.bottom b1).raw = (Stage.bottom b2).raw := by
    simp [Stage.bottom, sameDirRange_length hb]
  have hrel := realize_sameDirRange hb hraw t1.cuts
  have hvalid : ValidDecomp t1 = ValidDecomp t2 := by
    unfold ValidDecomp LevelTower.stages?
    rw [← hcuts]
    refine opt_rel_elim hrel
      (fun o => match o with
        | none => false
        | some (levels, _) => levels.zipIdx.all fun entry =>
            ((entry.1.2.zip entry.1.2.tail).zipIdx).all fun p =>
              (r.rank entry.2 entry.1.1.items (entry.1.2.take p.2).reverse p.1.1 p.1.2).isSome)
      (fun o => match o with
        | none => false
        | some (levels, _) => levels.zipIdx.all fun entry =>
            ((entry.1.2.zip entry.1.2.tail).zipIdx).all fun p =>
              (r.rank entry.2 entry.1.1.items (entry.1.2.take p.2).reverse p.1.1 p.1.2).isSome)
      rfl ?_
    intro a b hpair
    obtain ⟨hlev, _⟩ := hpair
    have hall : ∀ (l1 l2 : List (Stage P × List Nat)) (k0 : Nat),
        List.Forall₂ (fun x y => SameDirRange x.1.items y.1.items ∧ x.1.raw = y.1.raw ∧ x.2 = y.2) l1 l2 →
        (l1.zipIdx k0).all (fun entry =>
          ((entry.1.2.zip entry.1.2.tail).zipIdx).all fun p =>
            (r.rank entry.2 entry.1.1.items (entry.1.2.take p.2).reverse p.1.1 p.1.2).isSome) =
        (l2.zipIdx k0).all (fun entry =>
          ((entry.1.2.zip entry.1.2.tail).zipIdx).all fun p =>
            (r.rank entry.2 entry.1.1.items (entry.1.2.take p.2).reverse p.1.1 p.1.2).isSome) := by
      intro l1 l2 k0 hf
      induction hf generalizing k0 with
      | nil => rfl
      | cons hab _ ih =>
        simp only [List.zipIdx_cons, List.all_cons]
        congr 1
        · rw [hab.2.2]
          congr 1
          funext p
          rw [(hr k0 _ _ _ _ _ hab.1).1]
        · exact ih (k0 + 1)
    exact hall _ _ 0 hlev
  have hcanon : IsLocalCanonical t1 = IsLocalCanonical t2 := by
    unfold IsLocalCanonical LevelTower.stages?
    rw [← hcuts]
    refine opt_rel_elim hrel
      (fun o => match o with
        | none => false
        | some (levels, top) =>
            (levels.zipIdx.all fun entry => DeterministicBlocks r entry.2 entry.1.1.items entry.1.2) &&
            (r.ends levels.length top.items [] 0).isEmpty)
      (fun o => match o with
        | none => false
        | some (levels, top) =>
            (levels.zipIdx.all fun entry => DeterministicBlocks r entry.2 entry.1.1.items entry.1.2) &&
            (r.ends levels.length top.items [] 0).isEmpty)
      rfl ?_
    intro a b hpair
    dsimp only
    obtain ⟨hlev, htop, _⟩ := hpair
    have hall : ∀ (l1 l2 : List (Stage P × List Nat)) (k0 : Nat),
        List.Forall₂ (fun x y => SameDirRange x.1.items y.1.items ∧ x.1.raw = y.1.raw ∧ x.2 = y.2) l1 l2 →
        (l1.zipIdx k0).all (fun entry => DeterministicBlocks r entry.2 entry.1.1.items entry.1.2) =
        (l2.zipIdx k0).all (fun entry => DeterministicBlocks r entry.2 entry.1.1.items entry.1.2) := by
      intro l1 l2 k0 hf
      induction hf generalizing k0 with
      | nil => rfl
      | cons hab _ ih =>
        simp only [List.zipIdx_cons, List.all_cons]
        congr 1
        · rw [hab.2.2]
          exact detBlocks_eq_of_dirRangeRule hr hab.1 k0 _
        · exact ih (k0 + 1)
    congr 1
    · exact hall _ _ 0 hlev
    · rw [hlev.length_eq, ends_eq_of_dirRangeRule hr htop]
  exact ⟨hvalid, hcanon⟩

private theorem cast_nestedCuts {n m : Nat} (h : n = m) (p : NestedCuts n)
    (hanc : ∀ row ∈ p.rows, row.anchoredZero) :
    ∃ q : NestedCuts m, q.rows.map CutChain.marks = p.rows.map CutChain.marks ∧
      (∀ row ∈ q.rows, row.anchoredZero) := by
  cases h
  exact ⟨p, rfl, hanc⟩

/-- 局部规范塔切点不变性：若规则满足 `DirRangeRule r` 且两交替基底满足 `SameDirRange b1.items b2.items`，
则两者各自任意局部规范塔的原始切点表完全相等。 -/
theorem localCanonical_cuts_eq_of_sameDirRange {r : BlockRule.{u}} (hr : DirRangeRule r)
    {b1 b2 : AltSeq P} (hb : SameDirRange b1.items b2.items)
    (a1 : LocalCanonicalDecomp r .firstSegment b1)
    (a2 : LocalCanonicalDecomp r .firstSegment b2) :
    a1.val.cuts = a2.val.cuts := by
  have hlen : b1.items.length = b2.items.length := sameDirRange_length hb
  have hraw : (Stage.bottom b1).raw = (Stage.bottom b2).raw := by
    simp [Stage.bottom, hlen]
  have hrel := realize_sameDirRange hb hraw a1.val.cuts
  have hreal2 : (realize .firstSegment (Stage.bottom b2) a1.val.cuts).isSome = true := by
    have h1 := a1.val.realized
    change (realize .firstSegment (Stage.bottom b1) a1.val.cuts).isSome = true at h1
    rw [← opt_rel_isSome hrel]
    exact h1
  obtain ⟨part2, hcuts_eq, hanc2⟩ := cast_nestedCuts hlen a1.val.partition a1.val.anchored
  let t1_on_b2 : LevelTower r .firstSegment b2 :=
    ⟨part2, hanc2, hcuts_eq.symm ▸ hreal2⟩
  have heq := tower_valid_canonical_eq_of_sameDirRange hr hb a1.val t1_on_b2 hcuts_eq.symm
  have hcan2 : IsLocalCanonical t1_on_b2 = true := heq.2.symm.trans a1.property.2
  have hsame := sameCuts_of_localCanonical t1_on_b2 a2.val hcan2 a2.property.2
  exact hcuts_eq.symm.trans hsame

end InvariantsUnderRealEndpoints

end Chan.Proofs.RealEndpoints
