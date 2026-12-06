import ChanExplore.ComboGate
import ChanExplore.ComboWellFormed

namespace FM33.ComboGate

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33 (links)
open FM33.Absorb (Cut Row Win sizes mark cutAt splice? openRow confirmedRows dir_next other_dir)
open FM33.Absorb.B (sweep edit reduceB shift rowAt splice_ends sweep_bound sweep_start segmentOfPens_endedBy)
open FM33.Combo (breakPure81 atTime81 winner81 walkB81 traceB81)
open FM33.ComboHull (HullRow attachHull projHull hullOfPens hullOfPens_extrema)
open FM33.Combo.WellFormed (PosInvBase PosInv cutAt_bounds cutAt_even_chain
  sweep_even sweep_chain edit_len edit_even edit_chain)
open FM33.Table2474 (SegRow projRows)
open FM33.Step4 (rawSlice RawSegValid RawValid RawValidAll RawStartOverlap
  segmentOfPens_spec segmentOfPens_raw_of_parts rawValid_of_rawValidAll)
variable {P : Type _} [LinearOrder P]

/-!
# 加门组合候选的结构性质：确定性、良构性、端点对应、`RawValid`、一致域与实际区间

本文件对通用原始笔门 `g : RawGate P` 一次证明确定性、良构性、端点坐标对应与实际区间定理，
并分别实例化到 `ComboGateNext`、`ComboGateBoth` 与对照门 `ComboGateCur`。
-/

/-! ## 一、单步赢家提取引理（对任意 `RawGate` 成立） -/

theorem atTimeGate_props (g : RawGate P) (origPens : List (Pen P)) (pos : Nat → Nat)
    (ps : List (Pen P)) (w : Win P)
    (hat : atTimeGate g origPens pos ps = some w) :
    3 ≤ w.size ∧ w.size % 2 = 1 ∧ w.size + 3 ≤ ps.length ∧
    w.row.seg.firstPen = 0 ∧ w.row.endVertex = w.size ∧
    w.row.seg.endedBy.isSome ∧
    segmentOfPens 0 w.row.seg.endedBy (ps.take w.size) = some w.row.seg ∧
    ∃ (a f : Pen P) (r : SegTermKind) (k : Nat),
      ps.head? = some a ∧
      w.row.seg.a = a ∧
      w.row.seg.endedBy = some r ∧
      g origPens pos w.size r = true ∧
      w.row.confirmIdx = some k ∧
      ps.drop w.size = f :: ps.drop (w.size + 1) ∧
      f.dir ≠ a.dir ∧
      k = ps.length - w.size - 1 ∧
      w.cut.head.start = f.start ∧
      w.cut.head.dir = f.dir ∧
      ((r = .noGap ∧ w.cut.extra ≤ k ∧
          cutAt a.dir f (ps.drop (w.size + 1)) k = some w.cut) ∨
       (r ≠ .noGap ∧ w.cut = ⟨f, 0⟩)) := by
  unfold atTimeGate at hat
  simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure] at hat
  obtain ⟨a, hhead, hfind⟩ := hat
  obtain ⟨n, hn_mem, hcand⟩ := List.exists_of_findSome?_eq_some hfind
  simp only [sizes, List.mem_map, List.mem_range] at hn_mem
  obtain ⟨m, hm_lt, rfl⟩ := hn_mem
  set n := 3 + 2 * m
  simp only [Option.bind_eq_some_iff] at hcand
  obtain ⟨r, hbrk, seg, hseg, hgate_rest⟩ := hcand
  by_cases hgt : g origPens pos n r = true
  · rw [ite_eq_left hgt] at hgate_rest
    simp only [Option.bind_eq_some_iff] at hgate_rest
    obtain ⟨f, haf, hcut_all⟩ := hgate_rest
    set k := (ps.drop n).length - 1
    obtain ⟨htk, hfp, hend⟩ := segmentOfPens_spec hseg
    have hsega : seg.a = a := by
      cases hps : ps with
      | nil => simp [hps] at hhead
      | cons p0 ps0 =>
        rw [hps] at hhead htk; cases hhead
        have h1 : (a :: ps0).take n = a :: ps0.take (n - 1) := by
          have : n = (n - 1) + 1 := by omega
          conv_lhs => rw [this, List.take_succ_cons]
        rw [h1] at htk
        exact (List.cons.inj htk).1.symm
    have hbrk_copy := hbrk
    unfold breakPure81 at hbrk_copy
    cases hlast : (stdFeatureSeq a.dir (featureSeq a.dir (ps.take n))).getLast? with
    | none => simp [hlast] at hbrk_copy
    | some l =>
      rw [hlast] at hbrk_copy
      cases hdrop : ps.drop n with
      | nil => simp [hdrop] at hbrk_copy
      | cons f' r1 =>
        rw [hdrop] at haf; cases haf
        cases r1 with
        | nil => simp [hdrop] at hbrk_copy
        | cons s0 r2 =>
          cases r2 with
          | nil => simp [hdrop] at hbrk_copy
          | cons t0 rest =>
            rw [hdrop] at hbrk_copy
            dsimp only at hbrk_copy
            by_cases hg1 : (f.dir = a.dir || s0.dir ≠ a.dir || t0.dir = a.dir ||
                !decide (overlapsList f.range [s0.range, t0.range])) = true
            · rw [ite_eq_left hg1] at hbrk_copy; contradiction
            have hf_dir : f.dir ≠ a.dir := by intro heq; apply hg1; simp [heq]
            have hlen_drop : (ps.drop n).length = rest.length + 3 := by rw [hdrop]; simp
            have hn3 : n + 3 ≤ ps.length := by simp [List.length_drop] at hlen_drop; omega
            have htail_eq : ps.drop (n + 1) = s0 :: t0 :: rest := by
              have := congrArg List.tail hdrop
              simpa [List.tail_drop] using this
            have hk_eq : k = ps.length - n - 1 := by simp [k, List.length_drop]
            by_cases hr_ng : r = .noGap
            · subst hr_ng
              rw [ite_eq_left rfl] at hcut_all
              simp only [Option.bind_eq_some_iff] at hcut_all
              obtain ⟨c, hc, hw⟩ := hcut_all
              cases hw
              have hc_tail : cutAt a.dir f (ps.drop (n + 1)) k = some c := by
                have : (ps.drop n).tail = ps.drop (n + 1) := List.tail_drop
                rwa [this] at hc
              obtain ⟨hcle, _, hst, hdir⟩ := cutAt_bounds a.dir f (ps.drop (n + 1)) k c hc_tail
              refine ⟨by dsimp; omega, by dsimp; omega, hn3, hfp, rfl, by simp [hend],
                by rw [hend]; exact hseg,
                a, f, .noGap, k, hhead, hsega, hend, hgt, rfl, by rw [hdrop, htail_eq],
                hf_dir, hk_eq, hst, hdir, Or.inl ⟨rfl, hcle, hc_tail⟩⟩
            · rw [ite_eq_right hr_ng] at hcut_all
              simp only [Option.bind_eq_some_iff] at hcut_all
              obtain ⟨c, hc, hw⟩ := hcut_all
              cases hc; cases hw
              refine ⟨by dsimp; omega, by dsimp; omega, hn3, hfp, rfl, by simp [hend],
                by rw [hend]; exact hseg,
                a, f, r, k, hhead, hsega, hend, hgt, rfl, by rw [hdrop, htail_eq],
                hf_dir, hk_eq, rfl, rfl, Or.inr ⟨hr_ng, rfl⟩⟩
  · rw [ite_eq_right hgt] at hgate_rest; simp at hgate_rest

theorem winnerGate_props (g : RawGate P) (origPens : List (Pen P)) (pos : Nat → Nat)
    (ps : List (Pen P)) (w : Win P)
    (hw : winnerGate g origPens pos ps = some w) :
    3 ≤ w.size ∧ w.size % 2 = 1 ∧ w.size + 3 ≤ ps.length ∧
    w.row.seg.firstPen = 0 ∧ w.row.endVertex = w.size ∧
    w.row.seg.endedBy.isSome ∧
    segmentOfPens 0 w.row.seg.endedBy (ps.take w.size) = some w.row.seg ∧
    ∃ (a f : Pen P) (r : SegTermKind) (k : Nat),
      ps.head? = some a ∧
      w.row.seg.a = a ∧
      w.row.seg.endedBy = some r ∧
      g origPens pos w.size r = true ∧
      w.row.confirmIdx = some k ∧
      ps.drop w.size = f :: ps.drop (w.size + 1) ∧
      f.dir ≠ a.dir ∧
      k ≤ ps.length - w.size - 1 ∧
      w.cut.head.start = f.start ∧
      w.cut.head.dir = f.dir ∧
      ((r = .noGap ∧ w.cut.extra ≤ k ∧
          cutAt a.dir f (ps.drop (w.size + 1)) k = some w.cut) ∨
       (r ≠ .noGap ∧ w.cut = ⟨f, 0⟩)) := by
  obtain ⟨t, ht_le, hat, _⟩ := (FM33.Stable.inits_clock ps (atTimeGate g origPens pos) w).mp hw
  obtain ⟨h3, hodd, hn3, hfp, hev, hsome, hseg, a, f, r, k, hhead, hsega, hend, hgt,
    hci, hdrop_t, hfdir, hkeq, hst, hdir, hcut⟩ := atTimeGate_props g origPens pos (ps.take t) w hat
  have ht_len : (ps.take t).length = t := List.length_take_of_le ht_le
  have hwt_le : w.size ≤ t := by omega
  have htk_eq : (ps.take t).take w.size = ps.take w.size := by
    rw [List.take_take, Nat.min_eq_left hwt_le]
  rw [htk_eq] at hseg
  have hps_head : ps.head? = some a := by
    have : (ps.take t)[0]? = some a := by simpa [List.head?_eq_getElem?] using hhead
    rw [List.getElem?_take_of_lt (by omega)] at this
    simpa [List.head?_eq_getElem?] using this
  have hdrop_ps : ps.drop w.size = f :: ps.drop (w.size + 1) := by
    have h1 : (ps.drop w.size).take (t - w.size) = f :: (ps.take t).drop (w.size + 1) := by
      simpa [List.drop_take] using hdrop_t
    cases hd : ps.drop w.size with
    | nil => simp [hd] at h1
    | cons f0 rest0 =>
      rw [hd] at h1
      have hsub : t - w.size = (t - w.size - 1) + 1 := by omega
      rw [hsub, List.take_succ_cons] at h1
      have hf0 : f0 = f := (List.cons.inj h1).1
      subst hf0
      have hrest0 : rest0 = ps.drop (w.size + 1) := by
        have := congrArg List.tail hd
        simpa [List.tail_drop] using this.symm
      rw [hrest0]
  have htail_take : (ps.take t).drop (w.size + 1) = (ps.drop (w.size + 1)).take k := by
    rw [List.drop_take]; congr 1; omega
  refine ⟨h3, hodd, by omega, hfp, hev, hsome, hseg, a, f, r, k, hps_head, hsega, hend, hgt,
    hci, hdrop_ps, hfdir, by omega, hst, hdir, ?_⟩
  rcases hcut with ⟨hng, hle, hct⟩ | hother
  · left
    refine ⟨hng, hle, ?_⟩
    exact FM33.Absorb.B.cutAt_take_eq a.dir f (ps.drop (w.size + 1)) k w.cut (htail_take ▸ hct)
  · right; exact hother

theorem reduceB_len_step_gate (g : RawGate P) (origPens : List (Pen P)) (pos : Nat → Nat)
    (ps : List (Pen P)) (w : Win P)
    (hw : winnerGate g origPens pos ps = some w) :
    let k := w.row.confirmIdx.getD 0
    let res := reduceB w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))
    res.1.length + w.size + w.cut.extra + res.2 = ps.length ∧
    res.1.length + 3 ≤ ps.length := by
  obtain ⟨h3, _, hn3, _, _, _, _, _, _, r, k, _, _, hend, _, hci, _, _, hkle, _, _, hcut⟩ :=
    winnerGate_props g origPens pos ps w hw
  dsimp only
  rw [hci, Option.getD_some, hend]
  rcases hcut with ⟨rfl, hcle, _⟩ | ⟨hne, hceq⟩
  · simp only [reduceB, ite_true]
    have hlen := edit_len (k - w.cut.extra) (w.cut.apply (ps.drop (w.size + 1)))
    simp only [Cut.apply, List.length_cons, List.length_drop] at hlen ⊢
    omega
  · have hne' : some r ≠ some .noGap := fun h => hne (Option.some.inj h)
    simp only [reduceB, ite_eq_right hne', hceq, Cut.apply, List.drop_zero, List.length_cons, List.length_drop]
    omega

/-! ## 二、B.4 确定性与燃料无关性（对任意门成立） -/

theorem walkGate_fuel_indep (g : RawGate P) (origPens : List (Pen P)) (pos : Nat → Nat)
    (ps : List (Pen P)) (f₁ f₂ : Nat)
    (h₁ : ps.length ≤ f₁) (h₂ : ps.length ≤ f₂) :
    walkGate g origPens pos ps f₁ = walkGate g origPens pos ps f₂ := by
  induction f₁ generalizing pos ps f₂ with
  | zero =>
    have hnil : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    cases f₂ with
    | zero => rfl
    | succ _ => simp [walkGate, winnerGate, atTimeGate, openRow, sizes]
  | succ f₁ ih =>
    cases f₂ with
    | zero =>
      have hnil : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      simp [walkGate, winnerGate, atTimeGate, openRow, sizes]
    | succ f₂ =>
      simp only [walkGate]
      cases hw : winnerGate g origPens pos ps with
      | none => rfl
      | some w =>
        have hstep := (reduceB_len_step_gate g origPens pos ps w hw).2
        dsimp only
        congr 1
        exact ih _ (reduceB w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (ps.drop (w.size + 1))).1
          f₂ (by omega) (by omega)

theorem comboGate_deterministic (g : RawGate P) (origPens : List (Pen P)) (start fuel : Nat)
    (hf : (origPens.drop start).length ≤ fuel) :
    walkGate g origPens (start + ·) (origPens.drop start) fuel = traceGate g origPens start :=
  walkGate_fuel_indep g origPens (start + ·) (origPens.drop start) fuel (origPens.drop start).length hf (le_refl _)

theorem comboGateNext_deterministic (origPens : List (Pen P)) (start fuel : Nat)
    (hf : (origPens.drop start).length ≤ fuel) :
    walkGate gateNext origPens (start + ·) (origPens.drop start) fuel = traceGateNext origPens start :=
  comboGate_deterministic gateNext origPens start fuel hf

theorem comboGateBoth_deterministic (origPens : List (Pen P)) (start fuel : Nat)
    (hf : (origPens.drop start).length ≤ fuel) :
    walkGate gateBoth origPens (start + ·) (origPens.drop start) fuel = traceGateBoth origPens start :=
  comboGate_deterministic gateBoth origPens start fuel hf

theorem comboGateCur_deterministic (origPens : List (Pen P)) (start fuel : Nat)
    (hf : (origPens.drop start).length ≤ fuel) :
    walkGate gateCur origPens (start + ·) (origPens.drop start) fuel = traceGateCur origPens start :=
  comboGate_deterministic gateCur origPens start fuel hf

/-! ## 三、B.4 良构性（对任意门成立，复用第二步不变式结构） -/

private theorem posInvBase_shift' {pensLen psLen n e j h qsLen : Nat} {pos : Nat → Nat}
    (hp : PosInvBase pensLen pos psLen)
    (hlen : qsLen + n + e + h = psLen)
    (hmid : (e = 0 ∧ h = 0) ∨ e + j ≤ psLen - n) :
    PosInvBase pensLen (shift pos n e j h) qsLen := by
  have hmap_le : ∀ v, v ≤ qsLen →
      n + v + (if 0 < v then e else 0) + (if j < v then h else 0) ≤ psLen := by
    intro v hv
    rcases hmid with ⟨rfl, rfl⟩ | hej
    · simp; omega
    · by_cases hv0 : 0 < v
      · by_cases hvj : j < v
        · simp only [hv0, hvj, ite_true]; omega
        · simp only [hv0, hvj, ite_true, ite_false]; omega
      · simp only [hv0, ite_false]
        have hvz : v = 0 := by omega
        subst hvz; simp; omega
  refine ⟨?_, ?_⟩
  · intro u v huv hv
    dsimp only [shift]
    set gu := n + u + (if 0 < u then e else 0) + (if j < u then h else 0)
    set gv := n + v + (if 0 < v then e else 0) + (if j < v then h else 0)
    have hguv : gu + (v - u) ≤ gv := by dsimp only [gu, gv]; split_ifs <;> omega
    have h1 := hp.step gu gv (by omega) (hmap_le v hv)
    omega
  · intro v hv
    exact hp.bound _ (hmap_le v hv)

private theorem posInv_shift' {pensLen psLen n e j h qsLen : Nat} {pos : Nat → Nat}
    (hp : PosInv pensLen pos psLen)
    (hlen : qsLen + n + e + h = psLen)
    (hmid : (e = 0 ∧ h = 0) ∨ e + j ≤ psLen - n)
    (he : e % 2 = 0) (hh : h % 2 = 0) :
    PosInv pensLen (shift pos n e j h) qsLen := by
  have hbase := posInvBase_shift' hp.toPosInvBase hlen hmid
  refine ⟨hbase, ?_⟩
  intro v hv
  dsimp only [shift]
  set g0 := n + 0 + (if 0 < 0 then e else 0) + (if j < 0 then h else 0)
  set gv := n + v + (if 0 < v then e else 0) + (if j < v then h else 0)
  have hg0 : g0 = n := by simp [g0]
  have hgv_le : gv ≤ psLen := by
    rcases hmid with ⟨rfl, rfl⟩ | hej
    · dsimp only [gv]; simp; omega
    · dsimp only [gv]; split_ifs <;> omega
  have hstep1 := hp.step 0 g0 (Nat.zero_le _) (by omega)
  have hstep2 := hp.step g0 gv (by dsimp only [g0, gv]; split_ifs <;> omega) hgv_le
  have hp0 := hp.parity g0 (by omega)
  have hpv := hp.parity gv hgv_le
  have hdiff : (gv - g0) % 2 = v % 2 := by rw [hg0]; dsimp only [gv]; split_ifs <;> omega
  omega

private theorem openRow_props' (ps : List (Pen P)) (r : Row P)
    (ho : openRow 0 0 ps = some r) :
    3 ≤ r.endVertex ∧ r.endVertex % 2 = 1 ∧ r.endVertex ≤ ps.length ∧
    r.seg.firstPen = 0 ∧ r.seg.endedBy = none ∧
    segmentOfPens 0 none (ps.take r.endVertex) = some r.seg ∧
    ∃ a, ps.head? = some a ∧ r.seg.a = a := by
  unfold openRow at ho
  obtain ⟨n, hn_mem, hmap⟩ := List.exists_of_findSome?_eq_some ho
  simp only [List.mem_reverse, sizes, List.mem_map, List.mem_range] at hn_mem
  obtain ⟨m, hm_lt, rfl⟩ := hn_mem
  obtain ⟨seg, hseg, rfl⟩ := Option.map_eq_some_iff.mp hmap
  set n := 3 + 2 * m
  have hn_le : n ≤ ps.length := by omega
  obtain ⟨htk, hfp, hend⟩ := segmentOfPens_spec hseg
  cases hps : ps with
  | nil => rw [hps] at hn_le; simp only [n, List.length_nil] at hn_le; omega
  | cons a ps0 =>
    have hsega : seg.a = a := by
      have h1 : (a :: ps0).take n = a :: ps0.take (n - 1) := by
        have : n = (n - 1) + 1 := by omega
        conv_lhs => rw [this, List.take_succ_cons]
      rw [hps, h1] at htk
      exact (List.cons.inj htk).1.symm
    exact ⟨by dsimp; omega, by dsimp; omega, by simpa [hps] using hn_le, hfp, hend,
      by simpa [hps] using hseg, a, rfl, hsega⟩

theorem walkGate_wellformed_base (g : RawGate P) (origPens : List (Pen P)) (pos : Nat → Nat)
    (ps : List (Pen P)) (fuel : Nat)
    (hp : PosInvBase origPens.length pos ps.length) :
    let rs := walkGate g origPens pos ps fuel
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      pos 0 ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧ r.endVertex ≤ origPens.length) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = pos 0) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome) := by
  induction fuel generalizing pos ps with
  | zero => simp [walkGate]
  | succ f ih =>
    simp only [walkGate]
    cases hw : winnerGate g origPens pos ps with
    | none =>
      cases ho : openRow 0 0 ps with
      | none => simp
      | some r =>
        obtain ⟨h3, _, hle, _, _, _, _⟩ := openRow_props' ps r ho
        have hstep := hp.step 0 r.endVertex (Nat.zero_le _) hle
        have hbd := hp.bound r.endVertex hle
        simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton,
          List.isChain_singleton, List.head?_cons, Option.mem_def, Option.some.injEq,
          List.dropLast_singleton, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        refine ⟨?_, trivial, ?_⟩
        · rintro _ rfl
          have heven := r.seg.evenTail
          simp only [rowAt]
          exact ⟨by omega, by omega, le_rfl, by omega, hbd⟩
        · rintro _ rfl; rfl
    | some w =>
      obtain ⟨h3, _, hn3, _, hev, hsome, _, _, _, r0, k, _, _, hend, _, hci, _, _, hkle, _, _, hcut⟩ :=
        winnerGate_props g origPens pos ps w hw
      have hlen := reduceB_len_step_gate g origPens pos ps w hw
      dsimp only at hlen
      simp only [hci, Option.getD_some] at hlen ⊢
      set qs := (reduceB w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))).1
      set h := (reduceB w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))).2
      have hmid : (w.cut.extra = 0 ∧ h = 0) ∨ w.cut.extra + (k - w.cut.extra) ≤ ps.length - w.size := by
        rcases hcut with ⟨_, hcle, _⟩ | ⟨hne, hceq⟩
        · right; omega
        · left
          have hne' : w.row.seg.endedBy ≠ some .noGap := by rw [hend]; intro h0; exact hne (Option.some.inj h0)
          exact ⟨by rw [hceq], by simp only [h, reduceB, ite_eq_right hne']⟩
      have hp' := posInvBase_shift' hp hlen.1 hmid
      have hshift0 : shift pos w.size w.cut.extra (k - w.cut.extra) h 0 = pos w.size := by simp [shift]
      have hrec := ih (shift pos w.size w.cut.extra (k - w.cut.extra) h) qs hp'
      dsimp only at hrec
      obtain ⟨hall_tl, hch_tl, hhd_tl, hdl_tl⟩ := hrec
      have hstep0 : pos 0 + w.size ≤ pos w.size := by simpa using hp.step 0 w.size (Nat.zero_le _) (by omega)
      have hbd0 : pos w.size ≤ origPens.length := hp.bound w.size (by omega)
      have hhd_eq : (rowAt pos w.row).seg.firstPen = pos 0 ∧ (rowAt pos w.row).endVertex = pos w.size := by
        simp [rowAt, hev]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hmem
        · have heven := w.row.seg.evenTail
          refine ⟨by dsimp [rowAt]; omega, by dsimp [rowAt]; omega, by simp [rowAt],
            by rw [hhd_eq.1, hhd_eq.2]; omega, by rw [hhd_eq.2]; exact hbd0⟩
        · obtain ⟨ha, hb, hc, hd, he⟩ := hall_tl r hmem
          rw [hshift0] at hc
          exact ⟨ha, hb, by omega, hd, he⟩
      · cases htl : walkGate g origPens (shift pos w.size w.cut.extra (k - w.cut.extra) h) qs f with
        | nil => simp
        | cons r2 rs2 =>
          rw [htl] at hch_tl hhd_tl
          have hr2_fp : r2.seg.firstPen = pos w.size := by rw [← hshift0]; exact hhd_tl r2 (by simp)
          exact List.isChain_cons_cons.mpr ⟨by rw [hhd_eq.2, hr2_fp], hch_tl⟩
      · intro r hr
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hr
        subst hr; exact hhd_eq.1
      · intro r hr
        cases htl : walkGate g origPens (shift pos w.size w.cut.extra (k - w.cut.extra) h) qs f with
        | nil => simp [htl] at hr
        | cons r2 rs2 =>
          rw [htl] at hr hdl_tl
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil r2 rs2), List.mem_cons] at hr
          rcases hr with rfl | hmem
          · simpa [rowAt] using hsome
          · exact hdl_tl r hmem

theorem walkGate_wellformed_chain (g : RawGate P) (origPens : List (Pen P)) (pos : Nat → Nat)
    (ps : List (Pen P)) (fuel : Nat)
    (ch : ps.IsChain links) (hp : PosInv origPens.length pos ps.length) :
    let rs := walkGate g origPens pos ps fuel
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      pos 0 ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧
      (r.endVertex - r.seg.firstPen) % 2 = 1 ∧ r.endVertex ≤ origPens.length) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen ∧ r₁.seg.a.dir ≠ r₂.seg.a.dir) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = pos 0 ∧ ps.head?.map Pen.dir = some r.seg.a.dir) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome) := by
  induction fuel generalizing pos ps with
  | zero => simp [walkGate]
  | succ f ih =>
    simp only [walkGate]
    cases hw : winnerGate g origPens pos ps with
    | none =>
      cases ho : openRow 0 0 ps with
      | none => simp
      | some r =>
        obtain ⟨h3, hodd, hle, _, _, _, a, hhead, hsega⟩ := openRow_props' ps r ho
        have hstep := hp.step 0 r.endVertex (Nat.zero_le _) hle
        have hbd := hp.bound r.endVertex hle
        have hpar := hp.parity r.endVertex hle
        simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton,
          List.isChain_singleton, List.head?_cons, Option.mem_def, Option.some.injEq,
          List.dropLast_singleton, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        refine ⟨?_, trivial, ?_⟩
        · rintro _ rfl
          have heven := r.seg.evenTail
          simp only [rowAt]
          exact ⟨by omega, by omega, le_rfl, by omega, by omega, hbd⟩
        · rintro _ rfl; exact ⟨rfl, by simp [rowAt, hhead, hsega]⟩
    | some w =>
      obtain ⟨h3, hodd, hn3, _, hev, hsome, _, a, f0, r0, k, hhead, hsega, hend, _, hci, hdrop,
        hfdir, hkle, hst, _, hcut⟩ := winnerGate_props g origPens pos ps w hw
      have hlen := reduceB_len_step_gate g origPens pos ps w hw
      dsimp only at hlen
      simp only [hci, Option.getD_some] at hlen ⊢
      set qs := (reduceB w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))).1
      set h := (reduceB w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))).2
      have hch_f : (f0 :: ps.drop (w.size + 1)).IsChain links := hdrop ▸ ch.drop w.size
      have ⟨he_even, hh_even, hch_qs, hqs_dir, hmid⟩ :
          w.cut.extra % 2 = 0 ∧ h % 2 = 0 ∧ qs.IsChain links ∧
          qs.head?.map Pen.dir = some f0.dir ∧
          ((w.cut.extra = 0 ∧ h = 0) ∨ w.cut.extra + (k - w.cut.extra) ≤ ps.length - w.size) := by
        rcases hcut with ⟨rfl, hcle, hct⟩ | ⟨hne, hceq⟩
        · obtain ⟨he2, hch_app⟩ := cutAt_even_chain a.dir f0 (ps.drop (w.size + 1)) k w.cut hch_f hfdir hct
          obtain ⟨hch_ed, hhd_ed⟩ := edit_chain (k - w.cut.extra) (w.cut.apply (ps.drop (w.size + 1))) hch_app
          have hhd_dir : qs.head?.map Pen.dir = some f0.dir := by
            have h1 : qs.head?.map Pen.start = some f0.start := by
              simpa [qs, reduceB, hend, Cut.apply, hst] using hhd_ed
            have h2 := congrArg (Option.map (fun (s : RetainedFractal P) =>
              if s.pivot.kind = .bottom then Dir.up else Dir.down)) h1
            simpa [Option.map_map, Function.comp_def, Pen.dir] using h2
          exact ⟨he2, by simpa [h, reduceB, hend] using edit_even (k - w.cut.extra) _,
            by simpa [qs, reduceB, hend] using hch_ed, hhd_dir, Or.inr (by omega)⟩
        · have hne' : w.row.seg.endedBy ≠ some .noGap := by rw [hend]; intro h0; exact hne (Option.some.inj h0)
          have hqs_eq : qs = f0 :: ps.drop (w.size + 1) := by
            simp [qs, reduceB, ite_eq_right hne', hceq, Cut.apply]
          have hh_eq : h = 0 := by simp [h, reduceB, ite_eq_right hne']
          exact ⟨by simp [hceq], by simp [hh_eq], hqs_eq ▸ hch_f, by simp [hqs_eq],
            Or.inl ⟨by simp [hceq], hh_eq⟩⟩
      have hp' := posInv_shift' hp hlen.1 hmid he_even hh_even
      have hshift0 : shift pos w.size w.cut.extra (k - w.cut.extra) h 0 = pos w.size := by simp [shift]
      have hrec := ih (shift pos w.size w.cut.extra (k - w.cut.extra) h) qs hch_qs hp'
      dsimp only at hrec
      obtain ⟨hall_tl, hch_tl, hhd_tl, hdl_tl⟩ := hrec
      have hstep0 : pos 0 + w.size ≤ pos w.size := by simpa using hp.step 0 w.size (Nat.zero_le _) (by omega)
      have hbd0 : pos w.size ≤ origPens.length := hp.bound w.size (by omega)
      have hpar0 : (pos w.size - pos 0) % 2 = 1 := by have := hp.parity w.size (by omega); omega
      have hhd_eq : (rowAt pos w.row).seg.firstPen = pos 0 ∧ (rowAt pos w.row).endVertex = pos w.size := by
        simp [rowAt, hev]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hmem
        · have heven := w.row.seg.evenTail
          refine ⟨by dsimp [rowAt]; omega, by dsimp [rowAt]; omega, by simp [rowAt],
            by rw [hhd_eq.1, hhd_eq.2]; omega,
            by rw [hhd_eq.1, hhd_eq.2]; exact hpar0, by rw [hhd_eq.2]; exact hbd0⟩
        · obtain ⟨ha, hb, hc, hd, he, hf'⟩ := hall_tl r hmem
          rw [hshift0] at hc
          exact ⟨ha, hb, by omega, hd, he, hf'⟩
      · cases htl : walkGate g origPens (shift pos w.size w.cut.extra (k - w.cut.extra) h) qs f with
        | nil => simp
        | cons r2 rs2 =>
          rw [htl] at hch_tl hhd_tl
          obtain ⟨hr2_fp, hr2_dir⟩ := hhd_tl r2 (by simp)
          rw [hshift0] at hr2_fp
          rw [hqs_dir] at hr2_dir
          have hr2_dir_eq : r2.seg.a.dir = f0.dir := (Option.some.inj hr2_dir).symm
          exact List.isChain_cons_cons.mpr ⟨⟨by rw [hhd_eq.2, hr2_fp],
            by simp only [rowAt, hsega, hr2_dir_eq]; exact hfdir.symm⟩, hch_tl⟩
      · intro r hr
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hr
        subst hr
        exact ⟨hhd_eq.1, by simp [rowAt, hhead, hsega]⟩
      · intro r hr
        cases htl : walkGate g origPens (shift pos w.size w.cut.extra (k - w.cut.extra) h) qs f with
        | nil => simp [htl] at hr
        | cons r2 rs2 =>
          rw [htl] at hr hdl_tl
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil r2 rs2), List.mem_cons] at hr
          rcases hr with rfl | hmem
          · simpa [rowAt] using hsome
          · exact hdl_tl r hmem

theorem comboGate_wellformed_uncond (g : RawGate P) (origPens : List (Pen P)) (start : Nat)
    (hstart : start ≤ origPens.length) :
    let rs := traceGate g origPens start
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      start ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧ r.endVertex ≤ origPens.length) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = start) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome) := by
  have hp : PosInvBase origPens.length (start + ·) (origPens.drop start).length :=
    ⟨fun u v huv _ => by omega, fun v hv => by simp [List.length_drop] at hv; omega⟩
  simpa [traceGate] using walkGate_wellformed_base g origPens (start + ·) (origPens.drop start)
    (origPens.drop start).length hp

theorem comboGate_wellformed (g : RawGate P) (origPens : List (Pen P)) (start : Nat)
    (ch : origPens.IsChain links) (hstart : start ≤ origPens.length) :
    let rs := traceGate g origPens start
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      start ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧
      (r.endVertex - r.seg.firstPen) % 2 = 1 ∧ r.endVertex ≤ origPens.length) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen ∧ r₁.seg.a.dir ≠ r₂.seg.a.dir) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = start) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome) := by
  have hp : PosInv origPens.length (start + ·) (origPens.drop start).length :=
    ⟨⟨fun u v huv _ => by omega, fun v hv => by simp [List.length_drop] at hv; omega⟩,
     fun v _ => by simp⟩
  have h := walkGate_wellformed_chain g origPens (start + ·) (origPens.drop start)
    (origPens.drop start).length (ch.drop start) hp
  exact ⟨h.1, h.2.1, fun r hr => (h.2.2.1 r hr).1, h.2.2.2⟩

theorem comboGateNext_wellformed (origPens : List (Pen P)) (start : Nat)
    (ch : origPens.IsChain links) (hstart : start ≤ origPens.length) :
    let rs := traceGateNext origPens start
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      start ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧
      (r.endVertex - r.seg.firstPen) % 2 = 1 ∧ r.endVertex ≤ origPens.length) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen ∧ r₁.seg.a.dir ≠ r₂.seg.a.dir) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = start) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome) :=
  comboGate_wellformed gateNext origPens start ch hstart

theorem comboGateBoth_wellformed (origPens : List (Pen P)) (start : Nat)
    (ch : origPens.IsChain links) (hstart : start ≤ origPens.length) :
    let rs := traceGateBoth origPens start
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      start ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧
      (r.endVertex - r.seg.firstPen) % 2 = 1 ∧ r.endVertex ≤ origPens.length) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen ∧ r₁.seg.a.dir ≠ r₂.seg.a.dir) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = start) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome) :=
  comboGate_wellformed gateBoth origPens start ch hstart

theorem comboGateCur_wellformed (origPens : List (Pen P)) (start : Nat)
    (ch : origPens.IsChain links) (hstart : start ≤ origPens.length) :
    let rs := traceGateCur origPens start
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      start ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧
      (r.endVertex - r.seg.firstPen) % 2 = 1 ∧ r.endVertex ≤ origPens.length) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen ∧ r₁.seg.a.dir ≠ r₂.seg.a.dir) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = start) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome) :=
  comboGate_wellformed gateCur origPens start ch hstart

/-! ## 四、工作笔与原始笔精确端点对应不变式与 B.2 `RawValid` 定理 -/

/-- 工作笔列 `ps` 与原始笔列 `origPens` 经映射 `pos` 之间的逐笔端点对应不变式：
每根工作笔 `ps[i]` 的起分型等于原始笔 `origPens[pos i]` 的起分型，
止分型枢轴等于原始笔 `origPens[pos (i + 1) - 1]` 的止分型枢轴。 -/
structure PenMapInv (origPens : List (Pen P)) (pos : Nat → Nat) (ps : List (Pen P)) : Prop
    extends PosInv origPens.length pos ps.length where
  mapStart : ∀ i p, ps[i]? = some p → ∀ q, origPens[pos i]? = some q → p.start = q.start
  mapStop  : ∀ i p, ps[i]? = some p → ∀ q, origPens[pos (i + 1) - 1]? = some q →
    p.stop.pivot = q.stop.pivot

private theorem sweep_stop_pivot (a : Pen P) (xs : List (Pen P)) :
    ∃ p, (a :: xs)[(sweep a xs).extra]? = some p ∧ (sweep a xs).head.stop.pivot = p.stop.pivot := by
  induction xs using List.twoStepInduction generalizing a with
  | nil => exact ⟨a, rfl, rfl⟩
  | singleton x => exact ⟨a, rfl, rfl⟩
  | cons_cons x b bs ih _ =>
    unfold sweep
    split
    · split
      · rename_i g hsp
        obtain ⟨p, hget, hpiv⟩ := ih g
        obtain ⟨_, hstop⟩ := splice_ends hsp
        cases he : (sweep g bs).extra with
        | zero =>
          rw [he] at hget
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst p
          exact ⟨b, by simp [he], hpiv.trans hstop⟩
        | succ m =>
          rw [he] at hget
          simp only [List.getElem?_cons_succ] at hget
          exact ⟨p, by simp [he, hget], hpiv⟩
      · exact ⟨a, rfl, rfl⟩
    · exact ⟨a, rfl, rfl⟩

private theorem cutAt_stop_pivot {d : Dir} {f : Pen P} {xs : List (Pen P)} {k : Nat} {c : Cut P}
    (hc : cutAt d f xs k = some c) :
    ∃ p, (f :: xs)[c.extra]? = some p ∧ c.head.stop.pivot = p.stop.pivot := by
  unfold cutAt at hc
  generalize hj : mark d f.start.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k) = j at hc
  by_cases hz : j = 0
  · subst hz
    simp only [ite_true, Pure.pure] at hc
    cases hc
    exact ⟨f, rfl, rfl⟩
  · simp only [hz, ite_false, Bind.bind, Option.bind_eq_some_iff, Pure.pure] at hc
    obtain ⟨p, hget, g, hsp, hceq⟩ := hc
    cases hceq
    exact ⟨p, hget, (splice_ends hsp).2⟩

private theorem edit_get_endpoints (j : Nat) (as : List (Pen P)) :
    let (bs, h) := edit j as
    ∀ v p, bs[v]? = some p →
      (∃ q, as[v + (if j < v then h else 0)]? = some q ∧ p.start = q.start) ∧
      (∃ q, as[v + (if j < v + 1 then h else 0)]? = some q ∧ p.stop.pivot = q.stop.pivot) := by
  induction j generalizing as with
  | zero =>
    cases as with
    | nil => intro v p hp; simp at hp
    | cons a xs =>
      intro v p hp
      simp only [Cut.apply] at hp ⊢
      cases v with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
        subst p
        obtain ⟨q, hq, hstop⟩ := sweep_stop_pivot a xs
        exact ⟨⟨a, rfl, sweep_start a xs⟩, ⟨q, by simpa using hq, hstop⟩⟩
      | succ v' =>
        simp only [List.getElem?_cons_succ, List.getElem?_drop] at hp
        have hpos1 : 0 < v' + 1 := by omega
        have hpos2 : 0 < v' + 1 + 1 := by omega
        simp only [hpos1, hpos2, ite_true]
        have hidx : v' + 1 + (sweep a xs).extra = ((sweep a xs).extra + v') + 1 := by omega
        rw [hidx, List.getElem?_cons_succ]
        exact ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
  | succ j ih =>
    cases as with
    | nil => intro v p hp; simp at hp
    | cons a xs =>
      intro v p hp
      cases v with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
        subst p
        have h1 : ¬ (j + 1 < 0) := by omega
        have h2 : ¬ (j + 1 < 1) := by omega
        simp only [h1, h2, ite_false]
        exact ⟨⟨a, rfl, rfl⟩, ⟨a, rfl, rfl⟩⟩
      | succ v' =>
        simp only [List.getElem?_cons_succ] at hp
        obtain ⟨⟨q1, hq1, hs1⟩, ⟨q2, hq2, hs2⟩⟩ := ih xs v' p hp
        have hlt1 : (j + 1 < v' + 1) ↔ (j < v') := by omega
        have hlt2 : (j + 1 < v' + 1 + 1) ↔ (j < v' + 1) := by omega
        have heq1 : v' + 1 + (if j + 1 < v' + 1 then (edit j xs).2 else 0) =
            (v' + (if j < v' then (edit j xs).2 else 0)) + 1 := by split_ifs <;> omega
        have heq2 : v' + 1 + (if j + 1 < v' + 1 + 1 then (edit j xs).2 else 0) =
            (v' + (if j < v' + 1 then (edit j xs).2 else 0)) + 1 := by split_ifs <;> omega
        rw [heq1, heq2, List.getElem?_cons_succ, List.getElem?_cons_succ]
        exact ⟨⟨q1, hq1, hs1⟩, ⟨q2, hq2, hs2⟩⟩

private theorem penMapInv_reduceB {origPens ps : List (Pen P)} {pos : Nat → Nat}
    {a f0 : Pen P} {n k : Nat} {r : SegTermKind} {c : Cut P}
    (hm : PenMapInv origPens pos ps)
    (hch_f : (f0 :: ps.drop (n + 1)).IsChain links)
    (hdrop : ps.drop n = f0 :: ps.drop (n + 1))
    (hfdir : f0.dir ≠ a.dir)
    (hn3 : n + 3 ≤ ps.length)
    (hkle : k ≤ ps.length - n - 1)
    (hcut : (r = .noGap ∧ c.extra ≤ k ∧ cutAt a.dir f0 (ps.drop (n + 1)) k = some c) ∨
            (r ≠ .noGap ∧ c = ⟨f0, 0⟩)) :
    let (qs, h) := reduceB c (some r) k (ps.drop (n + 1))
    PenMapInv origPens (shift pos n c.extra (k - c.extra) h) qs := by
  set xs := ps.drop (n + 1)
  have hlen_xs : xs.length = ps.length - (n + 1) := List.length_drop
  have ⟨hce_even, hce_le, hce_st, hce_stop, hh_even, hlen_eq, hmid⟩ :
      c.extra % 2 = 0 ∧ c.extra ≤ xs.length ∧ c.head.start = f0.start ∧
      (∃ p, (f0 :: xs)[c.extra]? = some p ∧ c.head.stop.pivot = p.stop.pivot) ∧
      (reduceB c (some r) k xs).2 % 2 = 0 ∧
      (reduceB c (some r) k xs).1.length + n + c.extra + (reduceB c (some r) k xs).2 = ps.length ∧
      ((c.extra = 0 ∧ (reduceB c (some r) k xs).2 = 0) ∨ c.extra + (k - c.extra) ≤ ps.length - n) := by
    rcases hcut with ⟨rfl, hcle, hct⟩ | ⟨hne, rfl⟩
    · obtain ⟨he2, _⟩ := cutAt_even_chain a.dir f0 xs k c hch_f hfdir hct
      obtain ⟨_, _, hst, _⟩ := cutAt_bounds a.dir f0 xs k c hct
      have hstp := cutAt_stop_pivot hct
      have hed_len := edit_len (k - c.extra) (c.apply xs)
      simp only [Cut.apply, List.length_cons, List.length_drop] at hed_len
      have hce_xs : c.extra ≤ xs.length := by omega
      refine ⟨he2, hce_xs, hst, hstp,
        by simpa [reduceB] using edit_even (k - c.extra) (c.apply xs),
        by
          simp only [reduceB, ite_true]
          have : (edit (k - c.extra) (c.apply xs)).1.length + (edit (k - c.extra) (c.apply xs)).2 =
              xs.length - c.extra + 1 := hed_len
          omega,
        Or.inr (by omega)⟩
    · refine ⟨rfl, Nat.zero_le _, rfl, ⟨f0, rfl, rfl⟩,
        by simp [reduceB, hne],
        by simp only [reduceB, hne, Option.some.injEq, ite_false, Cut.apply, List.drop_zero, List.length_cons]; omega,
        Or.inl ⟨rfl, by simp [reduceB, hne]⟩⟩
  have hpos' : PosInv origPens.length (shift pos n c.extra (k - c.extra) (reduceB c (some r) k xs).2)
      (reduceB c (some r) k xs).1.length :=
    posInv_shift' hm.toPosInv hlen_eq hmid hce_even hh_even
  have hf0_at : ∀ u, (f0 :: xs)[u]? = ps[n + u]? := by
    intro u
    have h1 : (ps.drop n)[u]? = ps[n + u]? := List.getElem?_drop
    rw [← hdrop, h1]
  have happ_end : ∀ u p, (c.apply xs)[u]? = some p →
      (∃ q, ps[n + u + (if 0 < u then c.extra else 0)]? = some q ∧ p.start = q.start) ∧
      (∃ q, ps[n + u + c.extra]? = some q ∧ p.stop.pivot = q.stop.pivot) := by
    intro u p hp
    simp only [Cut.apply] at hp
    cases u with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
      subst p
      obtain ⟨q2, hq2, hstop2⟩ := hce_stop
      rw [hf0_at] at hq2
      refine ⟨⟨f0, by simpa using (hf0_at 0).symm, hce_st⟩, ⟨q2, by simpa using hq2, hstop2⟩⟩
    | succ u' =>
      simp only [List.getElem?_cons_succ, List.getElem?_drop] at hp
      have hpos_u : 0 < u' + 1 := by omega
      simp only [hpos_u, ite_true]
      have hget_ps : ps[n + (u' + 1) + c.extra]? = some p := by
        have h1 : xs[c.extra + u']? = ps[(n + 1) + (c.extra + u')]? := List.getElem?_drop
        rw [hp] at h1
        simpa [show (n + 1) + (c.extra + u') = n + (u' + 1) + c.extra by omega] using h1.symm
      exact ⟨⟨p, hget_ps, rfl⟩, ⟨p, hget_ps, rfl⟩⟩
  refine ⟨hpos', ?_, ?_⟩
  · intro i p hp q hq
    have ⟨p1, hp1, hst1⟩ :
        ∃ p1, ps[n + i + (if 0 < i then c.extra else 0) +
          (if k - c.extra < i then (reduceB c (some r) k xs).2 else 0)]? = some p1 ∧ p.start = p1.start := by
      rcases hcut with ⟨rfl, _, _⟩ | ⟨hne, rfl⟩
      · simp only [reduceB, ite_true] at hp ⊢
        obtain ⟨⟨u1, hu1, hs1⟩, _⟩ := edit_get_endpoints (k - c.extra) (c.apply xs) i p hp
        obtain ⟨⟨p1, hp1, hs2⟩, _⟩ := happ_end _ u1 hu1
        have heq_idx : n + (i + if k - c.extra < i then (edit (k - c.extra) (c.apply xs)).2 else 0) +
            (if 0 < i + if k - c.extra < i then (edit (k - c.extra) (c.apply xs)).2 else 0 then c.extra else 0) =
            n + i + (if 0 < i then c.extra else 0) +
            (if k - c.extra < i then (edit (k - c.extra) (c.apply xs)).2 else 0) := by
          split_ifs <;> omega
        rw [heq_idx] at hp1
        exact ⟨p1, hp1, hs1.trans hs2⟩
      · have hne' : ¬ (some r = some SegTermKind.noGap) := fun h0 => hne (Option.some.inj h0)
        change (if some r = some .noGap then edit (k - 0) ((Cut.mk f0 0).apply xs)
          else ((Cut.mk f0 0).apply xs, 0)).1[i]? = some p at hp
        rw [ite_eq_right hne'] at hp
        simp only [reduceB, hne, Option.some.injEq, ite_false]
        obtain ⟨⟨p1, hp1, hs1⟩, _⟩ := happ_end i p hp
        simp only [Nat.add_zero, ite_self] at hp1 ⊢
        exact ⟨p1, hp1, hs1⟩
    have hst2 := hm.mapStart _ p1 hp1 q hq
    exact hst1.trans hst2
  · intro i p hp q hq
    have ⟨p2, hp2, hsp1⟩ :
        ∃ p2, ps[n + i + c.extra +
          (if k - c.extra < i + 1 then (reduceB c (some r) k xs).2 else 0)]? = some p2 ∧
          p.stop.pivot = p2.stop.pivot := by
      rcases hcut with ⟨rfl, _, _⟩ | ⟨hne, rfl⟩
      · simp only [reduceB, ite_true] at hp ⊢
        obtain ⟨_, ⟨u2, hu2, hs1⟩⟩ := edit_get_endpoints (k - c.extra) (c.apply xs) i p hp
        obtain ⟨_, ⟨p2, hp2, hs2⟩⟩ := happ_end _ u2 hu2
        rw [show n + (i + if k - c.extra < i + 1 then (edit (k - c.extra) (c.apply xs)).2 else 0) + c.extra =
            n + i + c.extra + (if k - c.extra < i + 1 then (edit (k - c.extra) (c.apply xs)).2 else 0) by
              split_ifs <;> omega] at hp2
        exact ⟨p2, hp2, hs1.trans hs2⟩
      · have hne' : ¬ (some r = some SegTermKind.noGap) := fun h0 => hne (Option.some.inj h0)
        change (if some r = some .noGap then edit (k - 0) ((Cut.mk f0 0).apply xs)
          else ((Cut.mk f0 0).apply xs, 0)).1[i]? = some p at hp
        rw [ite_eq_right hne'] at hp
        simp only [reduceB, hne, Option.some.injEq, ite_false]
        obtain ⟨_, ⟨p2, hp2, hs1⟩⟩ := happ_end i p hp
        simp only [Nat.add_zero, ite_self] at hp2 ⊢
        exact ⟨p2, hp2, hs1⟩
    have hidx_eq : shift pos n c.extra (k - c.extra) (reduceB c (some r) k xs).2 (i + 1) =
        pos ((n + i + c.extra + (if k - c.extra < i + 1 then (reduceB c (some r) k xs).2 else 0)) + 1) := by
      unfold shift
      have hi1 : 0 < i + 1 := by omega
      simp only [hi1, ite_true]
      congr 1; split_ifs <;> omega
    change origPens[shift pos n c.extra (k - c.extra) (reduceB c (some r) k xs).2 (i + 1) - 1]? = some q at hq
    rw [hidx_eq] at hq
    have hsp2 := hm.mapStop _ p2 hp2 q hq
    exact hsp1.trans hsp2

private theorem rawStartOverlap_of_rawStartValid {origPens : List (Pen P)} {i : Nat}
    (h : rawStartValid origPens i = true) : RawStartOverlap origPens i := by
  unfold rawStartValid at h
  cases hd : origPens.drop i with
  | nil => simp [hd] at h
  | cons a r1 =>
    cases r1 with
    | nil => simp [hd] at h
    | cons b r2 =>
      cases r2 with
      | nil => simp [hd] at h
      | cons c rest =>
        rw [hd] at h
        exact ⟨a, b, c, rest, hd, of_decide_eq_true h⟩

private theorem seg_take_endpoints {ps : List (Pen P)} {n : Nat} {r : Option SegTermKind} {s : Segment P}
    (hseg : segmentOfPens 0 r (ps.take n) = some s) (hn : n ≤ ps.length) :
    ps[0]? = some s.a ∧ ps[n - 1]? = some ((s.c :: s.more).getLast (by simp)) := by
  obtain ⟨htk, _, _⟩ := segmentOfPens_spec hseg
  have hlen_tk : (ps.take n).length = n := List.length_take_of_le hn
  have hn3 : 3 ≤ n := by have := congrArg List.length htk; simp [hlen_tk] at this; omega
  constructor
  · have h0 : (ps.take n)[0]? = some s.a := by rw [htk]; rfl
    rwa [List.getElem?_take_of_lt (by omega)] at h0
  · have h1 : (s.a :: s.b :: s.c :: s.more).getLast (by simp) = (s.c :: s.more).getLast (by simp) := rfl
    rw [← h1, List.getLast_eq_getElem]
    have hidx : (s.a :: s.b :: s.c :: s.more).length - 1 = n - 1 := by
      have := congrArg List.length htk; rw [hlen_tk] at this; omega
    have hget : (ps.take n)[n - 1]? =
        some ((s.a :: s.b :: s.c :: s.more)[(s.a :: s.b :: s.c :: s.more).length - 1]'(by simp)) := by
      rw [htk, ← hidx]
      exact List.getElem?_eq_getElem (by simp)
    rwa [List.getElem?_take_of_lt (by omega)] at hget

private theorem rawSegValid_of_penMap {origPens ps : List (Pen P)} {pos : Nat → Nat}
    {n : Nat} {r : Option SegTermKind} {s : Segment P}
    (ch : origPens.IsChain links)
    (hm : PenMapInv origPens pos ps)
    (h3 : 3 ≤ n) (hodd : n % 2 = 1) (hn : n ≤ ps.length)
    (hseg : segmentOfPens 0 r (ps.take n) = some s)
    (hov : RawStartOverlap origPens (pos 0)) :
    RawSegValid origPens (pos 0, pos n, r) := by
  obtain ⟨h0, hlast⟩ := seg_take_endpoints hseg hn
  have hstep := hm.step 0 n (Nat.zero_le _) hn
  have hbd := hm.bound n hn
  have hpar := hm.parity n hn
  apply segmentOfPens_raw_of_parts ch (by omega) hbd (by omega) hov
  intro p0 pLast hp0 hpLast
  have hst := hm.mapStart 0 s.a h0 p0 hp0
  have hdir : s.a.dir = p0.dir := by simp only [Pen.dir, hst]
  have hsp : ((s.c :: s.more).getLast (by simp)).stop.pivot = pLast.stop.pivot := by
    have hidx : (n - 1) + 1 = n := by omega
    exact hm.mapStop (n - 1) _ hlast pLast (by simpa [hidx] using hpLast)
  have hfwd := s.forward
  rw [hdir, hst, hsp] at hfwd
  exact hfwd

private theorem walkGate_rawValidAll_of_implies_next (g : RawGate P)
    (himp : ∀ origPens pos n r, g origPens pos n r = true → rawStartValid origPens (pos n) = true)
    (origPens : List (Pen P)) (pos : Nat → Nat) (ps : List (Pen P)) (fuel : Nat)
    (ch : origPens.IsChain links) (ch_ps : ps.IsChain links)
    (hm : PenMapInv origPens pos ps)
    (hov : (ps = origPens.drop (pos 0)) ∨ RawStartOverlap origPens (pos 0)) :
    RawValidAll origPens (projRows (walkGate g origPens pos ps fuel)) := by
  induction fuel generalizing pos ps with
  | zero => intro r hr; simp [walkGate, projRows] at hr
  | succ f ih =>
    intro r hr
    unfold walkGate at hr
    cases hw : winnerGate g origPens pos ps with
    | none =>
      rw [hw] at hr
      cases ho : openRow 0 0 ps with
      | none => simp [ho, projRows] at hr
      | some o =>
        simp [ho, projRows] at hr
        subst r
        obtain ⟨h3, hodd, hle, _, hend, hseg, _⟩ := openRow_props' ps o ho
        have hraw_ov : RawStartOverlap origPens (pos 0) := by
          rcases hov with hps_eq | hraw
          · obtain ⟨htk, _, _⟩ := segmentOfPens_spec hseg
            rw [hps_eq] at htk
            have h1 := (List.take_append_drop o.endVertex (origPens.drop (pos 0))).symm
            rw [htk] at h1
            exact ⟨o.seg.a, o.seg.b, o.seg.c, o.seg.more ++ (origPens.drop (pos 0)).drop o.endVertex,
              by simpa [List.cons_append] using h1, o.seg.common⟩
          · exact hraw
        simpa [rowAt, hend] using rawSegValid_of_penMap ch hm h3 hodd hle hseg hraw_ov
    | some w =>
      rw [hw] at hr
      simp only [projRows, List.map_cons, List.mem_cons] at hr
      obtain ⟨h3, hodd, hn3, _, hev, _, hseg, a, f0, r0, k, _, _, hend, hgt, hci, hdrop,
        hfdir, hkle, _, _, hcut⟩ := winnerGate_props g origPens pos ps w hw
      rcases hr with rfl | htail_mem
      · have hraw_ov : RawStartOverlap origPens (pos 0) := by
          rcases hov with hps_eq | hraw
          · obtain ⟨htk, _, _⟩ := segmentOfPens_spec hseg
            rw [hps_eq] at htk
            have h1 := (List.take_append_drop w.size (origPens.drop (pos 0))).symm
            rw [htk] at h1
            exact ⟨w.row.seg.a, w.row.seg.b, w.row.seg.c,
              w.row.seg.more ++ (origPens.drop (pos 0)).drop w.size,
              by simpa [List.cons_append] using h1, w.row.seg.common⟩
          · exact hraw
        simpa [rowAt, hev, hend] using rawSegValid_of_penMap ch hm h3 hodd (by omega) hseg hraw_ov
      · simp only [hci, Option.getD_some, hend] at htail_mem
        have hch_f : (f0 :: ps.drop (w.size + 1)).IsChain links := hdrop ▸ ch_ps.drop w.size
        have hch_qs : (reduceB w.cut (some r0) k (ps.drop (w.size + 1))).1.IsChain links := by
          rcases hcut with ⟨rfl, _, hct⟩ | ⟨hne, hceq⟩
          · obtain ⟨_, hch_app⟩ := cutAt_even_chain a.dir f0 (ps.drop (w.size + 1)) k w.cut hch_f hfdir hct
            simpa [reduceB] using (edit_chain (k - w.cut.extra) _ hch_app).1
          · simpa [reduceB, hne, hceq, Cut.apply] using hch_f
        have hm' := penMapInv_reduceB hm hch_f hdrop hfdir hn3 hkle hcut
        have hnext_ov : RawStartOverlap origPens
            (shift pos w.size w.cut.extra (k - w.cut.extra)
              (reduceB w.cut (some r0) k (ps.drop (w.size + 1))).2 0) := by
          simp only [shift, Nat.add_zero, lt_self_iff_false, ite_false, Nat.not_lt_zero]
          exact rawStartOverlap_of_rawStartValid (himp origPens pos w.size r0 hgt)
        exact ih _ _ hch_qs hm' (Or.inr hnext_ov) r htail_mem

/-- B.2 主定理一（`ComboGateNext`）：在任意共端链与合法起点下，
`ComboGateNext` 的全部输出段（包含已确认段与未完成末段）均通过主干 `segmentOfPens`。 -/
theorem comboGateNext_rawValidAll (origPens : List (Pen P)) (start : Nat)
    (ch : origPens.IsChain links) (hstart : start ≤ origPens.length) :
    RawValidAll origPens (runGateNext origPens start) := by
  have hm0 : PenMapInv origPens (start + ·) (origPens.drop start) :=
    ⟨⟨⟨fun u v huv _ => by omega, fun v hv => by simp [List.length_drop] at hv; omega⟩,
      fun v _ => by simp⟩,
     fun i p hp q hq => by rw [List.getElem?_drop] at hp; rw [hp] at hq; cases hq; rfl,
     fun i p hp q hq => by
       rw [List.getElem?_drop] at hp
       rw [show start + (i + 1) - 1 = start + i by omega] at hq
       rw [hp] at hq; cases hq; rfl⟩
  exact walkGate_rawValidAll_of_implies_next gateNext (fun _ _ _ _ h => h)
    origPens (start + ·) (origPens.drop start) (origPens.drop start).length
    ch (ch.drop start) hm0 (Or.inl rfl)

theorem comboGateNext_rawValid (origPens : List (Pen P)) (start : Nat)
    (ch : origPens.IsChain links) (hstart : start ≤ origPens.length) :
    RawValid origPens (runGateNext origPens start) :=
  rawValid_of_rawValidAll (comboGateNext_rawValidAll origPens start ch hstart)

/-- B.2 主定理二（`ComboGateBoth`，含未完成末段）：在共端链与合法起点下恒满足 `RawValidAll`。 -/
theorem comboGateBoth_rawValidAll (origPens : List (Pen P)) (start : Nat)
    (ch : origPens.IsChain links) (hstart : start ≤ origPens.length) :
    RawValidAll origPens (runGateBoth origPens start) := by
  have hm0 : PenMapInv origPens (start + ·) (origPens.drop start) :=
    ⟨⟨⟨fun u v huv _ => by omega, fun v hv => by simp [List.length_drop] at hv; omega⟩,
      fun v _ => by simp⟩,
     fun i p hp q hq => by rw [List.getElem?_drop] at hp; rw [hp] at hq; cases hq; rfl,
     fun i p hp q hq => by
       rw [List.getElem?_drop] at hp
       rw [show start + (i + 1) - 1 = start + i by omega] at hq
       rw [hp] at hq; cases hq; rfl⟩
  exact walkGate_rawValidAll_of_implies_next gateBoth
    (fun _ _ _ _ h => (Bool.and_eq_true _ _).mp h |>.1)
    origPens (start + ·) (origPens.drop start) (origPens.drop start).length
    ch (ch.drop start) hm0 (Or.inl rfl)

/-- B.2 主定理三（无链前提）：凡门蕴含 `rawSliceValid`（如 `ComboGateBoth`、`ComboGateCur`），
无需共端链或几何前提，输出的每条已确认段无条件满足 `RawValid`。 -/
theorem walkGate_rawValid_of_implies_cur (g : RawGate P)
    (himp : ∀ origPens pos n r, g origPens pos n r = true →
      rawSliceValid origPens (pos 0) (pos n) (some r) = true)
    (origPens : List (Pen P)) (pos : Nat → Nat) (ps : List (Pen P)) (fuel : Nat) :
    RawValid origPens (projRows (walkGate g origPens pos ps fuel)) := by
  induction fuel generalizing pos ps with
  | zero => intro r hr; simp [walkGate, projRows] at hr
  | succ f ih =>
    intro r hr hconf
    unfold walkGate at hr
    cases hw : winnerGate g origPens pos ps with
    | none =>
      rw [hw] at hr
      cases ho : openRow 0 0 ps with
      | none => simp [ho, projRows] at hr
      | some o =>
        simp [ho, projRows] at hr
        subst r
        have hnone := (openRow_props' ps o ho).2.2.2.2.1
        simp [rowAt, hnone] at hconf
    | some w =>
      rw [hw] at hr
      simp only [projRows, List.map_cons, List.mem_cons] at hr
      obtain ⟨_, _, _, _, hev, _, _, _, _, r0, _, _, _, hend, hgt, _, _, _, _, _, _, _⟩ :=
        winnerGate_props g origPens pos ps w hw
      rcases hr with rfl | htail
      · have hslice := himp origPens pos w.size r0 hgt
        rw [rawSliceValid_iff_rawSegValid] at hslice
        simpa [rowAt, hev, hend] using hslice
      · exact ih _ _ r htail hconf

theorem comboGateBoth_rawValid_uncond (origPens : List (Pen P)) (start : Nat) :
    RawValid origPens (runGateBoth origPens start) :=
  walkGate_rawValid_of_implies_cur gateBoth
    (fun _ _ _ _ h => (Bool.and_eq_true _ _).mp h |>.2)
    origPens (start + ·) (origPens.drop start) (origPens.drop start).length

theorem comboGateCur_rawValid_uncond (origPens : List (Pen P)) (start : Nat) :
    RawValid origPens (runGateCur origPens start) :=
  walkGate_rawValid_of_implies_cur gateCur (fun _ _ _ _ h => h)
    origPens (start + ·) (origPens.drop start) (origPens.drop start).length

/-! ## 五、共端链上 `ComboGateBoth = ComboGateNext` 定理 -/

private theorem findSome?_eq_of_mem {α β : Type _} {xs : List α} {f g : α → Option β}
    (h : ∀ x ∈ xs, f x = g x) : xs.findSome? f = xs.findSome? g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.findSome?_cons, h x List.mem_cons_self]
    cases g x with
    | none => exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    | some _ => rfl

private theorem walkGateBoth_eq_walkGateNext (origPens : List (Pen P)) (pos : Nat → Nat)
    (ps : List (Pen P)) (fuel : Nat)
    (ch : origPens.IsChain links) (ch_ps : ps.IsChain links)
    (hm : PenMapInv origPens pos ps)
    (hov : (ps = origPens.drop (pos 0)) ∨ RawStartOverlap origPens (pos 0)) :
    walkGate gateBoth origPens pos ps fuel = walkGate gateNext origPens pos ps fuel := by
  induction fuel generalizing pos ps with
  | zero => rfl
  | succ f ih =>
    have hwin_eq : winnerGate gateBoth origPens pos ps = winnerGate gateNext origPens pos ps := by
      unfold winnerGate
      apply findSome?_eq_of_mem
      intro pre hpre_mem
      have hpre : pre <+: ps := (List.mem_inits _ _).mp hpre_mem
      unfold atTimeGate
      cases hhead : pre.head? with
      | none => rfl
      | some a =>
        simp only [Bind.bind, Option.bind]
        apply findSome?_eq_of_mem
        intro n _
        cases hbrk : breakPure81 a.dir (pre.take n) (pre.drop n) with
        | none => rfl
        | some r =>
          dsimp only
          cases hseg : segmentOfPens 0 (some r) (pre.take n) with
          | none => rfl
          | some s =>
            dsimp only
            simp only [gateBoth, gateNext]
            by_cases hnext : rawStartValid origPens (pos n) = true
            · simp only [hnext, Bool.true_and]
              have hn_le_pre : n ≤ pre.length := by
                by_contra hgt
                have hlt : pre.length < n := Nat.lt_of_not_ge hgt
                have hdrop_nil : pre.drop n = [] := List.drop_eq_nil_of_le (Nat.le_of_lt hlt)
                unfold breakPure81 at hbrk
                rw [hdrop_nil] at hbrk
                cases (stdFeatureSeq a.dir (featureSeq a.dir (pre.take n))).getLast? <;> simp at hbrk
              have htake_eq : pre.take n = ps.take n := by
                obtain ⟨z, rfl⟩ := hpre
                exact (List.take_append_of_le_length hn_le_pre).symm
              have hseg_ps : segmentOfPens 0 (some r) (ps.take n) = some s := htake_eq ▸ hseg
              have hn_le_ps : n ≤ ps.length := Nat.le_trans hn_le_pre hpre.length_le
              obtain ⟨htk, _, _⟩ := segmentOfPens_spec hseg_ps
              have hlen_n : 3 + s.more.length = n := by
                have := congrArg List.length htk
                simp only [List.length_take, Nat.min_eq_left hn_le_ps, List.length_cons] at this
                omega
              have h3 : 3 ≤ n := by omega
              have hodd : n % 2 = 1 := by have := s.evenTail; omega
              have hraw_ov : RawStartOverlap origPens (pos 0) := by
                rcases hov with hps_eq | hraw
                · rw [hps_eq] at htk
                  have h1 := (List.take_append_drop n (origPens.drop (pos 0))).symm
                  rw [htk] at h1
                  exact ⟨s.a, s.b, s.c, s.more ++ (origPens.drop (pos 0)).drop n,
                    by simpa [List.cons_append] using h1, s.common⟩
                · exact hraw
              have hrv := rawSegValid_of_penMap ch hm h3 hodd hn_le_ps hseg_ps hraw_ov
              have hrvb : rawSliceValid origPens (pos 0) (pos n) (some r) = true :=
                (rawSliceValid_iff_rawSegValid origPens (pos 0) (pos n) (some r)).mpr hrv
              simp [hrvb]
            · simp [hnext]
    simp only [walkGate, hwin_eq]
    cases hw : winnerGate gateNext origPens pos ps with
    | none => rfl
    | some w =>
      obtain ⟨_, _, hn3, _, _, _, _, a, f0, r0, k, _, _, hend, hgt, hci, hdrop,
        hfdir, hkle, _, _, hcut⟩ := winnerGate_props gateNext origPens pos ps w hw
      dsimp only
      congr 1
      simp only [hci, Option.getD_some, hend]
      have hch_f : (f0 :: ps.drop (w.size + 1)).IsChain links := hdrop ▸ ch_ps.drop w.size
      have hch_qs : (reduceB w.cut (some r0) k (ps.drop (w.size + 1))).1.IsChain links := by
        rcases hcut with ⟨rfl, _, hct⟩ | ⟨hne, hceq⟩
        · obtain ⟨_, hch_app⟩ := cutAt_even_chain a.dir f0 (ps.drop (w.size + 1)) k w.cut hch_f hfdir hct
          simpa [reduceB] using (edit_chain (k - w.cut.extra) _ hch_app).1
        · simpa [reduceB, hne, hceq, Cut.apply] using hch_f
      have hm' := penMapInv_reduceB hm hch_f hdrop hfdir hn3 hkle hcut
      have hnext_ov : RawStartOverlap origPens
          (shift pos w.size w.cut.extra (k - w.cut.extra)
            (reduceB w.cut (some r0) k (ps.drop (w.size + 1))).2 0) := by
        simp only [shift, Nat.add_zero, lt_self_iff_false, ite_false, Nat.not_lt_zero]
        exact rawStartOverlap_of_rawStartValid hgt
      exact ih _ _ hch_qs hm' (Or.inr hnext_ov)

/-- 在任意共端链与合法起点下，`ComboGateBoth` 与 `ComboGateNext` 的完整轨迹逐行恒等。 -/
theorem comboGateBoth_eq_comboGateNext_of_chain (origPens : List (Pen P)) (start : Nat)
    (ch : origPens.IsChain links) (hstart : start ≤ origPens.length) :
    traceGateBoth origPens start = traceGateNext origPens start := by
  have hm0 : PenMapInv origPens (start + ·) (origPens.drop start) :=
    ⟨⟨⟨fun u v huv _ => by omega, fun v hv => by simp [List.length_drop] at hv; omega⟩,
      fun v _ => by simp⟩,
     fun i p hp q hq => by rw [List.getElem?_drop] at hp; rw [hp] at hq; cases hq; rfl,
     fun i p hp q hq => by
       rw [List.getElem?_drop] at hp
       rw [show start + (i + 1) - 1 = start + i by omega] at hq
       rw [hp] at hq; cases hq; rfl⟩
  exact walkGateBoth_eq_walkGateNext origPens (start + ·) (origPens.drop start)
    (origPens.drop start).length ch (ch.drop start) hm0 (Or.inl rfl)

/-! ## 六、B.5 与组合候选的一致域定理 -/

private theorem findSome?_sub_none {α β : Type _} {xs : List α} {f g : α → Option β}
    (hsub : ∀ x ∈ xs, ∀ y, g x = some y → f x = some y)
    (hnone : xs.findSome? f = none) : xs.findSome? g = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro x hx
  cases hgx : g x with
  | none => rfl
  | some y =>
    have hf := List.findSome?_eq_none_iff.mp hnone x hx
    rw [hsub x hx y hgx] at hf
    contradiction

private theorem findSome?_sub_eq {α β : Type _} {xs : List α} {f g : α → Option β} {y : β}
    (hsub : ∀ x ∈ xs, ∀ z, g x = some z → f x = some z)
    (hf : xs.findSome? f = some y)
    (hg_hit : ∀ x ∈ xs, f x = some y → g x = some y) :
    xs.findSome? g = some y := by
  induction xs with
  | nil => simp at hf
  | cons x xs ih =>
    simp only [List.findSome?_cons] at hf ⊢
    cases hfx : f x with
    | some z =>
      rw [hfx] at hf
      cases hf
      rw [hg_hit x List.mem_cons_self hfx]
    | none =>
      rw [hfx] at hf
      have hgx : g x = none := by
        cases hgx' : g x with
        | none => rfl
        | some z =>
          have := hsub x List.mem_cons_self z hgx'
          rw [hfx] at this; contradiction
      rw [hgx]
      exact ih (fun a ha => hsub a (List.mem_cons_of_mem _ ha)) hf
        (fun a ha => hg_hit a (List.mem_cons_of_mem _ ha))

theorem atTimeGate_none_of_atTime81_none (g : RawGate P) (origPens : List (Pen P))
    (pos : Nat → Nat) (ps : List (Pen P))
    (h : atTime81 0 0 ps = none) :
    atTimeGate g origPens pos ps = none := by
  unfold atTimeGate
  unfold atTime81 at h
  cases hhead : ps.head? with
  | none => rfl
  | some a =>
    rw [hhead] at h
    simp only [Bind.bind, Option.bind] at h ⊢
    apply findSome?_sub_none _ h
    intro n _ w hw
    cases hbrk : breakPure81 a.dir (ps.take n) (ps.drop n) with
    | none => simp [hbrk] at hw
    | some r =>
      rw [hbrk] at hw
      dsimp only at hw ⊢
      cases hseg : segmentOfPens 0 (some r) (ps.take n) with
      | none => simp [hseg] at hw
      | some s =>
        rw [hseg] at hw
        dsimp only at hw ⊢
        by_cases hgt : g origPens pos n r = true
        · rw [ite_eq_left hgt] at hw
          simpa using hw
        · rw [ite_eq_right hgt] at hw; simp at hw

theorem winnerGate_none_of_winner81_none (g : RawGate P) (origPens : List (Pen P))
    (pos : Nat → Nat) (ps : List (Pen P))
    (h : winner81 0 0 ps = none) :
    winnerGate g origPens pos ps = none := by
  unfold winnerGate
  unfold winner81 at h
  apply List.findSome?_eq_none_iff.mpr
  intro pre hpre
  exact atTimeGate_none_of_atTime81_none g origPens pos pre
    (List.findSome?_eq_none_iff.mp h pre hpre)

private theorem atTimeGate_eq_of_pass (g : RawGate P) (origPens : List (Pen P))
    (pos : Nat → Nat) (ps : List (Pen P)) (w : Win P) (r : SegTermKind)
    (hat : atTime81 0 0 ps = some w)
    (hend : w.row.seg.endedBy = some r)
    (hpass : g origPens pos w.size r = true) :
    atTimeGate g origPens pos ps = some w := by
  unfold atTimeGate
  unfold atTime81 at hat
  cases hhead : ps.head? with
  | none => rw [hhead] at hat; simp at hat
  | some a =>
    rw [hhead] at hat
    simp only [Bind.bind, Option.bind] at hat ⊢
    refine findSome?_sub_eq ?_ hat ?_
    · intro n _ z hz
      cases hbrk : breakPure81 a.dir (ps.take n) (ps.drop n) with
      | none => simp [hbrk] at hz
      | some r' =>
        rw [hbrk] at hz
        dsimp only at hz ⊢
        cases hseg : segmentOfPens 0 (some r') (ps.take n) with
        | none => simp [hseg] at hz
        | some s =>
          rw [hseg] at hz
          dsimp only at hz ⊢
          by_cases hgt : g origPens pos n r' = true
          · rw [ite_eq_left hgt] at hz; simpa using hz
          · rw [ite_eq_right hgt] at hz; simp at hz
    · intro n _ hfn
      cases hbrk : breakPure81 a.dir (ps.take n) (ps.drop n) with
      | none => simp [hbrk] at hfn
      | some r' =>
        rw [hbrk] at hfn
        dsimp only at hfn ⊢
        cases hseg : segmentOfPens 0 (some r') (ps.take n) with
        | none => simp [hseg] at hfn
        | some s =>
          rw [hseg] at hfn
          dsimp only at hfn ⊢
          cases haf : (ps.drop n).head? with
          | none => simp [haf] at hfn
          | some f =>
            rw [haf] at hfn
            dsimp only at hfn ⊢
            have ⟨hn_eq, hr'_eq⟩ : n = w.size ∧ r' = r := by
              have hsend : s.endedBy = some r' := (segmentOfPens_spec hseg).2.2
              by_cases hrng : r' = .noGap
              · rw [ite_eq_left hrng] at hfn
                cases hcut : cutAt a.dir f (ps.drop n).tail ((ps.drop n).length - 1) with
                | none => rw [hcut] at hfn; simp at hfn
                | some c =>
                  rw [hcut] at hfn
                  simp only [Pure.pure, Option.some.injEq] at hfn
                  subst w
                  exact ⟨rfl, Option.some.inj (hsend.symm.trans hend)⟩
              · rw [ite_eq_right hrng] at hfn
                simp only [Pure.pure, Option.some.injEq] at hfn
                subst w
                exact ⟨rfl, Option.some.inj (hsend.symm.trans hend)⟩
            subst hn_eq hr'_eq
            rw [ite_eq_left hpass]
            simpa [haf] using hfn

private theorem winnerGate_eq_of_pass (g : RawGate P) (origPens : List (Pen P))
    (pos : Nat → Nat) (ps : List (Pen P)) (w : Win P) (r : SegTermKind)
    (hw : winner81 0 0 ps = some w)
    (hend : w.row.seg.endedBy = some r)
    (hpass : g origPens pos w.size r = true) :
    winnerGate g origPens pos ps = some w := by
  obtain ⟨t, ht_le, hat, hmin⟩ := (FM33.Stable.inits_clock ps (atTime81 0 0) w).mp hw
  exact (FM33.Stable.inits_clock ps (atTimeGate g origPens pos) w).mpr
    ⟨t, ht_le, atTimeGate_eq_of_pass g origPens pos (ps.take t) w r hat hend hpass,
      fun t' ht' => atTimeGate_none_of_atTime81_none g origPens pos (ps.take t') (hmin t' ht')⟩

/-- 通用一致域引理：若组合候选轨迹中每条已确认段在对应门条件上均返回 `true`，
则加门轨迹与组合候选轨迹逐行完全相同。 -/
theorem walkGate_eq_walkB81_of_rowGate (g : RawGate P) (origPens : List (Pen P))
    (pred : SegRow → Bool)
    (hgate_eq : ∀ pos n r, g origPens pos n r = pred (pos 0, pos n, some r))
    (pos : Nat → Nat) (ps : List (Pen P)) (fuel : Nat)
    (hall : ∀ r ∈ walkB81 pos ps fuel, ∀ kind, r.seg.endedBy = some kind →
      pred (r.seg.firstPen, r.endVertex, some kind) = true) :
    walkGate g origPens pos ps fuel = walkB81 pos ps fuel := by
  induction fuel generalizing pos ps with
  | zero => rfl
  | succ f ih =>
    simp only [walkGate, walkB81]
    cases hw : winner81 0 0 ps with
    | none =>
      rw [winnerGate_none_of_winner81_none g origPens pos ps hw]
    | some w =>
      have hw_gate_none : winnerGate gateNone origPens pos ps = some w := by
        rwa [winnerGate_none]
      obtain ⟨_, _, _, _, hev, _, _, _, _, r0, _, _, _, hend, _, _, _, _, _, _, _, _⟩ :=
        winnerGate_props gateNone origPens pos ps w hw_gate_none
      have hrow_mem : rowAt pos w.row ∈ walkB81 pos ps (f + 1) := by
        simp [walkB81, hw]
      have hpred : pred (pos 0, pos w.size, some r0) = true := by
        have h1 := hall (rowAt pos w.row) hrow_mem r0 (by simpa [rowAt] using hend)
        simpa [rowAt, hev] using h1
      have hpass : g origPens pos w.size r0 = true := by
        rw [hgate_eq]; exact hpred
      rw [winnerGate_eq_of_pass g origPens pos ps w r0 hw hend hpass]
      dsimp only
      congr 1
      apply ih
      intro r hr kind hkind
      apply hall r _ kind hkind
      simp [walkB81, hw, hr]

/-- B.5 一致域定理（`ComboGateCur`）：只要组合候选输出本来就满足 `RawValid`（每条已确认段原始切片过 `segmentOfPens`），
`ComboGateCur` 与组合候选 7 逐行完全相同（无需任何链或几何前提）。 -/
theorem comboGateCur_eq_combo_of_rawValid (origPens : List (Pen P)) (start : Nat)
    (h : RawValid origPens (FM33.Table2474.runC7 origPens start)) :
    traceGateCur origPens start = traceB81 origPens start := by
  apply walkGate_eq_walkB81_of_rowGate gateCur origPens
    (fun sr => rawSliceValid origPens sr.1 sr.2.1 sr.2.2)
    (fun _ _ _ => rfl)
  intro r hr kind hkind
  have hmem : (r.seg.firstPen, r.endVertex, r.seg.endedBy) ∈ FM33.Table2474.runC7 origPens start :=
    List.mem_map_of_mem hr
  have hrv := h (r.seg.firstPen, r.endVertex, r.seg.endedBy) hmem (by simp [hkind])
  rw [hkind] at hrv
  exact (rawSliceValid_iff_rawSegValid origPens r.seg.firstPen r.endVertex (some kind)).mpr hrv

/-- B.5 一致域定理（`ComboGateNext`）：只要组合候选每条已确认段的终点切点都满足原始前三笔有公共交，
`ComboGateNext` 与组合候选 7 逐行完全相同。 -/
theorem comboGateNext_eq_combo_of_cuts_rawStart (origPens : List (Pen P)) (start : Nat)
    (h : ∀ r ∈ traceB81 origPens start, r.seg.endedBy.isSome = true →
      rawStartValid origPens r.endVertex = true) :
    traceGateNext origPens start = traceB81 origPens start := by
  apply walkGate_eq_walkB81_of_rowGate gateNext origPens
    (fun sr => rawStartValid origPens sr.2.1)
    (fun _ _ _ => rfl)
  intro r hr kind hkind
  exact h r hr (by simp [hkind])

/-- B.5 一致域定理（`ComboGateBoth`）：只要组合候选本来就 `RawValid`，且其每条已确认段的终点切点
满足原始前三笔有公共交，`ComboGateBoth` 与组合候选 7 逐行完全相同。 -/
theorem comboGateBoth_eq_combo_of_rawValid_and_cuts (origPens : List (Pen P)) (start : Nat)
    (hrv : RawValid origPens (FM33.Table2474.runC7 origPens start))
    (hcuts : ∀ r ∈ traceB81 origPens start, r.seg.endedBy.isSome = true →
      rawStartValid origPens r.endVertex = true) :
    traceGateBoth origPens start = traceB81 origPens start := by
  apply walkGate_eq_walkB81_of_rowGate gateBoth origPens
    (fun sr => rawStartValid origPens sr.2.1 && rawSliceValid origPens sr.1 sr.2.1 sr.2.2)
    (fun _ _ _ => rfl)
  intro r hr kind hkind
  have hc := hcuts r hr (by simp [hkind])
  have hmem : (r.seg.firstPen, r.endVertex, r.seg.endedBy) ∈ FM33.Table2474.runC7 origPens start :=
    List.mem_map_of_mem hr
  have hv := hrv (r.seg.firstPen, r.endVertex, r.seg.endedBy) hmem (by simp [hkind])
  rw [hkind] at hv
  have hvb := (rawSliceValid_iff_rawSegValid origPens r.seg.firstPen r.endVertex (some kind)).mpr hv
  simp [hc, hvb]

private theorem rawStartValid_of_rawSegValid {origPens : List (Pen P)} {sr : SegRow}
    (h : RawSegValid origPens sr) : rawStartValid origPens sr.1 = true := by
  obtain ⟨_, _, hsome⟩ := h
  cases hseg : segmentOfPens sr.1 sr.2.2 (rawSlice origPens sr.1 sr.2.1) with
  | none => rw [hseg] at hsome; simp at hsome
  | some s =>
    obtain ⟨htk, _, _⟩ := segmentOfPens_spec hseg
    have h1 := (List.take_append_drop (sr.2.1 - sr.1) (origPens.drop sr.1)).symm
    unfold rawSlice at htk
    rw [htk] at h1
    have h2 : origPens.drop sr.1 = s.a :: s.b :: s.c :: (s.more ++ (origPens.drop sr.1).drop (sr.2.1 - sr.1)) := by
      simpa [List.cons_append] using h1
    unfold rawStartValid
    rw [h2]
    exact decide_eq_true s.common

private theorem chain_next_of_not_last {α : Type _} {R : α → α → Prop} {xs : List α} {x : α}
    (hch : xs.IsChain R) (hmem : x ∈ xs) (hnotlast : ∀ l, xs.getLast? = some l → x ≠ l) :
    ∃ y ∈ xs, R x y := by
  induction xs with
  | nil => simp at hmem
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.mem_singleton] at hmem
      subst x
      exact absurd rfl (hnotlast a rfl)
    | cons b bs =>
      obtain ⟨hab, htl⟩ := List.isChain_cons_cons.mp hch
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact ⟨b, by simp, hab⟩
      · obtain ⟨y, hy, hxy⟩ := ih htl hmem' (fun l hl => hnotlast l (by simpa using hl))
        exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

/-- B.5 一致域推论（加强版 `RawValidAll` 加非空开放尾）：只要组合候选的全部输出段（含开放末段）
均满足 `RawValidAll` 且最后一段未完成（或全无已确认段），`ComboGateNext` 与 `ComboGateBoth` 均与组合候选 7 相同。 -/
theorem comboGateNext_both_eq_combo_of_rawValidAll_openLast (origPens : List (Pen P)) (start : Nat)
    (hstart : start ≤ origPens.length)
    (hrva : RawValidAll origPens (FM33.Table2474.runC7 origPens start))
    (hlast : ∀ l, (traceB81 origPens start).getLast? = some l → l.seg.endedBy = none) :
    traceGateNext origPens start = traceB81 origPens start ∧
    traceGateBoth origPens start = traceB81 origPens start := by
  have hwf := FM33.Combo.WellFormed.combo_wellformed_uncond origPens start hstart
  have hcuts : ∀ r ∈ traceB81 origPens start, r.seg.endedBy.isSome = true →
      rawStartValid origPens r.endVertex = true := by
    intro r hr hconf
    have hnotlast : ∀ l, (traceB81 origPens start).getLast? = some l → r ≠ l := by
      intro l hl heq
      subst heq
      rw [hlast r hl] at hconf
      simp at hconf
    obtain ⟨r2, hr2_mem, hlink⟩ := chain_next_of_not_last hwf.2.1 hr hnotlast
    have hr2_rv := hrva (r2.seg.firstPen, r2.endVertex, r2.seg.endedBy) (List.mem_map_of_mem hr2_mem)
    rw [hlink]
    exact rawStartValid_of_rawSegValid hr2_rv
  exact ⟨comboGateNext_eq_combo_of_cuts_rawStart origPens start hcuts,
    comboGateBoth_eq_combo_of_rawValid_and_cuts origPens start (rawValid_of_rawValidAll hrva) hcuts⟩

/-! ## 七、B.6 区间定理（接上 `ComboHull` 做法，对任意门成立） -/

theorem traceGateHull_rows_eq (g : RawGate P) (origPens : List (Pen P)) (start : Nat) :
    (traceGateHull g origPens start).map HullRow.row = traceGate g origPens start := by
  simp [traceGateHull, List.map_map, Function.comp_def, attachHull]

theorem traceGateHull_cuts_eq (g : RawGate P) (origPens : List (Pen P)) (start : Nat) :
    projHull (traceGateHull g origPens start) = projRows (traceGate g origPens start) := by
  simp [projHull, traceGateHull, List.map_map, Function.comp_def, attachHull, projRows]

theorem traceGateHull_bounds (g : RawGate P) (origPens : List (Pen P)) (start : Nat)
    (hstart : start ≤ origPens.length) :
    ∀ h ∈ traceGateHull g origPens start,
      h.origStart < h.origEnd ∧
      h.origEnd ≤ origPens.length ∧
      h.origPens = (origPens.drop h.origStart).take (h.origEnd - h.origStart) ∧
      h.origPens ≠ [] ∧
      h.actualRange.isSome = true := by
  have hwf := (comboGate_wellformed_uncond g origPens start hstart).1
  intro h hh
  unfold traceGateHull at hh
  obtain ⟨r, hr_mem, rfl⟩ := List.mem_map.mp hh
  obtain ⟨_, _, _, hge3, hle⟩ := hwf r hr_mem
  have hlen_cov : ((origPens.drop r.seg.firstPen).take (r.endVertex - r.seg.firstPen)).length =
      r.endVertex - r.seg.firstPen := by
    simp only [List.length_take, List.length_drop]
    omega
  have hne : (origPens.drop r.seg.firstPen).take (r.endVertex - r.seg.firstPen) ≠ [] := by
    intro hemp
    rw [hemp] at hlen_cov
    simp at hlen_cov
    omega
  refine ⟨by dsimp [attachHull]; omega, hle, rfl, hne, ?_⟩
  simp only [attachHull]
  cases hcov : (origPens.drop r.seg.firstPen).take (r.endVertex - r.seg.firstPen) with
  | nil => exact absurd hcov hne
  | cons p qs => simp [hullOfPens]

theorem traceGateHull_actualRange_extrema (g : RawGate P) (origPens : List (Pen P)) (start : Nat)
    (hstart : start ≤ origPens.length) :
    ∀ h ∈ traceGateHull g origPens start,
      ∃ r : Bar P, h.actualRange = some r ∧
        (∀ q ∈ h.origPens, r.lo ≤ q.range.lo) ∧
        (∃ q ∈ h.origPens, q.range.lo = r.lo) ∧
        (∀ q ∈ h.origPens, q.range.hi ≤ r.hi) ∧
        (∃ q ∈ h.origPens, q.range.hi = r.hi) := by
  intro h hh
  obtain ⟨_, _, _, hne, _⟩ := traceGateHull_bounds g origPens start hstart h hh
  unfold traceGateHull at hh
  obtain ⟨row, _, rfl⟩ := List.mem_map.mp hh
  dsimp only [attachHull] at hne ⊢
  cases hcov : (origPens.drop row.seg.firstPen).take (row.endVertex - row.seg.firstPen) with
  | nil => exact absurd hcov hne
  | cons p qs =>
    have hhull : hullOfPens (p :: qs) =
        some (hullInterval p.range (qs.map Pen.range),
          qs.foldl (fun sp q => sp.join q.source) p.source) := rfl
    refine ⟨hullInterval p.range (qs.map Pen.range), by simp [hhull], ?_⟩
    exact hullOfPens_extrema hhull

theorem traceGateHull_toSeg_extrema (g : RawGate P) (origPens : List (Pen P)) (start : Nat)
    (hstart : start ≤ origPens.length) :
    ∀ h ∈ traceGateHull g origPens start,
      ∃ seg : Seg P, h.toSeg? = some seg ∧
        (∀ q ∈ h.origPens, seg.range.lo ≤ q.range.lo) ∧
        (∃ q ∈ h.origPens, q.range.lo = seg.range.lo) ∧
        (∀ q ∈ h.origPens, q.range.hi ≤ seg.range.hi) ∧
        (∃ q ∈ h.origPens, q.range.hi = seg.range.hi) := by
  intro h hh
  obtain ⟨_, _, _, hne, _⟩ := traceGateHull_bounds g origPens start hstart h hh
  unfold traceGateHull at hh
  obtain ⟨row, _, rfl⟩ := List.mem_map.mp hh
  dsimp only [attachHull] at hne ⊢
  cases hcov : (origPens.drop row.seg.firstPen).take (row.endVertex - row.seg.firstPen) with
  | nil => exact absurd hcov hne
  | cons p qs =>
    have hhull : hullOfPens (p :: qs) =
        some (hullInterval p.range (qs.map Pen.range),
          qs.foldl (fun sp q => sp.join q.source) p.source) := rfl
    refine ⟨⟨row.seg.a.dir, hullInterval p.range (qs.map Pen.range),
      qs.foldl (fun sp q => sp.join q.source) p.source⟩, by simp [HullRow.toSeg?, hhull], ?_⟩
    exact hullOfPens_extrema hhull

theorem comboGateNextHull_actualRange_extrema (origPens : List (Pen P)) (start : Nat)
    (hstart : start ≤ origPens.length) :
    ∀ h ∈ traceGateNextHull origPens start,
      ∃ r : Bar P, h.actualRange = some r ∧
        (∀ q ∈ h.origPens, r.lo ≤ q.range.lo) ∧
        (∃ q ∈ h.origPens, q.range.lo = r.lo) ∧
        (∀ q ∈ h.origPens, q.range.hi ≤ r.hi) ∧
        (∃ q ∈ h.origPens, q.range.hi = r.hi) :=
  traceGateHull_actualRange_extrema gateNext origPens start hstart

theorem comboGateBothHull_actualRange_extrema (origPens : List (Pen P)) (start : Nat)
    (hstart : start ≤ origPens.length) :
    ∀ h ∈ traceGateBothHull origPens start,
      ∃ r : Bar P, h.actualRange = some r ∧
        (∀ q ∈ h.origPens, r.lo ≤ q.range.lo) ∧
        (∃ q ∈ h.origPens, q.range.lo = r.lo) ∧
        (∀ q ∈ h.origPens, q.range.hi ≤ r.hi) ∧
        (∃ q ∈ h.origPens, q.range.hi = r.hi) :=
  traceGateHull_actualRange_extrema gateBoth origPens start hstart

theorem comboGateCurHull_actualRange_extrema (origPens : List (Pen P)) (start : Nat)
    (hstart : start ≤ origPens.length) :
    ∀ h ∈ traceGateCurHull origPens start,
      ∃ r : Bar P, h.actualRange = some r ∧
        (∀ q ∈ h.origPens, r.lo ≤ q.range.lo) ∧
        (∃ q ∈ h.origPens, q.range.lo = r.lo) ∧
        (∀ q ∈ h.origPens, q.range.hi ≤ r.hi) ∧
        (∃ q ∈ h.origPens, q.range.hi = r.hi) :=
  traceGateHull_actualRange_extrema gateCur origPens start hstart

end FM33.ComboGate

