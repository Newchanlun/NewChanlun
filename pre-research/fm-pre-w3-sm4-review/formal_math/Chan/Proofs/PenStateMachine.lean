module

public import Chan.Defs.Base.Pen
public import Chan.Proofs.PenInvariantsBase
public import Chan.Proofs.PenInvariantsState
public import Chan.Proofs.PenSublist
import Chan.Proofs.PenBridge
import Chan.Proofs.PenInvariantsBudget
import Chan.Proofs.PenInvariantsPolarity

/-!
# 笔的四种在线状态与单步转移（#2596）

本模块给出 `Chan.Defs.Base.PenOnlineState` 的编码性质、状态可达性，以及在
`Chan.Defs.Base.penOnlineState` 上追加一根无包含合并 K 线时的状态保持与带
`oneEvent091` 前提的转移定理。
-/

@[expose] public section

namespace Chan.Proofs.PenStateMachine

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order

variable {P : Type _} [LinearOrder P]

/-! ## 辅助定义 -/

/-- `091:34` 的连接表，另加「状态不变」：`(1,1)` 只接 `(1,0)`；`(-1,1)` 只接 `(-1,0)`；
`(1,0)` 接 `(1,1)` 或 `(-1,1)`；`(-1,0)` 接 `(-1,1)` 或 `(1,1)`。 -/
def allowed091 : PenOnlineState → PenOnlineState → Bool
  | ⟨.up, .extending⟩, ⟨.up, _⟩ => true
  | ⟨.down, .extending⟩, ⟨.down, _⟩ => true
  | ⟨.up, .forming⟩, ⟨.up, _⟩ => true
  | ⟨.up, .forming⟩, ⟨.down, .extending⟩ => true
  | ⟨.down, .forming⟩, ⟨.down, _⟩ => true
  | ⟨.down, .forming⟩, ⟨.up, .extending⟩ => true
  | _, _ => false

/-- 追加一根合并 K 线只走连接表一步的结构条件，读追加前后的保留分型与新根的价格，不读追加后的状态。
延伸阶段：尾端分型的中心不变；若方向仍沿旧底向上或沿旧顶向下，新根不得严格突破该底或顶。
构造阶段：追加前后都须有尾端保留分型；在此前提下，两者中心相同或新中心恰是追加前的末根时，条件为真。 -/
def oneEvent091 (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P) (s : PenOnlineState) : Bool :=
  match (penPivots r bars tie).getLast?, (penPivots r (bars ++ [b]) tie).getLast? with
  | some f, some g =>
    let within := match s.dir, f.kind with
      | .up, .bottom => decide (f.extreme ≤ b.range.lo)
      | .down, .top => decide (b.range.hi ≤ f.extreme)
      | _, _ => true
    (f.center == g.center && (s.phase == .forming || within)) ||
      (s.phase == .forming && g.center + 1 == bars.length)
  | _, _ => false

end Chan.Proofs.PenStateMachine

end

public section

namespace Chan.Proofs.PenStateMachine

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open Chan.Proofs.PenInvariantsBase Chan.Proofs.PenInvariantsState Chan.Proofs.PenSublist

variable {P : Type _} [LinearOrder P]

private def mkPointBar (v i : Nat) : MergedBar Nat :=
  MergedBar.singleton ⟨v, v, Nat.le_refl v⟩ i

private def mkPointBars (ps : List Nat) : List (MergedBar Nat) :=
  ps.zipIdx.map fun (v, i) => mkPointBar v i

private theorem scanFractalsFrom_append_prefix (i : Nat) (bars : List (MergedBar P))
    (b : MergedBar P) :
    (scanFractalsFrom i bars) <+: (scanFractalsFrom i (bars ++ [b])) := by
  match bars with
  | [] | [_] | [_, _] =>
    simp [scanFractalsFrom]
  | x :: y :: z :: rest =>
    have ih := scanFractalsFrom_append_prefix (i + 1) (y :: z :: rest) b
    simp only [List.cons_append, scanFractalsFrom]
    split <;> [exact List.cons_prefix_cons.mpr ⟨rfl, ih⟩;
      exact List.cons_prefix_cons.mpr ⟨rfl, ih⟩; exact ih]
termination_by bars.length

private theorem localFractal_eq_of_center_eq {bars : List (MergedBar P)} {b : MergedBar P}
    {f g : LocalFractal P}
    (hf : f ∈ scanLocalFractals bars) (hg : g ∈ scanLocalFractals (bars ++ [b]))
    (hc : f.center = g.center) : g = f := by
  have hfirst : f.first = g.first := by
    simp only [LocalFractal.center] at hc
    omega
  obtain ⟨hlf, hmf, hrf⟩ := scanLocalFractals_bars_getElem? bars hf
  obtain ⟨hlg, hmg, hrg⟩ := scanLocalFractals_bars_getElem? (bars ++ [b]) hg
  have hlt2 : f.first + 2 < bars.length := by
    by_contra hge
    have hnone : bars[f.first + 2]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
    rw [hnone] at hrf
    cases hrf
  have hlt0 : f.first < bars.length := by omega
  have hlt1 : f.center < bars.length := by simp only [LocalFractal.center]; omega
  rw [← hfirst, List.getElem?_append_left hlt0, hlf] at hlg
  rw [← hc, List.getElem?_append_left hlt1, hmf] at hmg
  rw [← hfirst, List.getElem?_append_left hlt2, hrf] at hrg
  have hlg' : g.left = f.left := Option.some.inj hlg.symm
  have hmg' : g.middle = f.middle := Option.some.inj hmg.symm
  have hrg' : g.right = f.right := Option.some.inj hrg.symm
  cases f with
  | mk ff fl fm fr fk fsh =>
    cases g with
    | mk gf gl gm gr gk gsh =>
      dsimp only at hfirst hlg' hmg' hrg'
      subst hfirst hlg' hmg' hrg'
      have hkind : gk = fk := by
        rw [fsh] at gsh
        cases fk <;> cases gk <;> simp at gsh <;> rfl
      subst hkind
      rfl

private theorem beyond_flip_extends {f : LocalFractal P} {after : List (MergedBar P)}
    {b : MergedBar P}
    (hnone : after.any (fun k =>
      if (if f.kind = .bottom then Dir.up else Dir.down).flip = .up
      then decide (f.extreme < k.range.hi)
      else decide (k.range.lo < f.extreme)) = false)
    (hbreak : (if (if f.kind = .bottom then Dir.up else Dir.down).flip = .up
      then decide (f.extreme < b.range.hi)
      else decide (b.range.lo < f.extreme)) = true) :
    after.reverse.all (fun k =>
      let d := (if f.kind = .bottom then Dir.up else Dir.down).flip
      if d = .up then decide ((if d = .up then k.range.hi else k.range.lo) < b.range.hi)
      else decide (b.range.lo < (if d = .up then k.range.hi else k.range.lo))) = true := by
  rw [List.all_eq_true]
  intro k hk
  have hk' : k ∈ after := List.mem_reverse.mp hk
  have hkf : (if (if f.kind = .bottom then Dir.up else Dir.down).flip = .up
      then decide (f.extreme < k.range.hi)
      else decide (k.range.lo < f.extreme)) = false := by
    by_contra hne
    have htrue : (if (if f.kind = .bottom then Dir.up else Dir.down).flip = .up
        then decide (f.extreme < k.range.hi)
        else decide (k.range.lo < f.extreme)) = true := Bool.eq_true_of_not_eq_false hne
    have hany : after.any (fun k =>
        if (if f.kind = .bottom then Dir.up else Dir.down).flip = .up
        then decide (f.extreme < k.range.hi)
        else decide (k.range.lo < f.extreme)) = true :=
      List.any_eq_true.mpr ⟨k, hk', htrue⟩
    rw [hnone] at hany
    cases hany
  cases hfk : f.kind with
  | bottom =>
    simp only [hfk, ↓reduceIte, Dir.flip, reduceCtorEq, decide_eq_false_iff_not, not_lt] at hkf
    simp only [hfk, ↓reduceIte, Dir.flip, reduceCtorEq, decide_eq_true_eq] at hbreak ⊢
    exact lt_of_lt_of_le hbreak hkf
  | top =>
    simp only [hfk, reduceCtorEq, ↓reduceIte, Dir.flip, decide_eq_false_iff_not, not_lt] at hkf
    simp only [hfk, reduceCtorEq, ↓reduceIte, Dir.flip, decide_eq_true_eq] at hbreak ⊢
    exact lt_of_le_of_lt hkf hbreak

private theorem same_pivot_dir_flip_extending {r : PenRule} {tie : PenTiePolicy}
    {bars : List (MergedBar P)} {b : MergedBar P} {f : LocalFractal P}
    {s t : PenOnlineState}
    (hf : (penPivots r bars tie).getLast? = some f)
    (hg : (penPivots r (bars ++ [b]) tie).getLast? = some f)
    (hs : penOnlineState r bars tie = some s)
    (ht : penOnlineState r (bars ++ [b]) tie = some t)
    (hdiff : s.dir ≠ t.dir) : t.phase = .extending := by
  have hf_scan : f ∈ scanLocalFractals bars :=
    penPivots_subset_scanLocalFractals r bars tie (List.mem_of_getLast? hf)
  have hrf := (scanLocalFractals_bars_getElem? bars hf_scan).2.2
  have hlt : f.center + 1 ≤ bars.length := by
    by_contra hgt
    have hnone : bars[f.first + 2]? = none := by
      apply List.getElem?_eq_none
      simp only [LocalFractal.center] at hgt
      omega
    rw [hnone] at hrf
    cases hrf
  have hdrop : (bars ++ [b]).drop (f.center + 1) = bars.drop (f.center + 1) ++ [b] := by
    rw [List.drop_append_of_le_length hlt]
  unfold penOnlineState at hs ht
  rw [hf] at hs
  rw [hg] at ht
  dsimp only at hs ht
  rw [hdrop] at ht
  set after := bars.drop (f.center + 1)
  set ahead := if f.kind = .bottom then Dir.up else Dir.down
  set back := ahead.flip
  set pred : MergedBar P → Bool := fun k =>
    if back = .up then decide (f.extreme < k.range.hi) else decide (k.range.lo < f.extreme)
  have hs_dir : s.dir = if after.any pred then back else ahead := by
    cases hrev : after.reverse with
    | nil =>
      rw [hrev] at hs
      cases hs
      rfl
    | cons _ _ =>
      rw [hrev] at hs
      cases hs
      rfl
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at ht
  cases ht
  have hany_app : (after ++ [b]).any pred = (after.any pred || pred b) := by
    simp [List.any_append]
  cases ha : after.any pred with
  | true =>
    exfalso
    apply hdiff
    rw [hs_dir, ha, hany_app, ha]
    simp
  | false =>
    cases hb : pred b with
    | false =>
      exfalso
      apply hdiff
      rw [hs_dir, ha, hany_app, ha, hb]
      simp
    | true =>
      have hdt : (if (after ++ [b]).any pred = true then back else ahead) = back := by
        rw [hany_app, ha, hb]
        simp
      have hext := beyond_flip_extends (f := f) (after := after) (b := b) ha hb
      change (if after.reverse.all (fun k =>
        let d := if (after ++ [b]).any pred = true then back else ahead
        if d = .up then decide ((if d = .up then k.range.hi else k.range.lo) < b.range.hi)
        else decide (b.range.lo < (if d = .up then k.range.hi else k.range.lo))) = true
        then PenPhase.extending else PenPhase.forming) = PenPhase.extending
      simp only [hdt]
      rw [hext]
      rfl

/-! ## 四种状态与编码 -/

/-- `PenOnlineState.code` 是单射。 -/
theorem code_injective : Function.Injective PenOnlineState.code := by
  intro ⟨d1, p1⟩ ⟨d2, p2⟩ h
  cases d1 <;> cases p1 <;> cases d2 <;> cases p2 <;> simp [PenOnlineState.code] at h ⊢

/-- 任意 `PenOnlineState` 的编码落在 `[(1, 0), (1, 1), (-1, 0), (-1, 1)]` 中。 -/
theorem code_mem (s : PenOnlineState) :
    s.code ∈ [((1 : Int), (0 : Nat)), (1, 1), (-1, 0), (-1, 1)] := by
  rcases s with ⟨d, p⟩
  cases d <;> cases p <;> simp [PenOnlineState.code]

/-- 列表 `[(1, 0), (1, 1), (-1, 0), (-1, 1)]` 中的每个元素都有对应的 `PenOnlineState`。 -/
theorem code_surjective_on :
    ∀ c ∈ [((1 : Int), (0 : Nat)), (1, 1), (-1, 0), (-1, 1)],
      ∃ s : PenOnlineState, s.code = c := by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨⟨.up, .forming⟩, rfl⟩
  · exact ⟨⟨.up, .extending⟩, rfl⟩
  · exact ⟨⟨.down, .forming⟩, rfl⟩
  · exact ⟨⟨.down, .extending⟩, rfl⟩

/-- 任意 `PenOnlineState` 必等于四种方向与阶段组合之一。 -/
theorem state_cases (s : PenOnlineState) :
    s = ⟨.up, .forming⟩ ∨ s = ⟨.up, .extending⟩ ∨
      s = ⟨.down, .forming⟩ ∨ s = ⟨.down, .extending⟩ := by
  rcases s with ⟨d, p⟩
  cases d <;> cases p <;> simp

/-- 四种状态都可达：各有一条无包含的合并 K 线列在老笔规则下落在该状态。 -/
theorem state_reachable (s : PenOnlineState) :
    ∃ bars : List (MergedBar Nat), IsInclusionFree bars ∧
      penOnlineState oldPenRule bars = some s := by
  rcases s with ⟨d, p⟩
  cases d <;> cases p
  · exact ⟨mkPointBars [2, 1, 2, 1], by decide⟩
  · exact ⟨mkPointBars [2, 1, 2], by decide⟩
  · exact ⟨mkPointBars [0, 1, 0, 1], by decide⟩
  · exact ⟨mkPointBars [0, 1, 0], by decide⟩

/-! ## 追加一根合并 K 线时的转移 -/

/-- 若追加后的整列无包含，且追加前的笔状态有值，则追加一根后仍有状态。 -/
theorem state_persists (r : PenRule) (tie : PenTiePolicy) (bars : List (MergedBar P))
    (b : MergedBar P) (hfree : IsInclusionFree (bars ++ [b]))
    (h : (penOnlineState r bars tie).isSome) :
    (penOnlineState r (bars ++ [b]) tie).isSome := by
  have _ := hfree
  have hne : penOnlineState r bars tie ≠ none := Option.isSome_iff_ne_none.mp h
  have hscan_ne : scanLocalFractals bars ≠ [] := by
    intro hnil
    exact hne ((item7_penOnlineState_none_equiv r bars tie).2.2.mpr hnil)
  have hpref : scanLocalFractals bars <+: scanLocalFractals (bars ++ [b]) :=
    scanFractalsFrom_append_prefix 0 bars b
  have hscan_ne' : scanLocalFractals (bars ++ [b]) ≠ [] := by
    intro hnil
    rw [hnil] at hpref
    exact hscan_ne (List.prefix_nil.mp hpref)
  apply Option.isSome_iff_ne_none.mpr
  intro hnone
  exact hscan_ne' ((item7_penOnlineState_none_equiv r (bars ++ [b]) tie).2.2.mp hnone)

/-- 带 `oneEvent091` 前提的连接表：追加一根无包含的合并 K 线且满足该前提时，前后状态落在连接表内。 -/
theorem transition_allowed091 (r : PenRule) (tie : PenTiePolicy) (bars : List (MergedBar P))
    (b : MergedBar P) (hfree : IsInclusionFree (bars ++ [b])) {s t : PenOnlineState}
    (hs : penOnlineState r bars tie = some s)
    (ht : penOnlineState r (bars ++ [b]) tie = some t)
    (hstep : oneEvent091 r tie bars b s = true) : allowed091 s t = true := by
  have _ := hfree
  unfold oneEvent091 at hstep
  cases hf : (penPivots r bars tie).getLast? with
  | none =>
    rw [hf] at hstep
    cases hstep
  | some f =>
    cases hg : (penPivots r (bars ++ [b]) tie).getLast? with
    | none =>
      rw [hf, hg] at hstep
      cases hstep
    | some g =>
      rw [hf, hg] at hstep
      dsimp only at hstep
      rcases Bool.or_eq_true _ _ |>.mp hstep with hsame | hnew
      · rcases Bool.and_eq_true _ _ |>.mp hsame with ⟨hcenter, hcond⟩
        have hc : f.center = g.center := beq_iff_eq.mp hcenter
        have hgf : g = f := localFractal_eq_of_center_eq
          (penPivots_subset_scanLocalFractals r bars tie (List.mem_of_getLast? hf))
          (penPivots_subset_scanLocalFractals r (bars ++ [b]) tie (List.mem_of_getLast? hg))
          hc
        rcases hgf.symm with rfl
        rcases Bool.or_eq_true _ _ |>.mp hcond with hform | hwithin
        · have hsp : s.phase = .forming := beq_iff_eq.mp hform
          by_cases hdir : s.dir = t.dir
          · rcases s with ⟨sd, sp⟩
            rcases t with ⟨td, tp⟩
            dsimp only at hsp hdir
            subst hsp
            subst hdir
            cases sd <;> cases tp <;> rfl
          · have htp : t.phase = .extending :=
              same_pivot_dir_flip_extending hf hg hs ht hdir
            rcases s with ⟨sd, sp⟩
            rcases t with ⟨td, tp⟩
            dsimp only at hsp htp
            subst hsp
            subst htp
            cases sd <;> cases td <;> rfl
        · have hf_scan : f ∈ scanLocalFractals bars :=
            penPivots_subset_scanLocalFractals r bars tie (List.mem_of_getLast? hf)
          have hrf := (scanLocalFractals_bars_getElem? bars hf_scan).2.2
          have hlt : f.center + 1 ≤ bars.length := by
            by_contra hgt
            have hnone : bars[f.first + 2]? = none := by
              apply List.getElem?_eq_none
              simp only [LocalFractal.center] at hgt
              omega
            rw [hnone] at hrf
            cases hrf
          have hdrop : (bars ++ [b]).drop (f.center + 1) = bars.drop (f.center + 1) ++ [b] :=
            List.drop_append_of_le_length hlt
          unfold penOnlineState at hs ht
          rw [hf] at hs
          rw [hg] at ht
          dsimp only at hs ht
          rw [hdrop] at ht
          set after := bars.drop (f.center + 1)
          set ahead := if f.kind = .bottom then Dir.up else Dir.down
          set back := ahead.flip
          set pred : MergedBar P → Bool := fun k =>
            if back = .up then decide (f.extreme < k.range.hi) else decide (k.range.lo < f.extreme)
          have hs_dir : s.dir = if after.any pred then back else ahead := by
            cases hrev : after.reverse with
            | nil => rw [hrev] at hs; cases hs; rfl
            | cons _ _ => rw [hrev] at hs; cases hs; rfl
          have ht_dir : t.dir = if (after ++ [b]).any pred then back else ahead := by
            cases hrev : (after ++ [b]).reverse with
            | nil => rw [hrev] at ht; cases ht; rfl
            | cons _ _ => rw [hrev] at ht; cases ht; rfl
          have hsame_dir : s.dir = t.dir := by
            rw [hs_dir, ht_dir, List.any_append]
            cases ha : after.any pred with
            | true => simp
            | false =>
              have hsd : s.dir = ahead := by rw [hs_dir, ha]; simp
              have hpb : pred b = false := by
                cases hfk : f.kind with
                | bottom =>
                  have hsd' : s.dir = .up := by simpa [ahead, hfk] using hsd
                  simp only [hsd', hfk, decide_eq_true_eq] at hwithin
                  simp only [pred, back, ahead, hfk, ↓reduceIte, Dir.flip, reduceCtorEq,
                    decide_eq_false_iff_not, not_lt]
                  exact hwithin
                | top =>
                  have hsd' : s.dir = .down := by simpa [ahead, hfk] using hsd
                  simp only [hsd', hfk, decide_eq_true_eq] at hwithin
                  simp only [pred, back, ahead, hfk, reduceCtorEq, ↓reduceIte, Dir.flip,
                    decide_eq_false_iff_not, not_lt]
                  exact hwithin
              simp [hpb]
          rcases s with ⟨sd, sp⟩
          rcases t with ⟨td, tp⟩
          dsimp only at hsame_dir
          subst hsame_dir
          cases sd <;> cases sp <;> cases tp <;> rfl
      · rcases Bool.and_eq_true _ _ |>.mp hnew with ⟨hform, hlen⟩
        have hsp : s.phase = .forming := beq_iff_eq.mp hform
        have hgl : g.center + 1 = bars.length := beq_iff_eq.mp hlen
        have hdrop : (bars ++ [b]).drop (g.center + 1) = [b] := by
          rw [hgl, List.drop_left]
        unfold penOnlineState at ht
        rw [hg] at ht
        dsimp only at ht
        rw [hdrop] at ht
        simp only [List.reverse_singleton, List.all_nil, ↓reduceIte, Option.some.injEq] at ht
        have htp : t.phase = .extending := by
          rw [← ht]
        rcases s with ⟨sd, sp⟩
        rcases t with ⟨td, tp⟩
        dsimp only at hsp htp
        subst hsp
        subst htp
        cases sd <;> cases td <;> rfl

/-- 若追加后的整列无包含，前状态为 `(1,1)`，后状态为 `some t`，且 `oneEvent091` 为真，则 `t.dir = .up`。 -/
theorem transition_from_up_extending (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P) (hfree : IsInclusionFree (bars ++ [b]))
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.up, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t)
    (hstep : oneEvent091 r tie bars b ⟨.up, .extending⟩ = true) : t.dir = .up := by
  have hall := transition_allowed091 r tie bars b hfree hs ht hstep
  rcases t with ⟨td, tp⟩
  cases td <;> cases tp <;> simp [allowed091] at hall ⊢

/-- 若追加后的整列无包含，前状态为 `(-1,1)`，后状态为 `some t`，且 `oneEvent091` 为真，则 `t.dir = .down`。 -/
theorem transition_from_down_extending (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P) (hfree : IsInclusionFree (bars ++ [b]))
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.down, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t)
    (hstep : oneEvent091 r tie bars b ⟨.down, .extending⟩ = true) : t.dir = .down := by
  have hall := transition_allowed091 r tie bars b hfree hs ht hstep
  rcases t with ⟨td, tp⟩
  cases td <;> cases tp <;> simp [allowed091] at hall ⊢

/-- 连接表里的每一种连接（含保持）都有实例：老笔规则、自然数价格上各给一条见证。 -/
theorem transition_realized (s t : PenOnlineState) (hst : allowed091 s t = true) :
    ∃ (bars : List (MergedBar Nat)) (b : MergedBar Nat), IsInclusionFree (bars ++ [b]) ∧
      penOnlineState oldPenRule bars = some s ∧
      penOnlineState oldPenRule (bars ++ [b]) = some t := by
  rcases s with ⟨sd, sp⟩
  rcases t with ⟨td, tp⟩
  cases sd <;> cases sp <;> cases td <;> cases tp <;> simp [allowed091] at hst
  · exact ⟨mkPointBars [2, 1, 3, 2], mkPointBar 1 4, by decide⟩
  · exact ⟨mkPointBars [2, 1, 2, 1], mkPointBar 3 4, by decide⟩
  · exact ⟨mkPointBars [2, 1, 2, 1], mkPointBar 0 4, by decide⟩
  · exact ⟨mkPointBars [2, 1, 2], mkPointBar 1 3, by decide⟩
  · exact ⟨mkPointBars [2, 1, 2], mkPointBar 3 3, by decide⟩
  · exact ⟨mkPointBars [1, 2, 1, 2], mkPointBar 3 4, by decide⟩
  · exact ⟨mkPointBars [1, 2, 0, 1], mkPointBar 2 4, by decide⟩
  · exact ⟨mkPointBars [1, 2, 1, 2], mkPointBar 0 4, by decide⟩
  · exact ⟨mkPointBars [0, 1, 0], mkPointBar 1 3, by decide⟩
  · exact ⟨mkPointBars [2, 3, 2], mkPointBar 1 3, by decide⟩

/-! ## 第二轮规范化输入辅助引理（私有） -/

-- 以下规范化无包含、来源跨度与尾端局部性辅助引理移植自第二轮核验草稿
-- `pre-research/fm-pre-w3-cex-penstate-r2/`（`NormalizeFree.lean`、`Provenance.lean`、`Locality.lean`）。

private def normAligns (d : Dir) (p a : MergedBar P) : Prop :=
  match d with
  | .up => p.range.strictUp a.range
  | .down => a.range.strictUp p.range

private theorem normFreeOfAlign {d : Dir} {p a : MergedBar P} (h : normAligns d p a) :
    ¬ hasInclusion p.range a.range := by
  cases d <;> simp only [normAligns, Bar.strictUp, hasInclusion, Bar.contains] at * <;> grind

private theorem normPersist (d : Dir) (p a b : MergedBar P) (h : normAligns d p a) :
    normAligns d p (mergePair d a b) := by
  cases d with
  | up => exact ⟨lt_of_lt_of_le h.1 (le_max_left _ _), lt_of_lt_of_le h.2 (le_max_left _ _)⟩
  | down => exact ⟨lt_of_le_of_lt (min_le_left _ _) h.1, lt_of_le_of_lt (min_le_left _ _) h.2⟩

private theorem normTurn (p a : MergedBar P) (h : ¬ hasInclusion p.range a.range) :
    normAligns (if p.range.hi < a.range.hi then .up else .down) p a := by
  split <;> simp only [normAligns, Bar.strictUp, hasInclusion, Bar.contains] at * <;> grind

private theorem normLoopFree (rem : List (Bar P)) (i : Nat) (d : Dir) (doneRev : List (MergedBar P))
    (a : MergedBar P)
    (hd : doneRev.IsChain (fun x y => ¬ hasInclusion y.range x.range))
    (ha : ∀ p ∈ doneRev.head?, normAligns d p a) :
    IsInclusionFree (klineNormalize.loop i d doneRev a rem) := by
  induction rem generalizing i d doneRev a with
  | nil =>
    exact List.isChain_reverse.mpr (List.isChain_cons.mpr ⟨fun p hp => normFreeOfAlign (ha p hp), hd⟩)
  | cons b bs ih =>
    simp only [klineNormalize.loop]
    split
    · apply ih _ _ _ _ hd
      exact fun p hp => normPersist d p a _ (ha p hp)
    · rename_i hn
      apply ih
      · exact List.isChain_cons.mpr ⟨fun p hp => normFreeOfAlign (ha p hp), hd⟩
      · by_cases hu : a.range.hi < b.hi <;>
          simpa [MergedBar.singleton, hu] using normTurn a (.singleton b i) hn

private theorem normalized_free (policy : InitIncludePolicy) (raw : List (Bar P)) :
    IsInclusionFree (klineNormalize policy raw) := by
  cases raw with
  | nil => exact .nil
  | cons x xs => exact normLoopFree xs 1 policy.initial [] _ .nil (by simp)

private def normInside (x : MergedBar P) : Prop :=
  x.source.first ≤ x.lowAt ∧ x.lowAt ≤ x.source.last ∧
  x.source.first ≤ x.highAt ∧ x.highAt ≤ x.source.last

private theorem normMergeFacts (d : Dir) (a : MergedBar P) (p : Bar P) (i : Nat)
    (ha : normInside a) (order : a.source.last < i) :
    let b := mergePair d a (.singleton p i)
    normInside b ∧ b.source.first = a.source.first ∧ b.source.last = i := by
  have lt : a.source.first < i := lt_of_le_of_lt a.source.ordered order
  cases d <;> simp [normInside, mergePair, MergedBar.singleton, Span.join,
    min_eq_left lt.le, max_eq_right order.le] at * <;> grind

private theorem normLoopProv (xs : List (Bar P)) (i : Nat) (d : Dir) (ds : List (MergedBar P))
    (a : MergedBar P) (ha : normInside a) (hs : ∀ x ∈ ds, normInside x)
    (hi : a.source.last + 1 = i)
    (hc : (a :: ds).IsChain fun x y => y.source.last + 1 = x.source.first) :
    let ys := klineNormalize.loop i d ds a xs
    (∀ x ∈ ys, normInside x) ∧ ys.IsChain (fun x y => x.source.last + 1 = y.source.first) := by
  induction xs generalizing i d ds a with
  | nil =>
    refine ⟨?_, List.isChain_reverse.mpr hc⟩
    simp only [klineNormalize.loop, List.mem_reverse, List.mem_cons]; grind
  | cons p ps ih =>
    simp only [klineNormalize.loop]
    split
    · obtain ⟨ins, first, last⟩ := normMergeFacts d a p i ha (by omega)
      exact ih _ _ _ _ ins hs (by omega) (List.isChain_cons.mpr
        ⟨fun x hx => (List.isChain_cons.mp hc).1 x hx |>.trans first.symm, (List.isChain_cons.mp hc).2⟩)
    · exact ih _ _ _ _ (by simp [normInside, MergedBar.singleton]) (by simp only [List.mem_cons]; grind)
        rfl (List.isChain_cons_cons.mpr ⟨hi, hc⟩)

private theorem normalized_provenance (p : InitIncludePolicy) (raw : List (Bar P)) :
    let bs := klineNormalize p raw
    (∀ x ∈ bs, normInside x) ∧ bs.IsChain (fun x y => x.source.last + 1 = y.source.first) := by
  cases raw with
  | nil => simp [klineNormalize]
  | cons x xs =>
    exact normLoopProv xs 1 p.initial [] (.singleton x 0)
      (by simp [normInside, MergedBar.singleton]) (by simp) rfl (by simp)

private def locAhead (f : LocalFractal P) := if f.kind = .bottom then Dir.up else Dir.down

private def locBeyond (d : Dir) (p : P) (b : MergedBar P) :=
  if d = .up then decide (p < b.range.hi) else decide (b.range.lo < p)

private def locTip (d : Dir) (b : MergedBar P) := if d = .up then b.range.hi else b.range.lo

private def locGoing (f : LocalFractal P) (xs : List (MergedBar P)) :=
  if xs.any (locBeyond (locAhead f).flip f.extreme) then (locAhead f).flip else locAhead f

private def locPhase (d : Dir) (xs : List (MergedBar P)) : PenPhase :=
  match xs.reverse with
  | [] => .extending
  | b :: ys => if ys.all (fun a => locBeyond d (locTip d a) b) then .extending else .forming

private def locReadTail (f : LocalFractal P) (xs : List (MergedBar P)) : PenOnlineState :=
  ⟨locGoing f xs, locPhase (locGoing f xs) xs⟩

private theorem locReadEq (r : PenRule) (tie : PenTiePolicy) (bs : List (MergedBar P))
    (f : LocalFractal P) (h : (penPivots r bs tie).getLast? = some f) :
    penOnlineState r bs tie = some (locReadTail f (bs.drop (f.center + 1))) := by
  rw [penOnlineState, h]
  cases hr : (bs.drop (f.center + 1)).reverse <;>
    simp [locReadTail, locPhase, locGoing, locAhead, locBeyond, locTip, hr]

private theorem locFirstCross (d : Dir) (p : P) (xs : List (MergedBar P)) (b : MergedBar P)
    (h : xs.any (locBeyond d p) = false) (hb : locBeyond d p b = true) :
    locPhase d (xs ++ [b]) = .extending := by
  simp only [locPhase, List.reverse_append, List.reverse_singleton, List.singleton_append]
  have hh : xs.reverse.all (fun a => locBeyond d (locTip d a) b) = true := by
    simp only [List.all_eq_true, List.mem_reverse]
    intro a ha
    have hx : locBeyond d p a = false := Bool.eq_false_iff.mpr ((List.any_eq_false.mp h) a ha)
    cases d <;> simp [locBeyond, locTip] at hb hx ⊢ <;> grind
  simp [hh]

private theorem locNoFlipForm (f : LocalFractal P) (xs : List (MergedBar P)) (b : MergedBar P)
    (h : (locReadTail f (xs ++ [b])).phase = .forming) :
    locGoing f xs = locGoing f (xs ++ [b]) := by
  by_cases old : xs.any (locBeyond (locAhead f).flip f.extreme) = true
  · simp [locGoing, List.any_append, old]
  · by_cases fresh : locBeyond (locAhead f).flip f.extreme b = true
    · have hc := locFirstCross _ _ _ _ (Bool.eq_false_iff.mpr old) fresh
      simp [locReadTail, locGoing, List.any_append, old, fresh, hc] at h
    · simp [locGoing, List.any_append, old, fresh]

private theorem local_no_flip_to_forming (r : PenRule) (tie : PenTiePolicy)
    (bs : List (MergedBar P)) (b : MergedBar P) (f g : LocalFractal P)
    (hf : (penPivots r bs tie).getLast? = some f)
    (hg : (penPivots r (bs ++ [b]) tie).getLast? = some g)
    (loc : g = f ∨ g.center + 1 = bs.length)
    {s t : PenOnlineState} (hs : penOnlineState r bs tie = some s)
    (ht : penOnlineState r (bs ++ [b]) tie = some t) (form : t.phase = .forming) :
    s.dir = t.dir := by
  rw [locReadEq _ _ _ _ hf] at hs
  rw [locReadEq _ _ _ _ hg] at ht
  cases Option.some.inj hs
  cases Option.some.inj ht
  rcases loc with rfl | hnew
  · by_cases hle : g.center + 1 ≤ bs.length
    · rw [List.drop_append_of_le_length hle] at form ⊢
      exact locNoFlipForm _ _ _ form
    · have h1 : bs.drop (g.center + 1) = [] := List.drop_eq_nil_of_le (by omega)
      have h2 : (bs ++ [b]).drop (g.center + 1) = [] := List.drop_eq_nil_of_le (by simp; omega)
      rw [h1, h2]
  · rw [hnew, List.drop_left] at form
    simp [locReadTail, locPhase] at form

private theorem source_last_lt_first_of_chain {bs : List (MergedBar P)}
    (hc : bs.IsChain (fun x y => x.source.last + 1 = y.source.first))
    {i j : Nat} (hij : i < j) (hj : j < bs.length) :
    bs[i].source.last < bs[j].source.first := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep := List.isChain_iff_getElem.mp hc j hj
    by_cases heq : i = j
    · subst heq; omega
    · have h1 : bs[i].source.last < bs[j].source.first := ih (by omega) (by omega)
      have h2 : bs[j].source.first ≤ bs[j].source.last := bs[j].source.ordered
      omega

private theorem extremeAt_lt_of_first_lt {policy : InitIncludePolicy} {raw : List (Bar P)}
    {bs : List (MergedBar P)} (hnorm : klineNormalize policy raw = bs)
    {u v : LocalFractal P} (hu : u ∈ scanLocalFractals bs) (hv : v ∈ scanLocalFractals bs)
    (hlt : u.first < v.first) : u.extremeAt < v.extremeAt := by
  subst hnorm
  obtain ⟨hins, hch⟩ := normalized_provenance policy raw
  have hum := (scanLocalFractals_bars_getElem? (klineNormalize policy raw) hu).2.1
  have hvm := (scanLocalFractals_bars_getElem? (klineNormalize policy raw) hv).2.1
  have hult : u.center < (klineNormalize policy raw).length := by
    by_contra hge
    have hnone := List.getElem?_eq_none (Nat.le_of_not_lt hge)
    rw [hnone] at hum; cases hum
  have hvlt : v.center < (klineNormalize policy raw).length := by
    by_contra hge
    have hnone := List.getElem?_eq_none (Nat.le_of_not_lt hge)
    rw [hnone] at hvm; cases hvm
  have huc : (klineNormalize policy raw)[u.center] = u.middle := by
    rw [List.getElem?_eq_getElem hult] at hum
    exact Option.some.inj hum
  have hvc : (klineNormalize policy raw)[v.center] = v.middle := by
    rw [List.getElem?_eq_getElem hvlt] at hvm
    exact Option.some.inj hvm
  have hclt : u.center < v.center := by simp only [LocalFractal.center]; omega
  have hsrc : u.middle.source.last < v.middle.source.first := by
    rw [← huc, ← hvc]
    exact source_last_lt_first_of_chain hch hclt hvlt
  have hiu := hins u.middle (huc ▸ List.getElem_mem hult)
  have hiv := hins v.middle (hvc ▸ List.getElem_mem hvlt)
  cases huk : u.kind <;> cases hvk : v.kind <;>
    simp only [LocalFractal.extremeAt, huk, hvk] <;>
    simp only [normInside] at hiu hiv <;> omega

private theorem extremeAt_le_of_first_le {policy : InitIncludePolicy} {raw : List (Bar P)}
    {bs : List (MergedBar P)} (hnorm : klineNormalize policy raw = bs)
    {u v : LocalFractal P} (hu : u ∈ scanLocalFractals bs) (hv : v ∈ scanLocalFractals bs)
    (hle : u.first ≤ v.first) : u.extremeAt ≤ v.extremeAt := by
  by_cases hlt : u.first < v.first
  · exact Nat.le_of_lt (extremeAt_lt_of_first_lt hnorm hu hv hlt)
  · have hfeq : u.first = v.first := by omega
    have hu_eq : u = v := by
      obtain ⟨hl1, hm1, hr1⟩ := scanLocalFractals_bars_getElem? bs hu
      obtain ⟨hl2, hm2, hr2⟩ := scanLocalFractals_bars_getElem? bs hv
      have hc : u.center = v.center := by simp only [LocalFractal.center]; omega
      rw [hfeq] at hl1 hr1
      rw [hc] at hm1
      have hle' : u.left = v.left := Option.some.inj (hl1.symm.trans hl2)
      have hme' : u.middle = v.middle := Option.some.inj (hm1.symm.trans hm2)
      have hre' : u.right = v.right := Option.some.inj (hr1.symm.trans hr2)
      cases u with
      | mk uf ul um ur uk ush =>
        cases v with
        | mk vf vl vm vr vk vsh =>
          dsimp only at hfeq hle' hme' hre'
          subst hfeq hle' hme' hre'
          have hke : uk = vk := by
            rw [ush] at vsh
            cases uk <;> cases vk <;> simp at vsh <;> rfl
          subst hke
          rfl
    subst hu_eq
    exact Nat.le_refl _

private theorem localFractal_shape_spec (f : LocalFractal P) :
    (f.kind = .top → f.left.range.strictUp f.middle.range ∧ f.middle.range.strictDown f.right.range) ∧
    (f.kind = .bottom → f.left.range.strictDown f.middle.range ∧ f.middle.range.strictUp f.right.range) := by
  have hsh := f.shape
  unfold classifyTriple at hsh
  constructor
  · intro hk
    rw [hk] at hsh
    dsimp only at hsh
    split at hsh
    · split at hsh
      · simp at hsh
      · split at hsh
        · exact ⟨‹_›, ‹_›⟩
        · simp at hsh
    · split at hsh
      · split at hsh
        · simp at hsh
        · split at hsh <;> simp at hsh
      · simp at hsh
  · intro hk
    rw [hk] at hsh
    dsimp only at hsh
    split at hsh
    · split at hsh
      · simp at hsh
      · split at hsh <;> simp at hsh
    · split at hsh
      · split at hsh
        · simp at hsh
        · split at hsh
          · exact ⟨‹_›, ‹_›⟩
          · simp at hsh
      · simp at hsh

private theorem localFractal_range_lo_of_bottom {f : LocalFractal P} (hk : f.kind = .bottom) :
    f.range.lo = f.extreme := by
  obtain ⟨h1, h2⟩ := (localFractal_shape_spec f).2 hk
  simp only [Bar.strictDown, Bar.strictUp] at h1 h2
  simp only [LocalFractal.range, hullInterval, List.foldl_cons, List.foldl_nil,
    LocalFractal.extreme, hk]
  rw [min_eq_left h1.1.le, min_eq_left h2.1.le]

private theorem localFractal_range_hi_of_top {f : LocalFractal P} (hk : f.kind = .top) :
    f.range.hi = f.extreme := by
  obtain ⟨h1, h2⟩ := (localFractal_shape_spec f).1 hk
  simp only [Bar.strictDown, Bar.strictUp] at h1 h2
  simp only [LocalFractal.range, hullInterval, List.foldl_cons, List.foldl_nil,
    LocalFractal.extreme, hk]
  rw [max_eq_left h1.2.le, max_eq_left h2.2.le]

private theorem validPenPair_bar_mem_range {r : PenRule} {bs : List (MergedBar P)}
    {u v : LocalFractal P} (hvp : ValidPenPair r bs u v)
    {idx : Nat} {k : MergedBar P}
    (hlo : u.center ≤ idx) (hhi : idx ≤ v.center) (hget : bs[idx]? = some k) :
    min u.extreme v.extreme ≤ k.range.lo ∧ k.range.hi ≤ max u.extreme v.extreme := by
  have hall := List.all_eq_true.mp hvp.2.2.2.2.2.2
  have hmem : k ∈ (bs.drop u.center).take (v.center - u.center + 1) := by
    have hsub : idx - u.center < v.center - u.center + 1 := by omega
    have hidx : u.center + (idx - u.center) = idx := by omega
    have hget' : ((bs.drop u.center).take (v.center - u.center + 1))[idx - u.center]? = some k := by
      rw [List.getElem?_take_of_lt hsub, List.getElem?_drop, hidx, hget]
    exact List.mem_of_getElem? hget'
  have hres := hall k hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hres
  exact hres

private theorem validPenPair_middle_range {r : PenRule} {bs : List (MergedBar P)}
    {u v w : LocalFractal P} (hvp : ValidPenPair r bs u v)
    (hw : w ∈ scanLocalFractals bs) (h1 : u.first ≤ w.first) (h2 : w.first ≤ v.first) :
    min u.extreme v.extreme ≤ w.middle.range.lo ∧ w.middle.range.hi ≤ max u.extreme v.extreme := by
  have hwm := (scanLocalFractals_bars_getElem? bs hw).2.1
  exact validPenPair_bar_mem_range hvp (by simp [LocalFractal.center]; omega)
    (by simp [LocalFractal.center]; omega) hwm

private theorem validPenPair_extreme_order {r : PenRule} {bs : List (MergedBar P)}
    {u v : LocalFractal P} (hvp : ValidPenPair r bs u v) :
    (u.kind = .bottom → u.extreme < v.extreme) ∧
    (u.kind = .top → v.extreme < u.extreme) := by
  have hne := hvp.1
  have hmid := hvp.2.2.2.2.1
  constructor
  · intro huk
    have hvk : v.kind = .top := by cases hv : v.kind <;> simp_all
    simp only [huk, ↓reduceIte, Bar.strictUp] at hmid
    simp only [LocalFractal.extreme, huk, hvk]
    exact lt_of_le_of_lt u.middle.range.ordered hmid.2
  · intro huk
    have hvk : v.kind = .bottom := by cases hv : v.kind <;> simp_all
    simp only [huk, reduceCtorEq, ↓reduceIte, Bar.strictUp] at hmid
    simp only [LocalFractal.extreme, huk, hvk]
    exact lt_of_le_of_lt v.middle.range.ordered hmid.2

private theorem validPenPair_left_crossing {policy : InitIncludePolicy} {raw : List (Bar P)}
    {r : PenRule} {bs : List (MergedBar P)} (hnorm : klineNormalize policy raw = bs)
    {u₁ u₂ v₁ v₂ : LocalFractal P}
    (hu₁ : u₁ ∈ scanLocalFractals bs) (hu₂ : u₂ ∈ scanLocalFractals bs)
    (huk : u₁.kind = u₂.kind) (hvk : v₁.kind = v₂.kind)
    (hu_le : u₁.first ≤ u₂.first) (hv_le : v₁.first ≤ v₂.first)
    (hveq : v₁.extreme = v₂.extreme)
    (h12 : ValidPenPair r bs u₁ v₂) (h21 : ValidPenPair r bs u₂ v₁) :
    ValidPenPair r bs u₁ v₁ := by
  have h12_ord := validPenPair_extreme_order h12
  have h21_ord := validPenPair_extreme_order h21
  have hu_at : u₁.extremeAt ≤ u₂.extremeAt := extremeAt_le_of_first_le hnorm hu₁ hu₂ hu_le
  have hrange_u₂ : min u₁.extreme v₂.extreme ≤ u₂.middle.range.lo ∧
      u₂.middle.range.hi ≤ max u₁.extreme v₂.extreme := by
    have hu2_le_v2 : u₂.first ≤ v₂.first := by have := h21.2.1; omega
    exact validPenPair_middle_range h12 hu₂ hu_le hu2_le_v2
  have hne12 : u₁.kind ≠ v₂.kind := h12.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hvk]; exact hne12
  · have := h21.2.1; omega
  · have := h21.2.2.1; simp only [LocalFractal.center] at *; omega
  · have := h21.2.2.2.1; omega
  · cases hk1 : u₁.kind with
    | bottom =>
      have hk2 : u₂.kind = .bottom := huk.symm.trans hk1
      have hvk2 : v₂.kind = .top := by cases h : v₂.kind <;> simp_all
      have hvk1 : v₁.kind = .top := hvk.trans hvk2
      have hlt12 : u₁.extreme < v₂.extreme := h12_ord.1 hk1
      have hu12_le : u₁.extreme ≤ u₂.extreme := by
        have h1 := hrange_u₂.1
        rw [min_eq_left hlt12.le] at h1
        simpa only [LocalFractal.extreme, hk2] using h1
      have hm12 := h12.2.2.2.2.1
      have hm21 := h21.2.2.2.2.1
      simp only [hk1, hk2, ↓reduceIte, Bar.strictUp] at hm12 hm21 ⊢
      refine ⟨?_, ?_⟩
      · simp only [LocalFractal.extreme, hk1, hk2] at hu12_le
        exact lt_of_le_of_lt hu12_le hm21.1
      · simp only [LocalFractal.extreme, hvk1, hvk2] at hveq
        rw [hveq]; exact hm12.2
    | top =>
      have hk2 : u₂.kind = .top := huk.symm.trans hk1
      have hvk2 : v₂.kind = .bottom := by cases h : v₂.kind <;> simp_all
      have hvk1 : v₁.kind = .bottom := hvk.trans hvk2
      have hlt12 : v₂.extreme < u₁.extreme := h12_ord.2 hk1
      have hu21_le : u₂.extreme ≤ u₁.extreme := by
        have h2 := hrange_u₂.2
        rw [max_eq_left hlt12.le] at h2
        simpa only [LocalFractal.extreme, hk2] using h2
      have hm12 := h12.2.2.2.2.1
      have hm21 := h21.2.2.2.2.1
      simp only [hk1, hk2, reduceCtorEq, ↓reduceIte, Bar.strictUp] at hm12 hm21 ⊢
      refine ⟨?_, ?_⟩
      · simp only [LocalFractal.extreme, hvk1, hvk2] at hveq
        rw [hveq]; exact hm12.1
      · simp only [LocalFractal.extreme, hk1, hk2] at hu21_le
        exact lt_of_lt_of_le hm21.2 hu21_le
  · intro hdisj
    have hd12 := h12.2.2.2.2.2.1 hdisj
    have hd21 := h21.2.2.2.2.2.1 hdisj
    cases hk1 : u₁.kind with
    | bottom =>
      have hk2 : u₂.kind = .bottom := huk.symm.trans hk1
      have hvk2 : v₂.kind = .top := by cases h : v₂.kind <;> simp_all
      have hvk1 : v₁.kind = .top := hvk.trans hvk2
      have hlt12 : u₁.extreme < v₂.extreme := h12_ord.1 hk1
      have hu12_le : u₁.extreme ≤ u₂.extreme := by
        have h1 := hrange_u₂.1
        rw [min_eq_left hlt12.le] at h1
        simpa only [LocalFractal.extreme, hk2] using h1
      simp only [hk1, hk2, ↓reduceIte, Bar.strictUp] at hd12 hd21 ⊢
      refine ⟨?_, ?_⟩
      · rw [localFractal_range_lo_of_bottom hk1]
        rw [localFractal_range_lo_of_bottom hk2] at hd21
        exact lt_of_le_of_lt hu12_le hd21.1
      · rw [localFractal_range_hi_of_top hvk1, hveq, ← localFractal_range_hi_of_top hvk2]
        exact hd12.2
    | top =>
      have hk2 : u₂.kind = .top := huk.symm.trans hk1
      have hvk2 : v₂.kind = .bottom := by cases h : v₂.kind <;> simp_all
      have hvk1 : v₁.kind = .bottom := hvk.trans hvk2
      have hlt12 : v₂.extreme < u₁.extreme := h12_ord.2 hk1
      have hu21_le : u₂.extreme ≤ u₁.extreme := by
        have h2 := hrange_u₂.2
        rw [max_eq_left hlt12.le] at h2
        simpa only [LocalFractal.extreme, hk2] using h2
      simp only [hk1, hk2, reduceCtorEq, ↓reduceIte, Bar.strictUp] at hd12 hd21 ⊢
      refine ⟨?_, ?_⟩
      · rw [localFractal_range_lo_of_bottom hvk1, hveq, ← localFractal_range_lo_of_bottom hvk2]
        exact hd12.1
      · rw [localFractal_range_hi_of_top hk1]
        rw [localFractal_range_hi_of_top hk2] at hd21
        exact lt_of_lt_of_le hd21.2 hu21_le
  · rw [List.all_eq_true]
    intro k hk
    have hlen12 : v₁.center - u₁.center + 1 ≤ v₂.center - u₁.center + 1 := by
      simp only [LocalFractal.center]; omega
    have hmem12 : k ∈ (bs.drop u₁.center).take (v₂.center - u₁.center + 1) := by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
      have hj_lt : j < v₁.center - u₁.center + 1 := by
        have := List.length_take_le (v₁.center - u₁.center + 1) (bs.drop u₁.center)
        omega
      have hj_drop : j < (bs.drop u₁.center).length := by
        have := List.length_take_le' (v₁.center - u₁.center + 1) (bs.drop u₁.center)
        omega
      have hget1 : ((bs.drop u₁.center).take (v₁.center - u₁.center + 1))[j] = (bs.drop u₁.center)[j] :=
        List.getElem_take
      rw [hget1]
      have : (bs.drop u₁.center)[j]? = ((bs.drop u₁.center).take (v₂.center - u₁.center + 1))[j]? := by
        rw [List.getElem?_take_of_lt (by omega)]
      have hsome : ((bs.drop u₁.center).take (v₂.center - u₁.center + 1))[j]? = some (bs.drop u₁.center)[j] := by
        rw [← this, List.getElem?_eq_getElem hj_drop]
      exact List.mem_of_getElem? hsome
    rw [hveq]
    exact List.all_eq_true.mp h12.2.2.2.2.2.2 k hmem12

private theorem validPenPair_not_better_left_between {r : PenRule} {bs : List (MergedBar P)}
    {u v u' : LocalFractal P} (hvp : ValidPenPair r bs u v)
    (hu' : u' ∈ scanLocalFractals bs) (h1 : u.first ≤ u'.first) (h2 : u'.first ≤ v.first) :
    penPivots.betterExtreme u' u = false := by
  by_contra hne
  have hbet : penPivots.betterExtreme u' u = true := Bool.eq_true_of_not_eq_false hne
  obtain ⟨hk, hlt⟩ := (Chan.Proofs.PenInvariantsPolarity.betterExtreme_eq_true_iff u' u).mp hbet
  have hrange := validPenPair_middle_range hvp hu' h1 h2
  have hord := validPenPair_extreme_order hvp
  cases huk : u.kind with
  | top =>
    have hlt' : u.extreme < u'.extreme := by simpa [huk] using hlt
    have hvu : v.extreme < u.extreme := hord.2 huk
    have hle : u'.extreme ≤ u.extreme := by
      have h2 := hrange.2
      rw [max_eq_left hvu.le] at h2
      have hk' : u'.kind = .top := hk.trans huk
      simpa only [LocalFractal.extreme, hk'] using h2
    exact not_lt_of_ge hle hlt'
  | bottom =>
    have hlt' : u'.extreme < u.extreme := by simpa [huk] using hlt
    have huv : u.extreme < v.extreme := hord.1 huk
    have hle : u.extreme ≤ u'.extreme := by
      have h1 := hrange.1
      rw [min_eq_left huv.le] at h1
      have hk' : u'.kind = .bottom := hk.trans huk
      simpa only [LocalFractal.extreme, hk'] using h1
    exact not_lt_of_ge hle hlt'

private theorem validPenPair_not_better_right_between {r : PenRule} {bs : List (MergedBar P)}
    {u v v' : LocalFractal P} (hvp : ValidPenPair r bs u v)
    (hv' : v' ∈ scanLocalFractals bs) (h1 : u.first ≤ v'.first) (h2 : v'.first ≤ v.first) :
    penPivots.betterExtreme v' v = false := by
  by_contra hne
  have hbet : penPivots.betterExtreme v' v = true := Bool.eq_true_of_not_eq_false hne
  obtain ⟨hk, hlt⟩ := (Chan.Proofs.PenInvariantsPolarity.betterExtreme_eq_true_iff v' v).mp hbet
  have hrange := validPenPair_middle_range hvp hv' h1 h2
  have hord := validPenPair_extreme_order hvp
  have hne_uv : u.kind ≠ v.kind := hvp.1
  cases hvk : v.kind with
  | top =>
    have huk : u.kind = .bottom := by cases hu : u.kind <;> simp_all
    have hlt' : v.extreme < v'.extreme := by simpa [hvk] using hlt
    have huv : u.extreme < v.extreme := hord.1 huk
    have hle : v'.extreme ≤ v.extreme := by
      have h2 := hrange.2
      rw [max_eq_right huv.le] at h2
      have hk' : v'.kind = .top := hk.trans hvk
      simpa only [LocalFractal.extreme, hk'] using h2
    exact not_lt_of_ge hle hlt'
  | bottom =>
    have huk : u.kind = .top := by cases hu : u.kind <;> simp_all
    have hlt' : v'.extreme < v.extreme := by simpa [hvk] using hlt
    have hvu : v.extreme < u.extreme := hord.2 huk
    have hle : v.extreme ≤ v'.extreme := by
      have h1 := hrange.1
      rw [min_eq_right hvu.le] at h1
      have hk' : v'.kind = .bottom := hk.trans hvk
      simpa only [LocalFractal.extreme, hk'] using h1
    exact not_lt_of_ge hle hlt'

private theorem scanFractalsFrom_append_cases (i : Nat) (bars : List (MergedBar P))
    (b : MergedBar P) :
    scanFractalsFrom i (bars ++ [b]) = scanFractalsFrom i bars ∨
      ∃ z, scanFractalsFrom i (bars ++ [b]) = scanFractalsFrom i bars ++ [z] ∧
        z.center + 1 = i + bars.length := by
  match bars with
  | [] => left; simp [scanFractalsFrom]
  | [_] => left; simp [scanFractalsFrom]
  | [x, y] =>
    simp only [List.cons_append, List.nil_append, scanFractalsFrom]
    split
    · right; exact ⟨⟨i, x, y, b, .top, ‹_›⟩, rfl, by simp [LocalFractal.center]⟩
    · right; exact ⟨⟨i, x, y, b, .bottom, ‹_›⟩, rfl, by simp [LocalFractal.center]⟩
    · left; rfl
  | x :: y :: z :: rest =>
    rcases scanFractalsFrom_append_cases (i + 1) (y :: z :: rest) b with heq | ⟨w, happ, hlen⟩
    · left
      simp only [List.cons_append] at heq
      simp only [List.cons_append, scanFractalsFrom, heq]
    · right
      simp only [List.cons_append] at happ
      refine ⟨w, ?_, by simp only [List.length_cons] at hlen ⊢; omega⟩
      simp only [List.cons_append, scanFractalsFrom, happ]
      split <;> simp
termination_by bars.length

private theorem scanLocalFractals_append_cases (bars : List (MergedBar P)) (b : MergedBar P) :
    scanLocalFractals (bars ++ [b]) = scanLocalFractals bars ∨
      ∃ z, scanLocalFractals (bars ++ [b]) = scanLocalFractals bars ++ [z] ∧
        z.center + 1 = bars.length := by
  simpa [scanLocalFractals] using scanFractalsFrom_append_cases 0 bars b

private theorem validPenPair_append_iff (r : PenRule) (bars : List (MergedBar P))
    (b : MergedBar P) {x y : LocalFractal P}
    (hx : x ∈ scanLocalFractals bars) (hy : y ∈ scanLocalFractals bars) :
    ValidPenPair r (bars ++ [b]) x y ↔ ValidPenPair r bars x y := by
  have hyr := (scanLocalFractals_bars_getElem? bars hy).2.2
  have hylt : y.center + 1 ≤ bars.length := by
    by_contra hgt
    have hnone : bars[y.first + 2]? = none := List.getElem?_eq_none (by simp [LocalFractal.center] at hgt; omega)
    rw [hnone] at hyr; cases hyr
  have hxr := (scanLocalFractals_bars_getElem? bars hx).2.2
  have hxlt : x.center ≤ bars.length := by
    by_contra hgt
    have hnone : bars[x.first + 2]? = none := List.getElem?_eq_none (by simp [LocalFractal.center] at hgt; omega)
    rw [hnone] at hxr; cases hxr
  unfold ValidPenPair
  have hslice : x.first + 3 ≤ y.first →
      ((bars ++ [b]).drop x.center).take (y.center - x.center + 1) =
        (bars.drop x.center).take (y.center - x.center + 1) := by
    intro hsep
    rw [List.drop_append_of_le_length hxlt]
    rw [List.take_append_of_le_length]
    rw [List.length_drop]
    simp only [LocalFractal.center] at hylt hxlt ⊢
    omega
  constructor <;> intro h <;> refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, ?_⟩
  · rw [← hslice h.2.1]; exact h.2.2.2.2.2.2
  · rw [hslice h.2.1]; exact h.2.2.2.2.2.2

private theorem linkPivot_congr {S : List (LocalFractal P)}
    {e1 e2 : LocalFractal P → LocalFractal P → Bool}
    (he : ∀ a ∈ S, ∀ b ∈ S, e1 a b = e2 a b)
    (pr : Option (PenPivotCluster P)) (x : LocalFractal P)
    (hpr : ∀ c ∈ pr, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ S) (hx : x ∈ S) :
    penPivots.linkPivot e1 pr x = penPivots.linkPivot e2 pr x := by
  cases pr with
  | none => rfl
  | some c =>
    simp only [penPivots.linkPivot]
    have hfilt : (c.first :: c.laterRev).filter (fun m => e1 m.1 x) =
        (c.first :: c.laterRev).filter (fun m => e2 m.1 x) :=
      List.filter_congr (fun m hm => he m.1 (hpr c (by simp) m hm) x hx)
    rw [hfilt]

private theorem rewindPivots_congr {S : List (LocalFractal P)}
    {e1 e2 : LocalFractal P → LocalFractal P → Bool}
    (he : ∀ a ∈ S, ∀ b ∈ S, e1 a b = e2 a b)
    (x : LocalFractal P) (hx : x ∈ S) :
    ∀ (st : List (PenPivotCluster P)),
      (∀ c ∈ st, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ S) →
      penPivots.rewindPivots e1 x st = penPivots.rewindPivots e2 x st
  | [], _ => by simp [penPivots.rewindPivots]
  | p :: rest, hst => by
    unfold penPivots.rewindPivots
    split
    · rw [linkPivot_congr he rest.head? x (fun c hc => hst c (List.mem_cons_of_mem _ (List.mem_of_head? hc))) hx]
      cases penPivots.linkPivot e2 rest.head? x with
      | some _ => rfl
      | none =>
        cases rest with
        | nil => rfl
        | cons _ earlier =>
          exact rewindPivots_congr he x hx earlier (fun c hc => hst c (by simp [hc]))
    · rfl

private theorem stepPivots_congr {S : List (LocalFractal P)}
    {e1 e2 : LocalFractal P → LocalFractal P → Bool}
    (he : ∀ a ∈ S, ∀ b ∈ S, e1 a b = e2 a b)
    (st : List (PenPivotCluster P)) (x : LocalFractal P)
    (hst : ∀ c ∈ st, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ S) (hx : x ∈ S) :
    penPivots.stepPivots e1 st x = penPivots.stepPivots e2 st x := by
  cases st with
  | nil => rfl
  | cons a rest =>
    simp only [penPivots.stepPivots]
    split
    · rw [linkPivot_congr he rest.head? x (fun c hc => hst c (List.mem_cons_of_mem _ (List.mem_of_head? hc))) hx]
    · split
      · rw [rewindPivots_congr he x hx (a :: rest) hst]
      · rw [linkPivot_congr he (some a) x (by simpa using hst a (by simp)) hx]
        cases penPivots.linkPivot e2 (some a) x with
        | some _ => rfl
        | none => rw [rewindPivots_congr he x hx rest (fun c hc => hst c (List.mem_cons_of_mem _ hc))]

private theorem foldl_stepPivots_congr {S : List (LocalFractal P)}
    {e1 e2 : LocalFractal P → LocalFractal P → Bool}
    (he : ∀ a ∈ S, ∀ b ∈ S, e1 a b = e2 a b)
    (xs : List (LocalFractal P)) (hxs : xs ⊆ S)
    (st : List (PenPivotCluster P)) (hst : StackInv S e1 st) :
    xs.foldl (penPivots.stepPivots e1) st = xs.foldl (penPivots.stepPivots e2) st := by
  induction xs generalizing st with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨hx, hrest⟩ := List.cons_subset.mp hxs
    have hmem : ∀ c ∈ st, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ S := fun c hc m hm => (hst c hc m hm).1
    have hstep := stepPivots_congr he st x hmem hx
    simp only [List.foldl_cons]
    rw [← hstep]
    exact ih hrest (penPivots.stepPivots e1 st x) (stepPivots_preserves_inv e1 st x hst hx).1

private theorem list_find?_congr {α : Type _} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.find?_cons, h x (by simp)]
    cases q x <;> [exact ih (fun y hy => h y (by simp [hy])); rfl]

private theorem list_findSome?_congr {α β : Type _} {l : List α} {f g : α → Option β}
    (h : ∀ x ∈ l, f x = g x) : l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.findSome?_cons, h x (by simp)]
    cases g x <;> [exact ih (fun y hy => h y (by simp [hy])); rfl]

private theorem penRepair_congr (tie : PenTiePolicy) (S : List (LocalFractal P))
    {e1 e2 : LocalFractal P → LocalFractal P → Bool}
    (he : ∀ a ∈ S, ∀ b ∈ S, e1 a b = e2 a b) :
    ∀ (xs : List (LocalFractal P)) (prior : Option (LocalFractal P)),
      xs ⊆ S → (∀ p ∈ prior, p ∈ S) →
      penPivots.penRepair tie e1 S prior xs = penPivots.penRepair tie e2 S prior xs
  | [], _, _, _ => by simp [penPivots.penRepair]
  | a :: rest, prior, hxs, hpr => by
    obtain ⟨ha, hrest⟩ := List.cons_subset.mp hxs
    have hnext : ∀ n ∈ rest.head?, n ∈ S := fun n hn => hrest (List.mem_of_head? hn)
    unfold penPivots.penRepair
    dsimp only
    have hprep' : (if prior.isNone then (a :: S).findSome? (fun x =>
        if penPivots.equalExtreme x a && rest.head?.all (e1 x ·) then
          (S.find? (e1 · x)).map (·, x)
        else none) else none) =
      (if prior.isNone then (a :: S).findSome? (fun x =>
        if penPivots.equalExtreme x a && rest.head?.all (e2 x ·) then
          (S.find? (e2 · x)).map (·, x)
        else none) else none) := by
      split
      · apply list_findSome?_congr
        intro x hx
        have hxS : x ∈ S := by rcases List.mem_cons.mp hx with rfl | h <;> assumption
        have hn : rest.head?.all (e1 x ·) = rest.head?.all (e2 x ·) := by
          cases hnh : rest.head? with
          | none => rfl
          | some n => exact he x hxS n (hnext n (by simp [hnh]))
        have hf : S.find? (e1 · x) = S.find? (e2 · x) :=
          list_find?_congr (fun y hy => he y hy x hxS)
        rw [hn, hf]
      · rfl
    have happ' : (if rest.head?.isNone then (a :: S).findSome? (fun x =>
        if penPivots.equalExtreme x a && prior.all (e1 · x) then
          (S.find? (e1 x ·)).map (x, ·)
        else none) else none) =
      (if rest.head?.isNone then (a :: S).findSome? (fun x =>
        if penPivots.equalExtreme x a && prior.all (e2 · x) then
          (S.find? (e2 x ·)).map (x, ·)
        else none) else none) := by
      split
      · apply list_findSome?_congr
        intro x hx
        have hxS : x ∈ S := by rcases List.mem_cons.mp hx with rfl | h <;> assumption
        have hp : prior.all (e1 · x) = prior.all (e2 · x) := by
          cases hph : prior with
          | none => rfl
          | some p => exact he p (hpr p (by simp [hph])) x hxS
        have hf : S.find? (e1 x ·) = S.find? (e2 x ·) :=
          list_find?_congr (fun y hy => he x hxS y hy)
        rw [hp, hf]
      · rfl
    have hrep : S.find? (fun x => penPivots.preferPivot tie x a && prior.all (e1 · x) && rest.head?.all (e1 x ·)) =
        S.find? (fun x => penPivots.preferPivot tie x a && prior.all (e2 · x) && rest.head?.all (e2 x ·)) := by
      apply list_find?_congr
      intro x hxS
      have hp : prior.all (e1 · x) = prior.all (e2 · x) := by
        cases hph : prior with
        | none => rfl
        | some p => exact he p (hpr p (by simp [hph])) x hxS
      have hn : rest.head?.all (e1 x ·) = rest.head?.all (e2 x ·) := by
        cases hnh : rest.head? with
        | none => rfl
        | some n => exact he x hxS n (hnext n (by simp [hnh]))
      rw [hp, hn]
    have hins : (rest.head?.bind fun b =>
        let interior := S.filter (fun x => decide (a.first < x.first) && decide (x.first < b.first))
        interior.findSome? fun x =>
          if e1 a x then (interior.find? (fun y => e1 x y && e1 y b)).map (x, ·) else none) =
      (rest.head?.bind fun b =>
        let interior := S.filter (fun x => decide (a.first < x.first) && decide (x.first < b.first))
        interior.findSome? fun x =>
          if e2 a x then (interior.find? (fun y => e2 x y && e2 y b)).map (x, ·) else none) := by
      cases hnh : rest.head? with
      | none => rfl
      | some b =>
        have hbS : b ∈ S := hnext b (by simp [hnh])
        simp only [Option.bind_some]
        set interior := S.filter (fun x => decide (a.first < x.first) && decide (x.first < b.first))
        have hint : interior ⊆ S := fun x hx => (List.mem_filter.mp hx).1
        apply list_findSome?_congr
        intro x hx
        have hxS : x ∈ S := hint hx
        have hax : e1 a x = e2 a x := he a ha x hxS
        have hfy : interior.find? (fun y => e1 x y && e1 y b) =
            interior.find? (fun y => e2 x y && e2 y b) := by
          apply list_find?_congr
          intro y hy
          rw [he x hxS y (hint hy), he y (hint hy) b hbS]
        rw [hax, hfy]
    rw [hprep', happ', hrep, hins]
    rw [penRepair_congr tie S he rest (some a) hrest (by simpa using ha)]

private theorem saturatePivots_congr (tie : PenTiePolicy) (S : List (LocalFractal P))
    {e1 e2 : LocalFractal P → LocalFractal P → Bool}
    (he : ∀ a ∈ S, ∀ b ∈ S, e1 a b = e2 a b)
    (fuel : Nat) (xs : List (LocalFractal P))
    (hsub : xs ⊆ S) (hch : xs.IsChain (EdgeRel e1)) :
    penPivots.saturatePivots tie e1 S fuel xs = penPivots.saturatePivots tie e2 S fuel xs := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ f ih =>
    simp only [penPivots.saturatePivots]
    rw [penRepair_congr tie S he xs none hsub (by simp)]
    cases hrep : penPivots.penRepair tie e2 S none xs with
    | none => rfl
    | some ys =>
      have hrep1 : penPivots.penRepair tie e1 S none xs = some ys := by
        rw [penRepair_congr tie S he xs none hsub (by simp)]; exact hrep
      obtain ⟨hys_sub, hys_ch, _, _⟩ :=
        penRepair_preserves_all tie e1 S xs none ys hsub hch (by simp) hrep1
      exact ih ys hys_sub hys_ch

private theorem penPivots_eq_of_scan_eq (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P)
    (hscan : scanLocalFractals (bars ++ [b]) = scanLocalFractals bars) :
    penPivots r (bars ++ [b]) tie = penPivots r bars tie := by
  unfold penPivots
  dsimp only
  rw [hscan]
  set S := scanLocalFractals bars
  set e1 : LocalFractal P → LocalFractal P → Bool := fun x y => decide (ValidPenPair r (bars ++ [b]) x y)
  set e2 : LocalFractal P → LocalFractal P → Bool := fun x y => decide (ValidPenPair r bars x y)
  have he : ∀ x ∈ S, ∀ y ∈ S, e1 x y = e2 x y := by
    intro x hx y hy
    simp only [e1, e2, decide_eq_decide]
    exact validPenPair_append_iff r bars b hx hy
  have hfold : S.foldl (penPivots.stepPivots e1) [] = S.foldl (penPivots.stepPivots e2) [] :=
    foldl_stepPivots_congr he S (fun _ h => h) [] (by simp [StackInv])
  rw [hfold]
  have hst : StackInv S e2 (S.foldl (penPivots.stepPivots e2) []) :=
    (foldl_stepPivots_inv e2 S (fun _ h => h) [] (by simp [StackInv])).1
  set anc := ((S.foldl (penPivots.stepPivots e2) []).head?.map
    (fun c => (c.first.1 :: c.first.2).reverse)).getD []
  have hsub : anc ⊆ S := by
    cases h : S.foldl (penPivots.stepPivots e2) [] with
    | nil => simp [anc, h]
    | cons c cs =>
      have hm := hst c (by simp [h]) c.first (by simp)
      intro u hu
      simp only [anc, h, List.head?_cons, Option.map_some, Option.getD_some, List.mem_reverse,
        List.mem_cons] at hu
      rcases hu with rfl | hu'
      · exact hm.1
      · exact hm.2.1 hu'
  have hch2 : anc.IsChain (EdgeRel e2) := by
    cases h : S.foldl (penPivots.stepPivots e2) [] with
    | nil => simp [anc, h]
    | cons c cs =>
      have hm := hst c (by simp [h]) c.first (by simp)
      simpa [anc, h] using hm.2.2
  have hch1 : anc.IsChain (EdgeRel e1) := by
    have haux : ∀ (l : List (LocalFractal P)), l ⊆ S → l.IsChain (EdgeRel e2) → l.IsChain (EdgeRel e1) := by
      intro l
      induction l with
      | nil => intro _ _; exact .nil
      | cons x xs ih =>
        intro hl hch
        cases xs with
        | nil => exact List.isChain_singleton x
        | cons y ys =>
          obtain ⟨hxy, htail⟩ := List.isChain_cons_cons.mp hch
          refine List.isChain_cons_cons.mpr ⟨?_, ih (fun u hu => hl (List.mem_cons_of_mem _ hu)) htail⟩
          simp only [EdgeRel] at hxy ⊢
          rw [he x (hl (by simp)) y (hl (by simp))]
          exact hxy
    exact haux anc hsub hch2
  exact saturatePivots_congr tie S he (2 * S.length ^ 2 + 1) anc hsub hch1

/-! ## 第二层：在线折栈顶峰守恒与末分型锚链分析（私有） -/

private def HasPeakGe (z : LocalFractal P) (above : List (PenPivotCluster P)) : Prop :=
  ∃ T ∈ above, T.first.1.kind = z.kind ∧ penPivots.betterExtreme z T.first.1 = false

private def StackTimeOrdR2 : List (PenPivotCluster P) → Prop
  | [] => True
  | c :: rest =>
    (∀ d ∈ rest, ∀ m ∈ c.first :: c.laterRev, ∀ dm ∈ d.first :: d.laterRev, dm.1.first < m.1.first) ∧
    StackTimeOrdR2 rest

private def StackNoBypass (edge : LocalFractal P → LocalFractal P → Bool)
    (z : LocalFractal P) (seen : List (LocalFractal P)) (st : List (PenPivotCluster P)) : Prop :=
  ∀ above c below, st = above ++ c :: below →
    (∃ m ∈ c.first :: c.laterRev, ∃ x ∈ seen,
      penPivots.equalExtreme x z = true ∧ edge m.1 x = true) →
    HasPeakGe z above

private theorem equalExtreme_iff_r2 (x a : LocalFractal P) :
    penPivots.equalExtreme x a = true ↔ x.kind = a.kind ∧ x.extreme = a.extreme := by
  simp [penPivots.equalExtreme]

private theorem betterExtreme_iff_r2 (x a : LocalFractal P) :
    penPivots.betterExtreme x a = true ↔
      x.kind = a.kind ∧ (if a.kind = .top then a.extreme < x.extreme else x.extreme < a.extreme) :=
  Chan.Proofs.PenInvariantsPolarity.betterExtreme_eq_true_iff x a

private theorem betterExtreme_false_of_better_trans {z w t : LocalFractal P}
    (hwz : penPivots.betterExtreme w t = true)
    (htz : penPivots.betterExtreme z t = false) (htk : t.kind = z.kind) :
    w.kind = z.kind ∧ penPivots.betterExtreme z w = false := by
  rw [betterExtreme_iff_r2] at hwz
  refine ⟨hwz.1.trans htk, ?_⟩
  by_contra hne
  have hzw : penPivots.betterExtreme z w = true := Bool.eq_true_of_not_eq_false hne
  rw [betterExtreme_iff_r2] at hzw
  have hzt : penPivots.betterExtreme z t = true := by
    rw [betterExtreme_iff_r2]
    refine ⟨htk.symm, ?_⟩
    cases hz : z.kind
    · have ht1 : t.kind = .top := htk.trans hz
      have hw1 : w.kind = .top := hwz.1.trans ht1
      simp only [ht1, hw1, ↓reduceIte] at hwz hzw ⊢
      exact lt_trans hwz.2 hzw.2
    · have ht1 : t.kind = .bottom := htk.trans hz
      have hw1 : w.kind = .bottom := hwz.1.trans ht1
      simp only [ht1, hw1, reduceCtorEq, ↓reduceIte] at hwz hzw ⊢
      exact lt_trans hzw.2 hwz.2
  simp [htz] at hzt

private theorem betterExtreme_false_of_not_better_trans {z u t : LocalFractal P}
    (huk : u.kind = t.kind) (hntu : penPivots.betterExtreme t u = false)
    (htk : t.kind = z.kind) (htz : penPivots.betterExtreme z t = false) :
    u.kind = z.kind ∧ penPivots.betterExtreme z u = false := by
  refine ⟨huk.trans htk, ?_⟩
  by_contra hne
  have hzu : penPivots.betterExtreme z u = true := Bool.eq_true_of_not_eq_false hne
  rw [betterExtreme_iff_r2] at hzu
  have hntu' : ¬ (if u.kind = .top then u.extreme < t.extreme else t.extreme < u.extreme) := by
    intro hlt
    have : penPivots.betterExtreme t u = true := (betterExtreme_iff_r2 t u).mpr ⟨huk.symm, hlt⟩
    simp [hntu] at this
  have hzt : penPivots.betterExtreme z t = true := by
    rw [betterExtreme_iff_r2]
    refine ⟨htk.symm, ?_⟩
    cases hz : z.kind
    · have ht1 : t.kind = .top := htk.trans hz
      have hu1 : u.kind = .top := huk.trans ht1
      simp only [ht1, hu1, ↓reduceIte, not_lt] at hzu hntu' ⊢
      exact lt_of_le_of_lt hntu' hzu.2
    · have ht1 : t.kind = .bottom := htk.trans hz
      have hu1 : u.kind = .bottom := huk.trans ht1
      simp only [ht1, hu1, reduceCtorEq, ↓reduceIte, not_lt] at hzu hntu' ⊢
      exact lt_of_lt_of_le hzu.2 hntu'
  simp [htz] at hzt

private theorem betterExtreme_of_eq_left {w z t : LocalFractal P}
    (heq : penPivots.equalExtreme w z = true) (hzt : penPivots.betterExtreme z t = true) :
    penPivots.betterExtreme w t = true := by
  rw [equalExtreme_iff_r2] at heq
  rw [betterExtreme_iff_r2] at hzt ⊢
  exact ⟨heq.1.trans hzt.1, by rw [heq.2]; exact hzt.2⟩

private theorem betterExtreme_of_eq_right {w a b : LocalFractal P}
    (hwa : penPivots.betterExtreme w a = true) (hab : penPivots.equalExtreme a b = true) :
    penPivots.betterExtreme w b = true := by
  rw [equalExtreme_iff_r2] at hab
  rw [betterExtreme_iff_r2] at hwa ⊢
  exact ⟨hwa.1.trans hab.1, by rw [← hab.1, ← hab.2]; exact hwa.2⟩

private theorem not_betterExtreme_of_eq {w z : LocalFractal P}
    (heq : penPivots.equalExtreme w z = true) :
    penPivots.betterExtreme z w = false := by
  rw [equalExtreme_iff_r2] at heq
  by_contra hne
  have h := (betterExtreme_iff_r2 z w).mp (Bool.eq_true_of_not_eq_false hne)
  cases hw : w.kind <;> simp [hw, heq.2] at h

private theorem linkPivot_some_of_mem {edge : LocalFractal P → LocalFractal P → Bool}
    {c : PenPivotCluster P} {x : LocalFractal P}
    {m : LocalFractal P × List (LocalFractal P)}
    (hm : m ∈ c.first :: c.laterRev) (he : edge m.1 x = true) :
    ∃ res, penPivots.linkPivot edge (some c) x = some res ∧ res.1 = x := by
  simp only [penPivots.linkPivot]
  have hne : ((c.first :: c.laterRev).filter (fun m => edge m.1 x)) ≠ [] := by
    intro hnil
    have hmem : m ∈ (c.first :: c.laterRev).filter (fun m => edge m.1 x) :=
      List.mem_filter.mpr ⟨hm, he⟩
    rw [hnil] at hmem
    simp at hmem
  cases hf : (c.first :: c.laterRev).filter (fun m => edge m.1 x) with
  | nil => exact absurd hf hne
  | cons u us => exact ⟨(x, u.1 :: u.2), rfl, rfl⟩

private theorem linkPivot_some_info {edge : LocalFractal P → LocalFractal P → Bool}
    {pr : Option (PenPivotCluster P)} {x : LocalFractal P}
    {res : LocalFractal P × List (LocalFractal P)}
    (h : penPivots.linkPivot edge pr x = some res) :
    res.1 = x ∧
    (pr = none → res.2 = []) ∧
    (∀ c, pr = some c → ∃ m ∈ c.first :: c.laterRev, res.2 = m.1 :: m.2 ∧ edge m.1 x = true) := by
  cases pr with
  | none =>
    simp only [penPivots.linkPivot, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ => rfl, fun _ hc => by cases hc⟩
  | some c =>
    simp only [penPivots.linkPivot, Option.map_eq_some_iff] at h
    obtain ⟨m, hhead, rfl⟩ := h
    have hfilt := List.mem_filter.mp (List.mem_of_head? hhead)
    exact ⟨rfl, fun hc => (by cases hc), fun c' hc => by
      cases Option.some.inj hc
      exact ⟨m, hfilt.1, rfl, hfilt.2⟩⟩

private theorem rewindPivots_spec (r : PenRule) (bars : List (MergedBar P))
    (w : LocalFractal P) (hw_scan : w ∈ scanLocalFractals bars) :
    ∀ (st : List (PenPivotCluster P)) (k0 : FractalKind) (ys : List (PenPivotCluster P)),
      Chan.Proofs.PenInvariantsPolarity.StackPolInv k0 st →
      StackTimeOrdR2 st →
      (∀ c ∈ st, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ scanLocalFractals bars ∧ m.1.first < w.first) →
      (∀ h : st ≠ [], (st.head h).first.1.kind = w.kind) →
      penPivots.rewindPivots (fun a b => decide (ValidPenPair r bars a b)) w st = some ys →
      ∃ (popped rest : List (PenPivotCluster P)) (m : LocalFractal P × List (LocalFractal P)),
        st = popped ++ rest ∧
        popped ≠ [] ∧
        ys = ⟨m, []⟩ :: rest ∧
        m.1 = w ∧
        (∀ d ∈ popped, d.first.1.kind = w.kind → penPivots.betterExtreme w d.first.1 = true) ∧
        (∀ d ∈ rest.head?, ∃ dm ∈ d.first :: d.laterRev,
          m.2 = dm.1 :: dm.2 ∧ ValidPenPair r bars dm.1 w) ∧
        (rest = [] → m.2 = []) ∧
        StackTimeOrdR2 ys := by
  intro st
  match st with
  | [] =>
    intro _ _ _ _ _ _ hrew
    simp [penPivots.rewindPivots] at hrew
  | p :: rest =>
    intro k0 ys hpol htime hmem hhead hrew
    unfold penPivots.rewindPivots at hrew
    by_cases hbet : penPivots.betterExtreme w p.first.1 = true
    · simp only [hbet, ↓reduceIte] at hrew
      cases hlink : penPivots.linkPivot (fun a b => decide (ValidPenPair r bars a b)) rest.head? w with
      | some m =>
        simp only [hlink, Option.some.injEq] at hrew
        subst ys
        obtain ⟨hm1, hmnil, hmsome⟩ := linkPivot_some_info hlink
        refine ⟨[p], rest, m, rfl, by simp, rfl, hm1, ?_, ?_, fun hnil => hmnil (by simp [hnil]), ?_⟩
        · intro d hd _
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd; exact hbet
        · intro d hd
          obtain ⟨dm, hdm, hpref, he⟩ := hmsome d hd
          exact ⟨dm, hdm, hpref, of_decide_eq_true he⟩
        · refine ⟨?_, htime.2⟩
          intro d hd u hu dm hdm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          subst hu
          rw [hm1]
          exact (hmem d (List.mem_cons_of_mem _ hd) dm hdm).2
      | none =>
        simp only [hlink] at hrew
        cases rest with
        | nil => cases hrew
        | cons q earlier =>
          cases earlier with
          | nil =>
            simp [penPivots.rewindPivots] at hrew
          | cons e es =>
            have hpq : p.first.1.kind ≠ q.first.1.kind := (List.isChain_cons_cons.mp hpol.alt).1
            have hqe : q.first.1.kind ≠ e.first.1.kind :=
              (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hpol.alt).2).1
            have hpol_e : Chan.Proofs.PenInvariantsPolarity.StackPolInv k0 (e :: es) := {
              nonempty := by simp
              cluster_eq := fun c hc => hpol.cluster_eq c (by simp [hc])
              alt := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hpol.alt).2).2
              bottom_kind := by simpa using hpol.bottom_kind
            }
            have hpk : p.first.1.kind = w.kind := hhead (by simp)
            have hqk : q.first.1.kind ≠ w.kind := fun h => hpq (hpk.trans h.symm)
            have hek : e.first.1.kind = w.kind := by
              cases hp1 : p.first.1.kind <;> cases hq1 : q.first.1.kind <;>
                cases he1 : e.first.1.kind <;> simp_all
            obtain ⟨pop', rest', m, hst_e, hpop_ne, hys_eq, hm1, hpop_bet, hlink_d, hnil_m, htime_ys⟩ :=
              rewindPivots_spec r bars w hw_scan (e :: es) k0 ys hpol_e htime.2.2
                (fun c hc => hmem c (by simp [hc])) (fun _ => hek) hrew
            refine ⟨p :: q :: pop', rest', m, ?_, by simp, hys_eq, hm1, ?_, hlink_d, hnil_m, htime_ys⟩
            · simp [hst_e]
            · intro d hd hdk
              simp only [List.mem_cons] at hd
              rcases hd with rfl | rfl | hd'
              · exact hbet
              · exact absurd hdk hqk
              · exact hpop_bet d hd' hdk
    · simp [hbet] at hrew
termination_by st => st.length

private theorem rewindPivots_some_of_no_peak (edge : LocalFractal P → LocalFractal P → Bool)
    (w z : LocalFractal P) (heq : penPivots.equalExtreme w z = true) :
    ∀ (above : List (PenPivotCluster P)) (c : PenPivotCluster P) (below : List (PenPivotCluster P)),
      (above ++ c :: below).IsChain (fun c1 c2 => c1.first.1.kind ≠ c2.first.1.kind) →
      (∀ h : above ++ c :: below ≠ [], ((above ++ c :: below).head h).first.1.kind = w.kind) →
      ¬ HasPeakGe z above →
      (∃ m ∈ c.first :: c.laterRev, edge m.1 w = true) →
      c.first.1.kind ≠ w.kind →
      ∃ ys, penPivots.rewindPivots edge w (above ++ c :: below) = some ys := by
  intro above
  match above with
  | [] =>
    intro c below _ hhead _ _ hck
    exact absurd (hhead (by simp)) hck
  | [p] =>
    intro c below _ hhead hno hm _
    have hpk : p.first.1.kind = w.kind := hhead (by simp)
    have hwk : w.kind = z.kind := (equalExtreme_iff_r2 w z).mp heq |>.1
    have hzt : penPivots.betterExtreme z p.first.1 = true := by
      by_contra hne
      exact hno ⟨p, by simp, hpk.trans hwk, Bool.eq_false_iff.mpr hne⟩
    have hbet : penPivots.betterExtreme w p.first.1 = true := betterExtreme_of_eq_left heq hzt
    obtain ⟨m, hm_mem, hm_edge⟩ := hm
    obtain ⟨res, hlink, _⟩ := linkPivot_some_of_mem hm_mem hm_edge
    refine ⟨⟨res, []⟩ :: c :: below, ?_⟩
    simp [penPivots.rewindPivots, hbet, hlink]
  | p :: q :: rest =>
    intro c below halt hhead hno hm hck
    have hpk : p.first.1.kind = w.kind := hhead (by simp)
    have hwk : w.kind = z.kind := (equalExtreme_iff_r2 w z).mp heq |>.1
    have hzt : penPivots.betterExtreme z p.first.1 = true := by
      by_contra hne
      exact hno ⟨p, by simp, hpk.trans hwk, Bool.eq_false_iff.mpr hne⟩
    have hbet : penPivots.betterExtreme w p.first.1 = true := betterExtreme_of_eq_left heq hzt
    simp only [List.cons_append]
    unfold penPivots.rewindPivots
    simp only [hbet, ↓reduceIte]
    cases hlink : penPivots.linkPivot edge (q :: (rest ++ c :: below)).head? w with
    | some res => exact ⟨⟨res, []⟩ :: q :: (rest ++ c :: below), rfl⟩
    | none =>
      have hpq : p.first.1.kind ≠ q.first.1.kind := (List.isChain_cons_cons.mp halt).1
      have halt' : (rest ++ c :: below).IsChain (fun c1 c2 => c1.first.1.kind ≠ c2.first.1.kind) := by
        have h2 := (List.isChain_cons_cons.mp halt).2
        change (q :: (rest ++ c :: below)).IsChain _ at h2
        cases hrc : rest ++ c :: below with
        | nil => exact .nil
        | cons d ds =>
          rw [hrc] at h2
          exact (List.isChain_cons_cons.mp h2).2
      have hhead' : ∀ h : rest ++ c :: below ≠ [], ((rest ++ c :: below).head h).first.1.kind = w.kind := by
        intro h
        have hq_ne : q.first.1.kind ≠ ((rest ++ c :: below).head h).first.1.kind := by
          have h2 := (List.isChain_cons_cons.mp halt).2
          change (q :: (rest ++ c :: below)).IsChain _ at h2
          revert h h2
          cases rest ++ c :: below with
          | nil => intro h _; exact absurd rfl h
          | cons d ds => intro _ h2; exact (List.isChain_cons_cons.mp h2).1
        cases hp1 : p.first.1.kind <;> cases hq1 : q.first.1.kind <;>
          cases hd1 : ((rest ++ c :: below).head h).first.1.kind <;> simp_all
      have hno' : ¬ HasPeakGe z rest := fun ⟨T, hT, hTk, hTb⟩ =>
        hno ⟨T, by simp [hT], hTk, hTb⟩
      exact rewindPivots_some_of_no_peak edge w z heq rest c below halt' hhead' hno' hm hck

private theorem suffix_split_of_append_eq {α : Type _} {a b c d : List α}
    (h : a ++ b = c ++ d) :
    (∃ mid, c = a ++ mid ∧ b = mid ++ d) ∨ (∃ mid, a = c ++ mid ∧ d = mid ++ b) := by
  induction a generalizing c with
  | nil =>
    left; exact ⟨c, by simp, by simpa using h⟩
  | cons x xs ih =>
    cases c with
    | nil =>
      right; exact ⟨x :: xs, by simp, by simpa using h.symm⟩
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, htail⟩ := h
      rcases ih htail with ⟨mid, rfl, rfl⟩ | ⟨mid, rfl, rfl⟩
      · left; exact ⟨mid, by simp, rfl⟩
      · right; exact ⟨mid, by simp, rfl⟩

private theorem rewindPivots_peak_persist (r : PenRule) (bars : List (MergedBar P))
    (z w : LocalFractal P) (hw_scan : w ∈ scanLocalFractals bars)
    {k0 : FractalKind} {st ys : List (PenPivotCluster P)}
    (hpol : Chan.Proofs.PenInvariantsPolarity.StackPolInv k0 st)
    (htime : StackTimeOrdR2 st)
    (hmem : ∀ c ∈ st, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ scanLocalFractals bars ∧ m.1.first < w.first)
    (hhead : ∀ h : st ≠ [], (st.head h).first.1.kind = w.kind)
    (hrew : penPivots.rewindPivots (fun a b => decide (ValidPenPair r bars a b)) w st = some ys)
    {above above' below : List (PenPivotCluster P)} {c : PenPivotCluster P}
    (hst_eq : st = above ++ c :: below)
    (hys_eq : ys = above' ++ c :: below)
    (hck_ne : c.first.1.kind ≠ z.kind)
    (hpeak : HasPeakGe z above) :
    HasPeakGe z above' := by
  obtain ⟨popped, rest, m, hst_pop, hpop_ne, hys_m, hm1, hpop_bet, hlink_d, _, _⟩ :=
    rewindPivots_spec r bars w hw_scan st k0 ys hpol htime hmem hhead hrew
  cases above' with
  | nil =>
    exfalso
    simp only [List.nil_append] at hys_eq
    rw [hys_m] at hys_eq
    have hcm : ⟨m, []⟩ = c := (List.cons.inj hys_eq).1
    have hc_mem : c ∈ st := by rw [hst_eq]; simp
    have hlt := (hmem c hc_mem c.first (by simp)).2
    have hcw : c.first.1 = w := by rw [← hcm]; exact hm1
    rw [hcw] at hlt
    omega
  | cons hd tl =>
    simp only [List.cons_append] at hys_eq
    rw [hys_m] at hys_eq
    obtain ⟨rfl, hrest_eq⟩ := List.cons.inj hys_eq
    -- Now `rest = tl ++ c :: below`, and `st = popped ++ tl ++ c :: below = above ++ c :: below`.
    have habove_eq : above = popped ++ tl := by
      have h1 : above ++ (c :: below) = (popped ++ tl) ++ (c :: below) := by
        rw [← hst_eq, hst_pop, hrest_eq, List.append_assoc]
      exact List.append_cancel_right h1
    obtain ⟨T, hT_mem, hTk, hTnb⟩ := hpeak
    rw [habove_eq, List.mem_append] at hT_mem
    rcases hT_mem with hT_pop | hT_tl
    · -- T was popped!
      by_cases hwk : w.kind = z.kind
      · have hbet : penPivots.betterExtreme w T.first.1 = true := hpop_bet T hT_pop (hTk.trans hwk.symm)
        obtain ⟨hwk', hnb'⟩ := betterExtreme_false_of_better_trans hbet hTnb hTk
        exact ⟨⟨m, []⟩, by simp, by simp [hm1, hwk'], by simp [hm1, hnb']⟩
      · -- w.kind ≠ z.kind, so rest.head? must be some d in tl (since d.kind = z.kind ≠ c.kind!)
        cases tl with
        | nil =>
          -- Then rest = c :: below, so linkPivot linked w to c, implying c.kind ≠ w.kind, so c.kind = z.kind!
          exfalso
          simp only [List.nil_append] at hrest_eq
          obtain ⟨dm, hdm, _, hvp⟩ := hlink_d c (by simp [hrest_eq])
          have hdm_eq := hpol.cluster_eq c (by rw [hst_eq]; simp) dm hdm
          have hck_eq : dm.1.kind = c.first.1.kind := (equalExtreme_iff_r2 dm.1 c.first.1).mp hdm_eq |>.1
          have hne_cw : c.first.1.kind ≠ w.kind := hck_eq ▸ hvp.1
          cases hc1 : c.first.1.kind <;> cases hw1 : w.kind <;> cases hz1 : z.kind <;> simp_all
        | cons d tl' =>
          -- d ∈ tl = tl's head, so d ∈ rest.head?, and dm ∈ d connects to w!
          obtain ⟨dm, hdm, _, hvp⟩ := hlink_d d (by simp [hrest_eq])
          have hd_st : d ∈ st := by rw [hst_pop, hrest_eq]; simp
          have hdm_eq := hpol.cluster_eq d hd_st dm hdm
          have hdm_k : dm.1.kind = d.first.1.kind := (equalExtreme_iff_r2 dm.1 d.first.1).mp hdm_eq |>.1
          have hdk : d.first.1.kind = z.kind := by
            have hne_dw : d.first.1.kind ≠ w.kind := hdm_k ▸ hvp.1
            cases hd1 : d.first.1.kind <;> cases hw1 : w.kind <;> cases hz1 : z.kind <;> simp_all
          -- T ∈ popped and d ∈ rest, so by StackTimeOrdR2, dm.1.first < T.first.1.first < w.first!
          have hlt_dm_T : dm.1.first < T.first.1.first := by
            -- StackTimeOrdR2 on `popped ++ rest`: every member of `popped` is strictly after every member of `rest`!
            have haux : ∀ (l1 l2 : List (PenPivotCluster P)), StackTimeOrdR2 (l1 ++ l2) →
                ∀ a ∈ l1, ∀ b ∈ l2, ∀ ma ∈ a.first :: a.laterRev, ∀ mb ∈ b.first :: b.laterRev,
                  mb.1.first < ma.1.first := by
              intro l1
              induction l1 with
              | nil => intro _ _ _ ha; simp at ha
              | cons x xs ih =>
                intro l2 hord a ha b hb ma hma mb hmb
                rcases List.mem_cons.mp ha with rfl | ha'
                · exact hord.1 b (by simp [hb]) ma hma mb hmb
                · exact ih l2 hord.2 a ha' b hb ma hma mb hmb
            exact haux popped rest (hst_pop ▸ htime) T hT_pop d (by simp [hrest_eq])
              T.first (by simp) dm hdm
          have hT_st : T ∈ st := by rw [hst_pop]; exact List.mem_append_left _ hT_pop
          have hT_mem_scan := (hmem T hT_st T.first (by simp)).1
          have hlt_T_w := (hmem T hT_st T.first (by simp)).2
          have hnot_bet_dm : penPivots.betterExtreme T.first.1 dm.1 = false :=
            validPenPair_not_better_left_between hvp hT_mem_scan (Nat.le_of_lt hlt_dm_T) (Nat.le_of_lt hlt_T_w)
          have hnot_bet_d : penPivots.betterExtreme T.first.1 d.first.1 = false := by
            by_contra hne
            have h1 := Bool.eq_true_of_not_eq_false hne
            have h2 := betterExtreme_of_eq_right h1 ((equalExtreme_iff_r2 dm.1 d.first.1).mp hdm_eq |>
              fun ⟨h1, h2⟩ => (equalExtreme_iff_r2 d.first.1 dm.1).mpr ⟨h1.symm, h2.symm⟩)
            simp [hnot_bet_dm] at h2
          obtain ⟨hdk', hnb'⟩ := betterExtreme_false_of_not_better_trans (hdk.trans hTk.symm) hnot_bet_d hTk hTnb
          exact ⟨d, by simp, hdk', hnb'⟩
    · exact ⟨T, by simp [hT_tl], hTk, hTnb⟩

private theorem stepPivots_preserves_time_ord {edge : LocalFractal P → LocalFractal P → Bool}
    {r : PenRule} {bars : List (MergedBar P)} (hedge : edge = fun a b => decide (ValidPenPair r bars a b))
    {k0 : FractalKind} {st : List (PenPivotCluster P)} {w : LocalFractal P}
    (hpol : Chan.Proofs.PenInvariantsPolarity.StackPolInv k0 st)
    (htime : StackTimeOrdR2 st)
    (hmem : ∀ c ∈ st, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ scanLocalFractals bars ∧ m.1.first < w.first)
    (hw_scan : w ∈ scanLocalFractals bars) :
    StackTimeOrdR2 (penPivots.stepPivots edge st w) := by
  subst hedge
  cases hst : st with
  | nil => exact absurd hst hpol.nonempty
  | cons a rest =>
    subst hst
    simp only [penPivots.stepPivots]
    split
    · cases hlink : penPivots.linkPivot (fun a b => decide (ValidPenPair r bars a b)) rest.head? w with
      | none => exact htime
      | some m =>
        have hm1 := (linkPivot_some_info hlink).1
        refine ⟨?_, htime.2⟩
        intro d hd u hu dm hdm
        simp only [List.mem_cons] at hu
        rcases hu with rfl | rfl | hu'
        · exact htime.1 d hd a.first (by simp) dm hdm
        · rw [hm1]; exact (hmem d (List.mem_cons_of_mem _ hd) dm hdm).2
        · exact htime.1 d hd u (List.mem_cons_of_mem _ hu') dm hdm
    · split
      · cases hrew : penPivots.rewindPivots (fun a b => decide (ValidPenPair r bars a b)) w (a :: rest) with
        | none => exact htime
        | some ys =>
          have hhead : ∀ h : a :: rest ≠ [], ((a :: rest).head h).first.1.kind = w.kind := by
            intro _; symm; assumption
          obtain ⟨_, _, _, _, _, _, _, _, _, _, htime_ys⟩ :=
            rewindPivots_spec r bars w hw_scan (a :: rest) k0 ys hpol htime hmem hhead hrew
          exact htime_ys
      · cases hlink : penPivots.linkPivot (fun a b => decide (ValidPenPair r bars a b)) (some a) w with
        | some m =>
          have hm1 := (linkPivot_some_info hlink).1
          refine ⟨?_, htime⟩
          intro d hd u hu dm hdm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          subst hu; rw [hm1]
          exact (hmem d hd dm hdm).2
        | none =>
          cases hrew : penPivots.rewindPivots (fun a b => decide (ValidPenPair r bars a b)) w rest with
          | none => exact htime
          | some ys =>
            cases rest with
            | nil => simp [penPivots.rewindPivots] at hrew
            | cons b bs =>
              have hab : a.first.1.kind ≠ b.first.1.kind := (List.isChain_cons_cons.mp hpol.alt).1
              have haw : w.kind ≠ a.first.1.kind := by assumption
              have hbw : b.first.1.kind = w.kind := by
                cases ha1 : a.first.1.kind <;> cases hb1 : b.first.1.kind <;>
                  cases hw1 : w.kind <;> simp_all
              have hpol_r : Chan.Proofs.PenInvariantsPolarity.StackPolInv k0 (b :: bs) := {
                nonempty := by simp
                cluster_eq := fun c hc => hpol.cluster_eq c (by simp [hc])
                alt := (List.isChain_cons_cons.mp hpol.alt).2
                bottom_kind := by simpa using hpol.bottom_kind
              }
              obtain ⟨_, _, _, _, _, _, _, _, _, _, htime_ys⟩ :=
                rewindPivots_spec r bars w hw_scan (b :: bs) k0 ys hpol_r htime.2
                  (fun c hc => hmem c (by simp [hc])) (fun _ => hbw) hrew
              exact htime_ys

private theorem stepPivots_preserves_noBypass (r : PenRule) (bars : List (MergedBar P))
    (z w : LocalFractal P) (hw_scan : w ∈ scanLocalFractals bars)
    {k0 : FractalKind} {seen : List (LocalFractal P)} {st : List (PenPivotCluster P)}
    (hpol : Chan.Proofs.PenInvariantsPolarity.StackPolInv k0 st)
    (htime : StackTimeOrdR2 st)
    (hseen : ∀ c ∈ st, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ seen)
    (hmem : ∀ c ∈ st, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ scanLocalFractals bars ∧ m.1.first < w.first)
    (hseen_lt : ∀ u ∈ seen, u.first < w.first)
    (hnb : StackNoBypass (fun a b => decide (ValidPenPair r bars a b)) z seen st) :
    StackNoBypass (fun a b => decide (ValidPenPair r bars a b)) z (seen ++ [w])
      (penPivots.stepPivots (fun a b => decide (ValidPenPair r bars a b)) st w) := by
  set edge : LocalFractal P → LocalFractal P → Bool := fun a b => decide (ValidPenPair r bars a b)
  cases hst : st with
  | nil => exact absurd hst hpol.nonempty
  | cons a rest =>
    subst hst
    intro above' c below hst' ⟨m, hm_c, x, hx_mem, hxz, hmx⟩
    have hck_ne : c.first.1.kind ≠ z.kind := by
      have hm_eq : penPivots.equalExtreme m.1 c.first.1 = true := by
        obtain ⟨hpol', _⟩ := Chan.Proofs.PenInvariantsPolarity.inv_p2_stack_bottom_monotone_replace
          edge k0 (a :: rest) w hpol
        exact hpol'.cluster_eq c (by rw [hst']; simp) m hm_c
      have hmk : m.1.kind = c.first.1.kind := (equalExtreme_iff_r2 m.1 c.first.1).mp hm_eq |>.1
      have hxk : x.kind = z.kind := (equalExtreme_iff_r2 x z).mp hxz |>.1
      have hne : m.1.kind ≠ x.kind := (of_decide_eq_true hmx).1
      rw [hmk, hxk] at hne
      exact hne
    have hmx_lt : m.1.first < x.first := by
      have := (of_decide_eq_true hmx).2.1; omega
    have hm_ne_w : m.1 ≠ w := by
      intro hmw
      subst hmw
      rcases List.mem_append.mp hx_mem with hx_s | hx_w
      · have := hseen_lt x hx_s; omega
      · simp only [List.mem_singleton] at hx_w; subst hx_w; omega
    simp only [penPivots.stepPivots] at hst'
    split at hst'
    · rename_i heq_wa
      cases hlink : penPivots.linkPivot edge rest.head? w with
      | none =>
        simp only [hlink] at hst'
        rcases List.mem_append.mp hx_mem with hx_s | hx_w
        · exact hnb above' c below hst' ⟨m, hm_c, x, hx_s, hxz, hmx⟩
        · simp only [List.mem_singleton] at hx_w
          cases hx_w
          cases above' with
          | nil =>
            exfalso
            simp only [List.nil_append, List.cons.injEq] at hst'
            have hca := hst'.1
            cases hca
            have hak : a.first.1.kind = z.kind :=
              ((equalExtreme_iff_r2 w a.first.1).mp heq_wa).1.symm.trans ((equalExtreme_iff_r2 w z).mp hxz).1
            exact hck_ne hak
          | cons hd tl =>
            simp only [List.cons_append, List.cons.injEq] at hst'
            obtain ⟨rfl, _⟩ := hst'
            have haz : penPivots.equalExtreme a.first.1 z = true := by
              rw [equalExtreme_iff_r2] at heq_wa hxz ⊢
              exact ⟨heq_wa.1.symm.trans hxz.1, heq_wa.2.symm.trans hxz.2⟩
            exact ⟨a, by simp, ((equalExtreme_iff_r2 _ _).mp haz).1, not_betterExtreme_of_eq haz⟩
      | some m_w =>
        simp only [hlink] at hst'
        have hm_w1 := (linkPivot_some_info hlink).1
        cases above' with
        | nil =>
          exfalso
          simp only [List.nil_append, List.cons.injEq] at hst'
          obtain ⟨rfl, _⟩ := hst'
          have hca_eq : a.first.1.kind = z.kind := by
            have := ((equalExtreme_iff_r2 w a.first.1).mp heq_wa).1
            rcases List.mem_append.mp hx_mem with hx_s | hx_w
            · -- Wait: m ∈ a.first :: m_w :: a.laterRev, and m.1 ≠ w = m_w.1, so m ∈ a.first :: a.laterRev!
              -- Wait, we don't even need x = w here: if above' = [], then c = {a with laterRev := ...},
              -- so c.first = a.first, and if x ∈ seen, hnb on [] gives HasPeakGe z [] = False!
              have hm_a : m ∈ a.first :: a.laterRev := by
                simp only [List.mem_cons] at hm_c ⊢
                rcases hm_c with rfl | rfl | hm'
                · left; rfl
                · exact absurd hm_w1 hm_ne_w
                · right; exact hm'
              obtain ⟨T, hT, _, _⟩ := hnb [] a rest rfl ⟨m, hm_a, x, hx_s, hxz, hmx⟩
              simp at hT
            · simp only [List.mem_singleton] at hx_w; cases hx_w
              exact this.symm.trans ((equalExtreme_iff_r2 w z).mp hxz).1
          exact hck_ne hca_eq
        | cons hd tl =>
          simp only [List.cons_append, List.cons.injEq] at hst'
          obtain ⟨rfl, hrest_eq⟩ := hst'
          rcases List.mem_append.mp hx_mem with hx_s | hx_w
          · obtain ⟨T, hT, hTk, hTnb⟩ := hnb (a :: tl) c below (by simp [hrest_eq]) ⟨m, hm_c, x, hx_s, hxz, hmx⟩
            rcases List.mem_cons.mp hT with hTa | hT_tl
            · cases hTa
              exact ⟨{ a with laterRev := m_w :: a.laterRev }, by simp, hTk, hTnb⟩
            · exact ⟨T, by simp [hT_tl], hTk, hTnb⟩
          · simp only [List.mem_singleton] at hx_w; cases hx_w
            have haz : penPivots.equalExtreme a.first.1 z = true := by
              rw [equalExtreme_iff_r2] at heq_wa hxz ⊢
              exact ⟨heq_wa.1.symm.trans hxz.1, heq_wa.2.symm.trans hxz.2⟩
            exact ⟨{ a with laterRev := m_w :: a.laterRev }, by simp,
              ((equalExtreme_iff_r2 _ _).mp haz).1, not_betterExtreme_of_eq haz⟩
    · split at hst'
      · rename_i _ hwk_a
        have hhead : ∀ h : a :: rest ≠ [], ((a :: rest).head h).first.1.kind = w.kind := by
          intro _; exact hwk_a.symm
        cases hrew : penPivots.rewindPivots edge w (a :: rest) with
        | none =>
          simp only [hrew, Option.getD_none] at hst'
          rcases List.mem_append.mp hx_mem with hx_s | hx_w
          · exact hnb above' c below hst' ⟨m, hm_c, x, hx_s, hxz, hmx⟩
          · simp only [List.mem_singleton] at hx_w; cases hx_w
            by_contra hno
            have hck_w : c.first.1.kind ≠ w.kind := by
              have hwkz := ((equalExtreme_iff_r2 w z).mp hxz).1
              rw [hwkz]; exact hck_ne
            obtain ⟨ys, hys⟩ := rewindPivots_some_of_no_peak edge w z hxz above' c below
              (hst' ▸ hpol.alt) (by rw [← hst']; exact hhead) hno ⟨m, hm_c, hmx⟩ hck_w
            rw [← hst', hrew] at hys; cases hys
        | some ys =>
          simp only [hrew, Option.getD_some] at hst'
          obtain ⟨popped, rest', m_w, hst_pop, hpop_ne, hys_m, hm_w1, _, _, _, _⟩ :=
            rewindPivots_spec r bars w hw_scan (a :: rest) k0 ys hpol htime hmem hhead hrew
          rcases List.mem_append.mp hx_mem with hx_s | hx_w
          · cases above' with
            | nil =>
              exfalso
              simp only [List.nil_append] at hst'
              rw [hys_m] at hst'
              have hcw : c = ⟨m_w, []⟩ := (List.cons.inj hst').1.symm
              subst hcw
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_c
              subst hm_c
              exact hm_ne_w hm_w1
            | cons hd tl =>
              have hys_eq' : ys = (hd :: tl) ++ c :: below := hst'
              have hrest_eq : rest' = tl ++ c :: below := by
                rw [hys_m] at hst'
                exact (List.cons.inj hst').2
              have habove_st : a :: rest = (popped ++ tl) ++ c :: below := by
                rw [hst_pop, hrest_eq, List.append_assoc]
              have hpeak_old := hnb (popped ++ tl) c below habove_st ⟨m, hm_c, x, hx_s, hxz, hmx⟩
              exact rewindPivots_peak_persist r bars z w hw_scan hpol htime hmem hhead hrew
                habove_st hys_eq' hck_ne hpeak_old
          · simp only [List.mem_singleton] at hx_w; cases hx_w
            cases above' with
            | nil =>
              exfalso
              simp only [List.nil_append] at hst'
              rw [hys_m] at hst'
              have hcw : c = ⟨m_w, []⟩ := (List.cons.inj hst').1.symm
              rw [hcw] at hck_ne
              have hck_eq : m_w.1.kind = z.kind := by
                rw [hm_w1]; exact ((equalExtreme_iff_r2 w z).mp hxz).1
              exact hck_ne hck_eq
            | cons hd tl =>
              rw [hys_m] at hst'
              have hhd : hd = ⟨m_w, []⟩ := (List.cons.inj hst').1.symm
              subst hhd
              exact ⟨⟨m_w, []⟩, by simp, by simp [hm_w1, ((equalExtreme_iff_r2 w z).mp hxz).1],
                by simp [hm_w1, not_betterExtreme_of_eq hxz]⟩
      · rename_i _ hwk_ne_a
        cases hlink : penPivots.linkPivot edge (some a) w with
        | some m_w =>
          simp only [hlink] at hst'
          have hm_w1 := (linkPivot_some_info hlink).1
          cases above' with
          | nil =>
            exfalso
            simp only [List.nil_append, List.cons.injEq] at hst'
            obtain ⟨rfl, _⟩ := hst'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_c
            subst hm_c
            exact hm_ne_w hm_w1
          | cons hd tl =>
            simp only [List.cons_append, List.cons.injEq] at hst'
            obtain ⟨rfl, htl_eq⟩ := hst'
            rcases List.mem_append.mp hx_mem with hx_s | hx_w
            · obtain ⟨T, hT, hTk, hTnb⟩ := hnb tl c below htl_eq ⟨m, hm_c, x, hx_s, hxz, hmx⟩
              exact ⟨T, by simp [hT], hTk, hTnb⟩
            · simp only [List.mem_singleton] at hx_w; cases hx_w
              exact ⟨⟨m_w, []⟩, by simp, by simp [hm_w1, ((equalExtreme_iff_r2 w z).mp hxz).1],
                by simp [hm_w1, not_betterExtreme_of_eq hxz]⟩
        | none =>
          simp only [hlink] at hst'
          cases hrew : penPivots.rewindPivots edge w rest with
          | none =>
            simp only [hrew, Option.getD_none] at hst'
            rcases List.mem_append.mp hx_mem with hx_s | hx_w
            · exact hnb above' c below hst' ⟨m, hm_c, x, hx_s, hxz, hmx⟩
            · simp only [List.mem_singleton] at hx_w; cases hx_w
              cases above' with
              | nil =>
                exfalso
                simp only [List.nil_append, List.cons.injEq] at hst'
                obtain ⟨rfl, _⟩ := hst'
                obtain ⟨res, hres, _⟩ := linkPivot_some_of_mem hm_c hmx
                rw [hlink] at hres; cases hres
              | cons hd tl =>
                simp only [List.cons_append, List.cons.injEq] at hst'
                obtain ⟨rfl, hrest_eq⟩ := hst'
                by_contra hno
                have hno_tl : ¬ HasPeakGe z tl := fun ⟨T, hT, hTk, hTnb⟩ =>
                  hno ⟨T, by simp [hT], hTk, hTnb⟩
                have halt_r := (List.isChain_cons.mp hpol.alt).2
                have hhead_r : ∀ h : tl ++ c :: below ≠ [], ((tl ++ c :: below).head h).first.1.kind = w.kind := by
                  intro h
                  have halt_a : (a :: (tl ++ c :: below)).IsChain (fun c1 c2 => c1.first.1.kind ≠ c2.first.1.kind) := by
                    rw [← hrest_eq]; exact hpol.alt
                  have hab : a.first.1.kind ≠ ((tl ++ c :: below).head h).first.1.kind := by
                    revert h halt_a
                    cases tl ++ c :: below with
                    | nil => intro h _; exact absurd rfl h
                    | cons b bs => intro _ h2; exact (List.isChain_cons_cons.mp h2).1
                  cases ha1 : a.first.1.kind <;> cases hb1 : ((tl ++ c :: below).head h).first.1.kind <;>
                    cases hw1 : w.kind <;> simp_all
                have hck_w : c.first.1.kind ≠ w.kind := by
                  have hwkz := ((equalExtreme_iff_r2 w z).mp hxz).1
                  rw [hwkz]; exact hck_ne
                obtain ⟨ys, hys⟩ := rewindPivots_some_of_no_peak edge w z hxz tl c below
                  (hrest_eq ▸ halt_r) hhead_r hno_tl ⟨m, hm_c, hmx⟩ hck_w
                rw [hrest_eq] at hrew
                rw [hrew] at hys; cases hys
          | some ys =>
            simp only [hrew, Option.getD_some] at hst'
            cases rest with
            | nil => simp [penPivots.rewindPivots] at hrew
            | cons b bs =>
              have hab : a.first.1.kind ≠ b.first.1.kind := (List.isChain_cons_cons.mp hpol.alt).1
              have hbw : b.first.1.kind = w.kind := by
                cases ha1 : a.first.1.kind <;> cases hb1 : b.first.1.kind <;>
                  cases hw1 : w.kind <;> simp_all
              have hpol_r : Chan.Proofs.PenInvariantsPolarity.StackPolInv k0 (b :: bs) := {
                nonempty := by simp
                cluster_eq := fun c hc => hpol.cluster_eq c (by simp [hc])
                alt := (List.isChain_cons_cons.mp hpol.alt).2
                bottom_kind := by simpa using hpol.bottom_kind
              }
              obtain ⟨popped, rest', m_w, hst_pop, hpop_ne, hys_m, hm_w1, _, hlink_d, _, _⟩ :=
                rewindPivots_spec r bars w hw_scan (b :: bs) k0 ys hpol_r htime.2
                  (fun c hc => hmem c (by simp [hc])) (fun _ => hbw) hrew
              rcases List.mem_append.mp hx_mem with hx_s | hx_w
              · cases above' with
                | nil =>
                  exfalso
                  simp only [List.nil_append] at hst'
                  rw [hys_m] at hst'
                  have hcw : c = ⟨m_w, []⟩ := (List.cons.inj hst').1.symm
                  subst hcw
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_c
                  subst hm_c
                  exact hm_ne_w hm_w1
                | cons hd tl =>
                  have hys_eq' : ys = (hd :: tl) ++ c :: below := hst'
                  have hrest_eq : rest' = tl ++ c :: below := by
                    rw [hys_m] at hst'
                    exact (List.cons.inj hst').2
                  have habove_st : a :: b :: bs = (a :: (popped ++ tl)) ++ c :: below := by
                    simp only [List.cons_append, List.cons.injEq, true_and]
                    rw [hst_pop, hrest_eq, List.append_assoc]
                  have hpeak_old := hnb (a :: (popped ++ tl)) c below habove_st ⟨m, hm_c, x, hx_s, hxz, hmx⟩
                  obtain ⟨T, hT_mem, hTk, hTnb⟩ := hpeak_old
                  rcases List.mem_cons.mp hT_mem with rfl | hT_pt
                  · cases tl with
                    | nil =>
                      exfalso
                      simp only [List.nil_append] at hrest_eq
                      obtain ⟨dm, hdm, _, hvp⟩ := hlink_d c (by rw [hrest_eq]; simp)
                      have hdm_eq := hpol_r.cluster_eq c (by rw [hst_pop, hrest_eq]; simp) dm hdm
                      have hck_eq : dm.1.kind = c.first.1.kind := (equalExtreme_iff_r2 dm.1 c.first.1).mp hdm_eq |>.1
                      have hne_cw : c.first.1.kind ≠ w.kind := hck_eq ▸ hvp.1
                      cases hc1 : c.first.1.kind <;> cases hw1 : w.kind <;> cases hz1 : z.kind <;> simp_all
                    | cons d tl' =>
                      obtain ⟨dm, hdm, _, hvp⟩ := hlink_d d (by rw [hrest_eq]; simp)
                      have hd_r : d ∈ b :: bs := by rw [hst_pop, hrest_eq]; simp
                      have hdm_eq := hpol_r.cluster_eq d hd_r dm hdm
                      have hdm_k : dm.1.kind = d.first.1.kind := (equalExtreme_iff_r2 dm.1 d.first.1).mp hdm_eq |>.1
                      have hdk : d.first.1.kind = z.kind := by
                        have hne_dw : d.first.1.kind ≠ w.kind := hdm_k ▸ hvp.1
                        cases hd1 : d.first.1.kind <;> cases hw1 : w.kind <;> cases hz1 : z.kind <;> simp_all
                      have hlt_dm_a : dm.1.first < T.first.1.first := htime.1 d hd_r T.first (by simp) dm hdm
                      have ha_scan := (hmem T (by simp) T.first (by simp)).1
                      have hlt_a_w := (hmem T (by simp) T.first (by simp)).2
                      have hnot_bet_dm := validPenPair_not_better_left_between hvp ha_scan
                        (Nat.le_of_lt hlt_dm_a) (Nat.le_of_lt hlt_a_w)
                      have hnot_bet_d : penPivots.betterExtreme T.first.1 d.first.1 = false := by
                        by_contra hne
                        have h1 := Bool.eq_true_of_not_eq_false hne
                        have h2 := betterExtreme_of_eq_right h1 ((equalExtreme_iff_r2 dm.1 d.first.1).mp hdm_eq |>
                          fun ⟨h1, h2⟩ => (equalExtreme_iff_r2 d.first.1 dm.1).mpr ⟨h1.symm, h2.symm⟩)
                        simp [hnot_bet_dm] at h2
                      obtain ⟨hdk', hnb'⟩ := betterExtreme_false_of_not_better_trans (hdk.trans hTk.symm) hnot_bet_d hTk hTnb
                      exact ⟨d, by simp, hdk', hnb'⟩
                  · exact rewindPivots_peak_persist r bars z w hw_scan hpol_r htime.2
                      (fun c hc => hmem c (by simp [hc])) (fun _ => hbw) hrew
                      (by rw [hst_pop, hrest_eq, List.append_assoc]) hys_eq' hck_ne ⟨T, hT_pt, hTk, hTnb⟩
              · simp only [List.mem_singleton] at hx_w; cases hx_w
                cases above' with
                | nil =>
                  exfalso
                  simp only [List.nil_append] at hst'
                  rw [hys_m] at hst'
                  have hcw : c = ⟨m_w, []⟩ := (List.cons.inj hst').1.symm
                  rw [hcw] at hck_ne
                  have hck_eq : m_w.1.kind = z.kind := by
                    rw [hm_w1]; exact ((equalExtreme_iff_r2 w z).mp hxz).1
                  exact hck_ne hck_eq
                | cons hd tl =>
                  rw [hys_m] at hst'
                  have hhd : hd = ⟨m_w, []⟩ := (List.cons.inj hst').1.symm
                  subst hhd
                  exact ⟨⟨m_w, []⟩, by simp, by simp [hm_w1, ((equalExtreme_iff_r2 w z).mp hxz).1],
                    by simp [hm_w1, not_betterExtreme_of_eq hxz]⟩

private theorem rewindPivots_preserves_mem {S : List (LocalFractal P)}
    (edge : LocalFractal P → LocalFractal P → Bool) (w : LocalFractal P) (hw : w ∈ S) :
    ∀ (st ys : List (PenPivotCluster P)),
      (∀ c ∈ st, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ S) →
      penPivots.rewindPivots edge w st = some ys →
      ∀ c ∈ ys, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ S
  | [], _, _, hrew => by simp [penPivots.rewindPivots] at hrew
  | p :: rest, ys, hmem, hrew => by
    unfold penPivots.rewindPivots at hrew
    split at hrew
    · cases hlink : penPivots.linkPivot edge rest.head? w with
      | some m =>
        simp only [hlink, Option.some.injEq] at hrew
        subst ys
        have hm1 := (linkPivot_some_info hlink).1
        intro c hc u hu
        rcases List.mem_cons.mp hc with rfl | hc'
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          subst hu; rw [hm1]; exact hw
        · exact hmem c (List.mem_cons_of_mem _ hc') u hu
      | none =>
        simp only [hlink] at hrew
        cases rest with
        | nil => cases hrew
        | cons _ earlier =>
          exact rewindPivots_preserves_mem edge w hw earlier ys
            (fun c hc => hmem c (by simp [hc])) hrew
    · cases hrew

private theorem stepPivots_preserves_mem {S : List (LocalFractal P)}
    (edge : LocalFractal P → LocalFractal P → Bool) (st : List (PenPivotCluster P))
    (w : LocalFractal P) (hw : w ∈ S)
    (hmem : ∀ c ∈ st, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ S) :
    ∀ c ∈ penPivots.stepPivots edge st w, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ S := by
  cases st with
  | nil =>
    intro c hc m hm
    simp only [penPivots.stepPivots, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst hm; exact hw
  | cons a rest =>
    simp only [penPivots.stepPivots]
    split
    · cases hlink : penPivots.linkPivot edge rest.head? w with
      | none => exact hmem
      | some m_w =>
        have hm1 := (linkPivot_some_info hlink).1
        intro c hc u hu
        rcases List.mem_cons.mp hc with rfl | hc'
        · simp only [List.mem_cons] at hu
          rcases hu with rfl | rfl | hu'
          · exact hmem a (by simp) a.first (by simp)
          · rw [hm1]; exact hw
          · exact hmem a (by simp) u (by simp [hu'])
        · exact hmem c (List.mem_cons_of_mem _ hc') u hu
    · split
      · cases hrew : penPivots.rewindPivots edge w (a :: rest) with
        | none => exact hmem
        | some ys => exact rewindPivots_preserves_mem edge w hw (a :: rest) ys hmem hrew
      · cases hlink : penPivots.linkPivot edge (some a) w with
        | some m_w =>
          have hm1 := (linkPivot_some_info hlink).1
          intro c hc u hu
          rcases List.mem_cons.mp hc with rfl | hc'
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            subst hu; rw [hm1]; exact hw
          · exact hmem c hc' u hu
        | none =>
          cases hrew : penPivots.rewindPivots edge w rest with
          | none => exact hmem
          | some ys =>
            exact rewindPivots_preserves_mem edge w hw rest ys
              (fun c hc => hmem c (List.mem_cons_of_mem _ hc)) hrew

private theorem foldl_stepPivots_noBypass_aux (r : PenRule) (bars : List (MergedBar P))
    (z : LocalFractal P) (k0 : FractalKind) :
    ∀ (rest seen : List (LocalFractal P)) (st : List (PenPivotCluster P)),
      rest ⊆ scanLocalFractals bars →
      rest.Pairwise (fun a b => a.first < b.first) →
      (∀ u ∈ seen, ∀ v ∈ rest, u.first < v.first) →
      Chan.Proofs.PenInvariantsPolarity.StackPolInv k0 st →
      StackTimeOrdR2 st →
      (∀ c ∈ st, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ seen ∧ m.1 ∈ scanLocalFractals bars) →
      StackNoBypass (fun a b => decide (ValidPenPair r bars a b)) z seen st →
      let st' := rest.foldl (penPivots.stepPivots (fun a b => decide (ValidPenPair r bars a b))) st
      Chan.Proofs.PenInvariantsPolarity.StackPolInv k0 st' ∧
      StackTimeOrdR2 st' ∧
      (∀ c ∈ st', ∀ m ∈ c.first :: c.laterRev, m.1 ∈ seen ++ rest ∧ m.1 ∈ scanLocalFractals bars) ∧
      StackNoBypass (fun a b => decide (ValidPenPair r bars a b)) z (seen ++ rest) st' := by
  intro rest
  induction rest with
  | nil =>
    intro seen st _ _ _ hpol htime hmem hnb
    rw [List.append_nil]
    exact ⟨hpol, htime, hmem, hnb⟩
  | cons w ws ih =>
    intro seen st hsub hpw hord hpol htime hmem hnb
    obtain ⟨hw_scan, hws_sub⟩ := List.cons_subset.mp hsub
    obtain ⟨hw_lt, hws_pw⟩ := List.pairwise_cons.mp hpw
    set edge : LocalFractal P → LocalFractal P → Bool := fun a b => decide (ValidPenPair r bars a b)
    have hseen_lt : ∀ u ∈ seen, u.first < w.first := fun u hu => hord u hu w (by simp)
    have hmem_w : ∀ c ∈ st, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ scanLocalFractals bars ∧ m.1.first < w.first :=
      fun c hc m hm => ⟨(hmem c hc m hm).2, hseen_lt m.1 (hmem c hc m hm).1⟩
    obtain ⟨hpol', _⟩ := Chan.Proofs.PenInvariantsPolarity.inv_p2_stack_bottom_monotone_replace edge k0 st w hpol
    have htime' : StackTimeOrdR2 (penPivots.stepPivots edge st w) :=
      stepPivots_preserves_time_ord rfl hpol htime hmem_w hw_scan
    have hnb' := stepPivots_preserves_noBypass r bars z w hw_scan hpol htime
      (fun c hc m hm => (hmem c hc m hm).1) hmem_w hseen_lt hnb
    have hmem_seen' := stepPivots_preserves_mem (S := seen ++ [w]) edge st w (by simp)
      (fun c hc m hm => List.mem_append_left _ (hmem c hc m hm).1)
    have hmem_scan' := stepPivots_preserves_mem (S := scanLocalFractals bars) edge st w hw_scan
      (fun c hc m hm => (hmem c hc m hm).2)
    have hmem' : ∀ c ∈ penPivots.stepPivots edge st w, ∀ m ∈ c.first :: c.laterRev,
        m.1 ∈ seen ++ [w] ∧ m.1 ∈ scanLocalFractals bars :=
      fun c hc m hm => ⟨hmem_seen' c hc m hm, hmem_scan' c hc m hm⟩
    have hord' : ∀ u ∈ seen ++ [w], ∀ v ∈ ws, u.first < v.first := by
      intro u hu v hv
      rcases List.mem_append.mp hu with hu_s | hu_w
      · exact hord u hu_s v (by simp [hv])
      · simp only [List.mem_singleton] at hu_w; subst hu_w; exact hw_lt v hv
    have hres := ih (seen ++ [w]) (penPivots.stepPivots edge st w) hws_sub hws_pw hord' hpol' htime' hmem' hnb'
    have happ : seen ++ [w] ++ ws = seen ++ w :: ws := by simp [List.append_assoc]
    rw [happ] at hres
    exact hres

private theorem foldl_stepPivots_noBypass (r : PenRule) (bars : List (MergedBar P))
    (z : LocalFractal P) {f0 : LocalFractal P} {fs : List (LocalFractal P)}
    (hscan : scanLocalFractals bars = f0 :: fs) :
    let edge : LocalFractal P → LocalFractal P → Bool := fun a b => decide (ValidPenPair r bars a b)
    let st := (scanLocalFractals bars).foldl (penPivots.stepPivots edge) []
    Chan.Proofs.PenInvariantsPolarity.StackPolInv f0.kind st ∧
    StackTimeOrdR2 st ∧
    StackNoBypass edge z (scanLocalFractals bars) st := by
  intro edge st
  have hpw := scanLocalFractals_pairwise_first bars
  rw [hscan] at hpw
  obtain ⟨hf0_lt, hfs_pw⟩ := List.pairwise_cons.mp hpw
  have hpol0 : Chan.Proofs.PenInvariantsPolarity.StackPolInv f0.kind [⟨(f0, []), []⟩] := {
    nonempty := by simp
    cluster_eq := by
      intro c hc m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm; simp [penPivots.equalExtreme]
    alt := List.isChain_singleton _
    bottom_kind := by simp
  }
  have htime0 : StackTimeOrdR2 [⟨(f0, []), []⟩] := ⟨by simp, trivial⟩
  have hnb0 : StackNoBypass edge z [f0] [⟨(f0, []), []⟩] := by
    intro above c below hst ⟨m, hm, x, hx, _, hmx⟩
    simp only [List.mem_singleton] at hx; subst hx
    have hm1 : m.1 = x := by
      cases above with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hst
        obtain ⟨rfl, _⟩ := hst
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        subst hm; rfl
      | cons hd tl =>
        exfalso
        simp only [List.cons_append, List.cons.injEq] at hst
        have hnil := hst.2
        cases tl <;> simp at hnil
    have hlt := (of_decide_eq_true hmx).2.1
    rw [hm1] at hlt; omega
  have haux := foldl_stepPivots_noBypass_aux r bars z f0.kind fs [f0] [⟨(f0, []), []⟩]
    (fun u hu => by rw [hscan]; exact List.mem_cons_of_mem _ hu)
    hfs_pw
    (fun u hu v hv => by simp only [List.mem_singleton] at hu; subst hu; exact hf0_lt v hv)
    hpol0 htime0
    (by
      intro c hc m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm
      exact ⟨by simp, by rw [hscan]; simp⟩)
    hnb0
  have hst_eq : st = fs.foldl (penPivots.stepPivots edge) [⟨(f0, []), []⟩] := by
    simp [st, hscan, penPivots.stepPivots]
  rw [hst_eq]
  refine ⟨haux.1, haux.2.1, ?_⟩
  rw [hscan]
  exact haux.2.2.2

/-! ## 第三层：栈最优极值、栈底等值完备性与末分型锚链分情况（私有） -/

private theorem stepPivots_preserves_hasPeakGe_all (r : PenRule) (bars : List (MergedBar P))
    (z w : LocalFractal P) (hw_scan : w ∈ scanLocalFractals bars)
    {k0 : FractalKind} {st : List (PenPivotCluster P)}
    (hpol : Chan.Proofs.PenInvariantsPolarity.StackPolInv k0 st)
    (htime : StackTimeOrdR2 st)
    (hmem : ∀ c ∈ st, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ scanLocalFractals bars ∧ m.1.first < w.first)
    (hzk : z.kind = k0)
    (hpeak : HasPeakGe z st) :
    HasPeakGe z (penPivots.stepPivots (fun a b => decide (ValidPenPair r bars a b)) st w) := by
  set edge : LocalFractal P → LocalFractal P → Bool := fun a b => decide (ValidPenPair r bars a b)
  cases hst : st with
  | nil => exact absurd hst hpol.nonempty
  | cons a rest =>
    subst hst
    obtain ⟨T, hT, hTk, hTnb⟩ := hpeak
    simp only [penPivots.stepPivots]
    split
    · cases hlink : penPivots.linkPivot edge rest.head? w with
      | none => exact ⟨T, hT, hTk, hTnb⟩
      | some m_w =>
        rcases List.mem_cons.mp hT with rfl | hT_r
        · exact ⟨{ T with laterRev := m_w :: T.laterRev }, by simp, hTk, hTnb⟩
        · exact ⟨T, by simp [hT_r], hTk, hTnb⟩
    · split
      · rename_i _ hwk_a
        have hhead : ∀ h : a :: rest ≠ [], ((a :: rest).head h).first.1.kind = w.kind := by
          intro _; exact hwk_a.symm
        cases hrew : penPivots.rewindPivots edge w (a :: rest) with
        | none => simp only [Option.getD_none]; exact ⟨T, hT, hTk, hTnb⟩
        | some ys =>
          simp only [Option.getD_some]
          obtain ⟨popped, rest', m_w, hst_pop, _, hys_m, hm_w1, hpop_bet, hlink_d, _, _⟩ :=
            rewindPivots_spec r bars w hw_scan (a :: rest) k0 ys hpol htime hmem hhead hrew
          rw [hst_pop, List.mem_append] at hT
          rcases hT with hT_pop | hT_rest
          · by_cases hwk : w.kind = z.kind
            · have hbet := hpop_bet T hT_pop (hTk.trans hwk.symm)
              obtain ⟨hwk', hnb'⟩ := betterExtreme_false_of_better_trans hbet hTnb hTk
              exact ⟨⟨m_w, []⟩, by rw [hys_m]; simp, by simp [hm_w1, hwk'], by simp [hm_w1, hnb']⟩
            · -- w.kind ≠ k0, so rest' cannot be empty (otherwise stack bottom kind would be w.kind ≠ k0!)
              cases hrest' : rest' with
              | nil =>
                exfalso
                obtain ⟨hpol', _⟩ := Chan.Proofs.PenInvariantsPolarity.inv_p2_stack_bottom_monotone_replace
                  edge k0 (a :: rest) w hpol
                have hst_eq' : penPivots.stepPivots edge (a :: rest) w = [⟨m_w, []⟩] := by
                  simp only [penPivots.stepPivots, ‹¬ penPivots.equalExtreme w a.first.1 = true›,
                    hwk_a, Bool.false_eq_true, ↓reduceIte, hrew, Option.getD_some, hys_m, hrest']
                have hbot := hpol'.bottom_kind
                have hmk : (penPivots.stepPivots edge (a :: rest) w).getLast hpol'.nonempty = ⟨m_w, []⟩ := by
                  simp [hst_eq']
                rw [hmk] at hbot
                simp only [hm_w1] at hbot
                exact hwk (hbot.trans hzk.symm)
              | cons d ds =>
                obtain ⟨dm, hdm, _, hvp⟩ := hlink_d d (by simp [hrest'])
                have hd_st : d ∈ a :: rest := by rw [hst_pop, hrest']; simp
                have hdm_eq := hpol.cluster_eq d hd_st dm hdm
                have hdm_k : dm.1.kind = d.first.1.kind := (equalExtreme_iff_r2 dm.1 d.first.1).mp hdm_eq |>.1
                have hdk : d.first.1.kind = z.kind := by
                  have hne_dw : d.first.1.kind ≠ w.kind := hdm_k ▸ hvp.1
                  cases hd1 : d.first.1.kind <;> cases hw1 : w.kind <;> cases hz1 : z.kind <;> simp_all
                have hlt_dm_T : dm.1.first < T.first.1.first := by
                  have haux : ∀ (l1 l2 : List (PenPivotCluster P)), StackTimeOrdR2 (l1 ++ l2) →
                      ∀ u ∈ l1, ∀ v ∈ l2, ∀ mu ∈ u.first :: u.laterRev, ∀ mv ∈ v.first :: v.laterRev,
                        mv.1.first < mu.1.first := by
                    intro l1
                    induction l1 with
                    | nil => intro _ _ _ hu; simp at hu
                    | cons x xs ih =>
                      intro l2 hord u hu v hv mu hmu mv hmv
                      rcases List.mem_cons.mp hu with rfl | hu'
                      · exact hord.1 v (by simp [hv]) mu hmu mv hmv
                      · exact ih l2 hord.2 u hu' v hv mu hmu mv hmv
                  exact haux popped rest' (hst_pop ▸ htime) T hT_pop d (by simp [hrest'])
                    T.first (by simp) dm hdm
                have hT_st : T ∈ a :: rest := by rw [hst_pop]; exact List.mem_append_left _ hT_pop
                have hT_scan := (hmem T hT_st T.first (by simp)).1
                have hlt_T_w := (hmem T hT_st T.first (by simp)).2
                have hnot_bet_dm := validPenPair_not_better_left_between hvp hT_scan
                  (Nat.le_of_lt hlt_dm_T) (Nat.le_of_lt hlt_T_w)
                have hnot_bet_d : penPivots.betterExtreme T.first.1 d.first.1 = false := by
                  by_contra hne
                  have h1 := Bool.eq_true_of_not_eq_false hne
                  have h2 := betterExtreme_of_eq_right h1 ((equalExtreme_iff_r2 dm.1 d.first.1).mp hdm_eq |>
                    fun ⟨h1, h2⟩ => (equalExtreme_iff_r2 d.first.1 dm.1).mpr ⟨h1.symm, h2.symm⟩)
                  simp [hnot_bet_dm] at h2
                obtain ⟨hdk', hnb'⟩ := betterExtreme_false_of_not_better_trans (hdk.trans hTk.symm) hnot_bet_d hTk hTnb
                exact ⟨d, by rw [hys_m, hrest']; simp, hdk', hnb'⟩
          · exact ⟨T, by rw [hys_m]; exact List.mem_cons_of_mem _ hT_rest, hTk, hTnb⟩
      · rename_i _ hwk_ne_a
        cases hlink : penPivots.linkPivot edge (some a) w with
        | some m_w => exact ⟨T, by simp [hT], hTk, hTnb⟩
        | none =>
          cases hrew : penPivots.rewindPivots edge w rest with
          | none => simp only [Option.getD_none]; exact ⟨T, hT, hTk, hTnb⟩
          | some ys =>
            simp only [Option.getD_some]
            cases rest with
            | nil => simp [penPivots.rewindPivots] at hrew
            | cons b bs =>
              have hab : a.first.1.kind ≠ b.first.1.kind := (List.isChain_cons_cons.mp hpol.alt).1
              have hbw : b.first.1.kind = w.kind := by
                cases ha1 : a.first.1.kind <;> cases hb1 : b.first.1.kind <;>
                  cases hw1 : w.kind <;> simp_all
              have hpol_r : Chan.Proofs.PenInvariantsPolarity.StackPolInv k0 (b :: bs) := {
                nonempty := by simp
                cluster_eq := fun c hc => hpol.cluster_eq c (by simp [hc])
                alt := (List.isChain_cons_cons.mp hpol.alt).2
                bottom_kind := by simpa using hpol.bottom_kind
              }
              obtain ⟨popped, rest', m_w, hst_pop, _, hys_m, hm_w1, hpop_bet, hlink_d, _, _⟩ :=
                rewindPivots_spec r bars w hw_scan (b :: bs) k0 ys hpol_r htime.2
                  (fun c hc => hmem c (by simp [hc])) (fun _ => hbw) hrew
              have hrest'_ne : w.kind ≠ z.kind → rest' ≠ [] := by
                intro hwk hnil
                obtain ⟨hpol', _⟩ := Chan.Proofs.PenInvariantsPolarity.inv_p2_stack_bottom_monotone_replace
                  edge k0 (a :: b :: bs) w hpol
                have hst_eq' : penPivots.stepPivots edge (a :: b :: bs) w = [⟨m_w, []⟩] := by
                  simp only [penPivots.stepPivots, ‹¬ penPivots.equalExtreme w a.first.1 = true›,
                    hwk_ne_a, Bool.false_eq_true, ↓reduceIte, hlink, hrew, Option.getD_some, hys_m, hnil]
                have hbot := hpol'.bottom_kind
                have hmk : (penPivots.stepPivots edge (a :: b :: bs) w).getLast hpol'.nonempty = ⟨m_w, []⟩ := by
                  simp [hst_eq']
                rw [hmk] at hbot
                simp only [hm_w1] at hbot
                exact hwk (hbot.trans hzk.symm)
              rcases List.mem_cons.mp hT with rfl | hT_r
              · -- T = a, so a.first.1.kind = z.kind, hence w.kind ≠ z.kind!
                have hwk : w.kind ≠ z.kind := fun h => hwk_ne_a (h.trans hTk.symm)
                cases hrest' : rest' with
                | nil => exact absurd hrest' (hrest'_ne hwk)
                | cons d ds =>
                  obtain ⟨dm, hdm, _, hvp⟩ := hlink_d d (by simp [hrest'])
                  have hd_r : d ∈ b :: bs := by rw [hst_pop, hrest']; simp
                  have hdm_eq := hpol_r.cluster_eq d hd_r dm hdm
                  have hdm_k : dm.1.kind = d.first.1.kind := (equalExtreme_iff_r2 dm.1 d.first.1).mp hdm_eq |>.1
                  have hdk : d.first.1.kind = z.kind := by
                    have hne_dw : d.first.1.kind ≠ w.kind := hdm_k ▸ hvp.1
                    cases hd1 : d.first.1.kind <;> cases hw1 : w.kind <;> cases hz1 : z.kind <;> simp_all
                  have hlt_dm_a : dm.1.first < T.first.1.first := htime.1 d hd_r T.first (by simp) dm hdm
                  have ha_scan := (hmem T (by simp) T.first (by simp)).1
                  have hlt_a_w := (hmem T (by simp) T.first (by simp)).2
                  have hnot_bet_dm := validPenPair_not_better_left_between hvp ha_scan
                    (Nat.le_of_lt hlt_dm_a) (Nat.le_of_lt hlt_a_w)
                  have hnot_bet_d : penPivots.betterExtreme T.first.1 d.first.1 = false := by
                    by_contra hne
                    have h1 := Bool.eq_true_of_not_eq_false hne
                    have h2 := betterExtreme_of_eq_right h1 ((equalExtreme_iff_r2 dm.1 d.first.1).mp hdm_eq |>
                      fun ⟨h1, h2⟩ => (equalExtreme_iff_r2 d.first.1 dm.1).mpr ⟨h1.symm, h2.symm⟩)
                    simp [hnot_bet_dm] at h2
                  obtain ⟨hdk', hnb'⟩ := betterExtreme_false_of_not_better_trans (hdk.trans hTk.symm) hnot_bet_d hTk hTnb
                  exact ⟨d, by rw [hys_m, hrest']; simp, hdk', hnb'⟩
              · rw [hst_pop, List.mem_append] at hT_r
                rcases hT_r with hT_pop | hT_rest
                · by_cases hwk : w.kind = z.kind
                  · have hbet := hpop_bet T hT_pop (hTk.trans hwk.symm)
                    obtain ⟨hwk', hnb'⟩ := betterExtreme_false_of_better_trans hbet hTnb hTk
                    exact ⟨⟨m_w, []⟩, by rw [hys_m]; simp, by simp [hm_w1, hwk'], by simp [hm_w1, hnb']⟩
                  · cases hrest' : rest' with
                    | nil => exact absurd hrest' (hrest'_ne hwk)
                    | cons d ds =>
                      obtain ⟨dm, hdm, _, hvp⟩ := hlink_d d (by simp [hrest'])
                      have hd_r : d ∈ b :: bs := by rw [hst_pop, hrest']; simp
                      have hdm_eq := hpol_r.cluster_eq d hd_r dm hdm
                      have hdm_k : dm.1.kind = d.first.1.kind := (equalExtreme_iff_r2 dm.1 d.first.1).mp hdm_eq |>.1
                      have hdk : d.first.1.kind = z.kind := by
                        have hne_dw : d.first.1.kind ≠ w.kind := hdm_k ▸ hvp.1
                        cases hd1 : d.first.1.kind <;> cases hw1 : w.kind <;> cases hz1 : z.kind <;> simp_all
                      have hlt_dm_T : dm.1.first < T.first.1.first := by
                        have haux : ∀ (l1 l2 : List (PenPivotCluster P)), StackTimeOrdR2 (l1 ++ l2) →
                            ∀ u ∈ l1, ∀ v ∈ l2, ∀ mu ∈ u.first :: u.laterRev, ∀ mv ∈ v.first :: v.laterRev,
                              mv.1.first < mu.1.first := by
                          intro l1
                          induction l1 with
                          | nil => intro _ _ _ hu; simp at hu
                          | cons x xs ih =>
                            intro l2 hord u hu v hv mu hmu mv hmv
                            rcases List.mem_cons.mp hu with rfl | hu'
                            · exact hord.1 v (by simp [hv]) mu hmu mv hmv
                            · exact ih l2 hord.2 u hu' v hv mu hmu mv hmv
                        exact haux popped rest' (hst_pop ▸ htime.2) T hT_pop d (by simp [hrest'])
                          T.first (by simp) dm hdm
                      have hT_st : T ∈ b :: bs := by rw [hst_pop]; exact List.mem_append_left _ hT_pop
                      have hT_scan := (hmem T (by simp [hT_st]) T.first (by simp)).1
                      have hlt_T_w := (hmem T (by simp [hT_st]) T.first (by simp)).2
                      have hnot_bet_dm := validPenPair_not_better_left_between hvp hT_scan
                        (Nat.le_of_lt hlt_dm_T) (Nat.le_of_lt hlt_T_w)
                      have hnot_bet_d : penPivots.betterExtreme T.first.1 d.first.1 = false := by
                        by_contra hne
                        have h1 := Bool.eq_true_of_not_eq_false hne
                        have h2 := betterExtreme_of_eq_right h1 ((equalExtreme_iff_r2 dm.1 d.first.1).mp hdm_eq |>
                          fun ⟨h1, h2⟩ => (equalExtreme_iff_r2 d.first.1 dm.1).mpr ⟨h1.symm, h2.symm⟩)
                        simp [hnot_bet_dm] at h2
                      obtain ⟨hdk', hnb'⟩ := betterExtreme_false_of_not_better_trans (hdk.trans hTk.symm) hnot_bet_d hTk hTnb
                      exact ⟨d, by rw [hys_m, hrest']; simp, hdk', hnb'⟩
                · exact ⟨T, by rw [hys_m]; exact List.mem_cons_of_mem _ hT_rest, hTk, hTnb⟩

private theorem rewindPivots_succeeds_of_beats_all_k0
    (edge : LocalFractal P → LocalFractal P → Bool) (w : LocalFractal P)
    (st : List (PenPivotCluster P)) (hpol : Chan.Proofs.PenInvariantsPolarity.StackPolInv w.kind st)
    (hhead : ∀ h : st ≠ [], (st.head h).first.1.kind = w.kind)
    (hbeats : ∀ c ∈ st, c.first.1.kind = w.kind → penPivots.betterExtreme w c.first.1 = true) :
    ∃ ys, penPivots.rewindPivots edge w st = some ys ∧ ∃ m, ys.head? = some ⟨m, []⟩ ∧ m.1 = w := by
  match st with
  | [] => exact absurd rfl hpol.nonempty
  | p :: rest =>
    have hbet : penPivots.betterExtreme w p.first.1 = true := hbeats p (by simp) (hhead (by simp))
    unfold penPivots.rewindPivots
    simp only [hbet, ↓reduceIte]
    cases hlink : penPivots.linkPivot edge rest.head? w with
    | some m => exact ⟨⟨m, []⟩ :: rest, rfl, m, rfl, (linkPivot_some_info hlink).1⟩
    | none =>
      cases rest with
      | nil =>
        simp [penPivots.linkPivot] at hlink
      | cons q earlier =>
        cases earlier with
        | nil =>
          exfalso
          have hpq : p.first.1.kind ≠ q.first.1.kind := (List.isChain_cons_cons.mp hpol.alt).1
          have hbot : q.first.1.kind = w.kind := by simpa using hpol.bottom_kind
          exact hpq ((hhead (by simp)).trans hbot.symm)
        | cons e es =>
          have hpq : p.first.1.kind ≠ q.first.1.kind := (List.isChain_cons_cons.mp hpol.alt).1
          have hqe : q.first.1.kind ≠ e.first.1.kind :=
            (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hpol.alt).2).1
          have hpol_e : Chan.Proofs.PenInvariantsPolarity.StackPolInv w.kind (e :: es) := {
            nonempty := by simp
            cluster_eq := fun c hc => hpol.cluster_eq c (by simp [hc])
            alt := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hpol.alt).2).2
            bottom_kind := by simpa using hpol.bottom_kind
          }
          have hhead_e : ∀ h : e :: es ≠ [], ((e :: es).head h).first.1.kind = w.kind := by
            intro _
            have hpk := hhead (by simp)
            cases hp1 : p.first.1.kind <;> cases hq1 : q.first.1.kind <;>
              cases he1 : e.first.1.kind <;> simp_all
          exact rewindPivots_succeeds_of_beats_all_k0 edge w (e :: es) hpol_e hhead_e
            (fun c hc hck => hbeats c (by simp [hc]) hck)

private theorem stepPivots_hasPeakGe_self (r : PenRule) (bars : List (MergedBar P))
    (w : LocalFractal P) (hw_scan : w ∈ scanLocalFractals bars)
    {st : List (PenPivotCluster P)}
    (hpol : Chan.Proofs.PenInvariantsPolarity.StackPolInv w.kind st)
    (htime : StackTimeOrdR2 st)
    (hmem : ∀ c ∈ st, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ scanLocalFractals bars ∧ m.1.first < w.first) :
    HasPeakGe w (penPivots.stepPivots (fun a b => decide (ValidPenPair r bars a b)) st w) := by
  set edge : LocalFractal P → LocalFractal P → Bool := fun a b => decide (ValidPenPair r bars a b)
  by_cases hhas : HasPeakGe w st
  · exact stepPivots_preserves_hasPeakGe_all r bars w w hw_scan hpol htime hmem rfl hhas
  · have hbeats : ∀ c ∈ st, c.first.1.kind = w.kind → penPivots.betterExtreme w c.first.1 = true := by
      intro c hc hck
      by_contra hne
      exact hhas ⟨c, hc, hck, Bool.eq_false_iff.mpr hne⟩
    cases hst : st with
    | nil => exact absurd hst hpol.nonempty
    | cons a rest =>
      subst hst
      simp only [penPivots.stepPivots]
      split
      · rename_i heq
        exfalso
        exact hhas ⟨a, by simp, ((equalExtreme_iff_r2 w a.first.1).mp heq).1.symm,
          not_betterExtreme_of_eq ((equalExtreme_iff_r2 w a.first.1).mp heq |>
            fun ⟨h1, h2⟩ => (equalExtreme_iff_r2 a.first.1 w).mpr ⟨h1.symm, h2.symm⟩)⟩
      · split
        · rename_i _ hwk_a
          obtain ⟨ys, hrew, m, hhead_ys, hm1⟩ :=
            rewindPivots_succeeds_of_beats_all_k0 edge w (a :: rest) hpol (fun _ => hwk_a.symm) hbeats
          rw [hrew, Option.getD_some]
          exact ⟨⟨m, []⟩, List.mem_of_head? hhead_ys, by simp [hm1], by
            simp only [hm1, penPivots.betterExtreme]; cases w.kind <;> simp⟩
        · rename_i _ hwk_ne_a
          cases hlink : penPivots.linkPivot edge (some a) w with
          | some m =>
            have hm1 := (linkPivot_some_info hlink).1
            exact ⟨⟨m, []⟩, by simp, by simp [hm1], by
              simp only [hm1, penPivots.betterExtreme]; cases w.kind <;> simp⟩
          | none =>
            cases rest with
            | nil =>
              exfalso
              have hbot : a.first.1.kind = w.kind := by simpa using hpol.bottom_kind
              exact hwk_ne_a hbot.symm
            | cons b bs =>
              have hab : a.first.1.kind ≠ b.first.1.kind := (List.isChain_cons_cons.mp hpol.alt).1
              have hbw : b.first.1.kind = w.kind := by
                cases ha1 : a.first.1.kind <;> cases hb1 : b.first.1.kind <;>
                  cases hw1 : w.kind <;> simp_all
              have hpol_r : Chan.Proofs.PenInvariantsPolarity.StackPolInv w.kind (b :: bs) := {
                nonempty := by simp
                cluster_eq := fun c hc => hpol.cluster_eq c (by simp [hc])
                alt := (List.isChain_cons_cons.mp hpol.alt).2
                bottom_kind := by simpa using hpol.bottom_kind
              }
              obtain ⟨ys, hrew, m, hhead_ys, hm1⟩ :=
                rewindPivots_succeeds_of_beats_all_k0 edge w (b :: bs) hpol_r (fun _ => hbw)
                  (fun c hc hck => hbeats c (by simp [hc]) hck)
              rw [hrew, Option.getD_some]
              exact ⟨⟨m, []⟩, List.mem_of_head? hhead_ys, by simp [hm1], by
                simp only [hm1, penPivots.betterExtreme]; cases w.kind <;> simp⟩

private theorem foldl_stepPivots_hasBest_k0_aux (r : PenRule) (bars : List (MergedBar P))
    (k0 : FractalKind) :
    ∀ (rest seen : List (LocalFractal P)) (st : List (PenPivotCluster P)),
      rest ⊆ scanLocalFractals bars →
      rest.Pairwise (fun a b => a.first < b.first) →
      (∀ u ∈ seen, ∀ v ∈ rest, u.first < v.first) →
      Chan.Proofs.PenInvariantsPolarity.StackPolInv k0 st →
      StackTimeOrdR2 st →
      (∀ c ∈ st, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ seen ∧ m.1 ∈ scanLocalFractals bars) →
      (∀ x ∈ seen, x.kind = k0 → HasPeakGe x st) →
      let st' := rest.foldl (penPivots.stepPivots (fun a b => decide (ValidPenPair r bars a b))) st
      ∀ x ∈ seen ++ rest, x.kind = k0 → HasPeakGe x st' := by
  intro rest
  induction rest with
  | nil =>
    intro seen st _ _ _ _ _ _ hbest
    rw [List.append_nil]
    exact hbest
  | cons w ws ih =>
    intro seen st hsub hpw hord hpol htime hmem hbest
    obtain ⟨hw_scan, hws_sub⟩ := List.cons_subset.mp hsub
    obtain ⟨hw_lt, hws_pw⟩ := List.pairwise_cons.mp hpw
    set edge : LocalFractal P → LocalFractal P → Bool := fun a b => decide (ValidPenPair r bars a b)
    have hseen_lt : ∀ u ∈ seen, u.first < w.first := fun u hu => hord u hu w (by simp)
    have hmem_w : ∀ c ∈ st, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ scanLocalFractals bars ∧ m.1.first < w.first :=
      fun c hc m hm => ⟨(hmem c hc m hm).2, hseen_lt m.1 (hmem c hc m hm).1⟩
    obtain ⟨hpol', _⟩ := Chan.Proofs.PenInvariantsPolarity.inv_p2_stack_bottom_monotone_replace edge k0 st w hpol
    have htime' : StackTimeOrdR2 (penPivots.stepPivots edge st w) :=
      stepPivots_preserves_time_ord rfl hpol htime hmem_w hw_scan
    have hmem' : ∀ c ∈ penPivots.stepPivots edge st w, ∀ m ∈ c.first :: c.laterRev,
        m.1 ∈ seen ++ [w] ∧ m.1 ∈ scanLocalFractals bars :=
      fun c hc m hm =>
        ⟨stepPivots_preserves_mem (S := seen ++ [w]) edge st w (by simp)
          (fun c hc m hm => List.mem_append_left _ (hmem c hc m hm).1) c hc m hm,
         stepPivots_preserves_mem (S := scanLocalFractals bars) edge st w hw_scan
          (fun c hc m hm => (hmem c hc m hm).2) c hc m hm⟩
    have hbest' : ∀ x ∈ seen ++ [w], x.kind = k0 → HasPeakGe x (penPivots.stepPivots edge st w) := by
      intro x hx hxk
      rcases List.mem_append.mp hx with hx_s | hx_w
      · exact stepPivots_preserves_hasPeakGe_all r bars x w hw_scan hpol htime hmem_w hxk (hbest x hx_s hxk)
      · simp only [List.mem_singleton] at hx_w; cases hx_w
        have hpol_w : Chan.Proofs.PenInvariantsPolarity.StackPolInv w.kind st := hxk ▸ hpol
        exact stepPivots_hasPeakGe_self r bars w hw_scan hpol_w htime hmem_w
    have hord' : ∀ u ∈ seen ++ [w], ∀ v ∈ ws, u.first < v.first := by
      intro u hu v hv
      rcases List.mem_append.mp hu with hu_s | hu_w
      · exact hord u hu_s v (by simp [hv])
      · simp only [List.mem_singleton] at hu_w; subst hu_w; exact hw_lt v hv
    have hres := ih (seen ++ [w]) (penPivots.stepPivots edge st w) hws_sub hws_pw hord' hpol' htime' hmem' hbest'
    have happ : seen ++ [w] ++ ws = seen ++ w :: ws := by simp [List.append_assoc]
    rw [happ] at hres
    exact hres

private theorem foldl_stepPivots_hasBest_k0 (r : PenRule) (bars : List (MergedBar P))
    {f0 : LocalFractal P} {fs : List (LocalFractal P)}
    (hscan : scanLocalFractals bars = f0 :: fs) :
    let edge : LocalFractal P → LocalFractal P → Bool := fun a b => decide (ValidPenPair r bars a b)
    let st := (scanLocalFractals bars).foldl (penPivots.stepPivots edge) []
    ∀ x ∈ scanLocalFractals bars, x.kind = f0.kind → HasPeakGe x st := by
  intro edge st
  have hpw := scanLocalFractals_pairwise_first bars
  rw [hscan] at hpw
  obtain ⟨hf0_lt, hfs_pw⟩ := List.pairwise_cons.mp hpw
  have hpol0 : Chan.Proofs.PenInvariantsPolarity.StackPolInv f0.kind [⟨(f0, []), []⟩] := {
    nonempty := by simp
    cluster_eq := by
      intro c hc m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm; simp [penPivots.equalExtreme]
    alt := List.isChain_singleton _
    bottom_kind := by simp
  }
  have htime0 : StackTimeOrdR2 [⟨(f0, []), []⟩] := ⟨by simp, trivial⟩
  have hbest0 : ∀ x ∈ [f0], x.kind = f0.kind → HasPeakGe x [⟨(f0, []), []⟩] := by
    intro x hx _
    simp only [List.mem_singleton] at hx; cases hx
    exact ⟨⟨(f0, []), []⟩, by simp, rfl, by simp [penPivots.betterExtreme]⟩
  have hres := foldl_stepPivots_hasBest_k0_aux r bars f0.kind fs [f0] [⟨(f0, []), []⟩]
    (fun u hu => by rw [hscan]; exact List.mem_cons_of_mem _ hu)
    hfs_pw
    (fun u hu v hv => by simp only [List.mem_singleton] at hu; subst hu; exact hf0_lt v hv)
    hpol0 htime0
    (by
      intro c hc m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm
      exact ⟨by simp, by rw [hscan]; simp⟩)
    hbest0
  have hst_eq : st = fs.foldl (penPivots.stepPivots edge) [⟨(f0, []), []⟩] := by
    simp [st, hscan, penPivots.stepPivots]
  rw [hst_eq, hscan]
  exact hres

/-! ## 第四层：右交叉蕴含、末分型锚链二分与修补一步保尾（私有） -/

private theorem validPenPair_right_crossing {policy : InitIncludePolicy} {raw : List (Bar P)}
    {r : PenRule} {bs : List (MergedBar P)} (hnorm : klineNormalize policy raw = bs)
    {u₁ u₂ v₁ v₂ : LocalFractal P}
    (hv₁ : v₁ ∈ scanLocalFractals bs) (hv₂ : v₂ ∈ scanLocalFractals bs)
    (huk : u₁.kind = u₂.kind) (hvk : v₁.kind = v₂.kind)
    (hu_le : u₁.first ≤ u₂.first) (hv_le : v₁.first ≤ v₂.first)
    (hueq : u₁.extreme = u₂.extreme)
    (h12 : ValidPenPair r bs u₁ v₂) (h21 : ValidPenPair r bs u₂ v₁) :
    ValidPenPair r bs u₂ v₂ := by
  have h12_ord := validPenPair_extreme_order h12
  have hv_at : v₁.extremeAt ≤ v₂.extremeAt := extremeAt_le_of_first_le hnorm hv₁ hv₂ hv_le
  have hrange_v₁ : min u₁.extreme v₂.extreme ≤ v₁.middle.range.lo ∧
      v₁.middle.range.hi ≤ max u₁.extreme v₂.extreme := by
    have hu1_le_v1 : u₁.first ≤ v₁.first := by have := h21.2.1; omega
    exact validPenPair_middle_range h12 hv₁ hu1_le_v1 hv_le
  have hne12 : u₁.kind ≠ v₂.kind := h12.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← huk]; exact hne12
  · have := h21.2.1; omega
  · have := h21.2.2.1; simp only [LocalFractal.center] at *; omega
  · have := h21.2.2.2.1; omega
  · cases hk1 : u₁.kind with
    | bottom =>
      have hk2 : u₂.kind = .bottom := huk.symm.trans hk1
      have hvk2 : v₂.kind = .top := by cases h : v₂.kind <;> simp_all
      have hvk1 : v₁.kind = .top := hvk.trans hvk2
      have hlt12 : u₁.extreme < v₂.extreme := h12_ord.1 hk1
      have hv12_le : v₁.extreme ≤ v₂.extreme := by
        have h2 := hrange_v₁.2
        rw [max_eq_right hlt12.le] at h2
        simpa only [LocalFractal.extreme, hvk1] using h2
      have hm12 := h12.2.2.2.2.1
      have hm21 := h21.2.2.2.2.1
      simp only [hk1, hk2, ↓reduceIte, Bar.strictUp] at hm12 hm21 ⊢
      refine ⟨?_, ?_⟩
      · simp only [LocalFractal.extreme, hk1, hk2] at hueq
        rw [← hueq]; exact hm12.1
      · simp only [LocalFractal.extreme, hvk1, hvk2] at hv12_le
        exact lt_of_lt_of_le hm21.2 hv12_le
    | top =>
      have hk2 : u₂.kind = .top := huk.symm.trans hk1
      have hvk2 : v₂.kind = .bottom := by cases h : v₂.kind <;> simp_all
      have hvk1 : v₁.kind = .bottom := hvk.trans hvk2
      have hlt12 : v₂.extreme < u₁.extreme := h12_ord.2 hk1
      have hv21_le : v₂.extreme ≤ v₁.extreme := by
        have h1 := hrange_v₁.1
        rw [min_eq_right hlt12.le] at h1
        simpa only [LocalFractal.extreme, hvk1] using h1
      have hm12 := h12.2.2.2.2.1
      have hm21 := h21.2.2.2.2.1
      simp only [hk1, hk2, reduceCtorEq, ↓reduceIte, Bar.strictUp] at hm12 hm21 ⊢
      refine ⟨?_, ?_⟩
      · simp only [LocalFractal.extreme, hvk1, hvk2] at hv21_le
        exact lt_of_le_of_lt hv21_le hm21.1
      · simp only [LocalFractal.extreme, hk1, hk2] at hueq
        rw [← hueq]; exact hm12.2
  · intro hdisj
    have hd12 := h12.2.2.2.2.2.1 hdisj
    have hd21 := h21.2.2.2.2.2.1 hdisj
    cases hk1 : u₁.kind with
    | bottom =>
      have hk2 : u₂.kind = .bottom := huk.symm.trans hk1
      have hvk2 : v₂.kind = .top := by cases h : v₂.kind <;> simp_all
      have hvk1 : v₁.kind = .top := hvk.trans hvk2
      have hlt12 : u₁.extreme < v₂.extreme := h12_ord.1 hk1
      have hv12_le : v₁.extreme ≤ v₂.extreme := by
        have h2 := hrange_v₁.2
        rw [max_eq_right hlt12.le] at h2
        simpa only [LocalFractal.extreme, hvk1] using h2
      simp only [hk1, hk2, ↓reduceIte, Bar.strictUp] at hd12 hd21 ⊢
      refine ⟨?_, ?_⟩
      · rw [localFractal_range_lo_of_bottom hk2, ← hueq, ← localFractal_range_lo_of_bottom hk1]
        exact hd12.1
      · rw [localFractal_range_hi_of_top hvk2]
        rw [localFractal_range_hi_of_top hvk1] at hd21
        exact lt_of_lt_of_le hd21.2 hv12_le
    | top =>
      have hk2 : u₂.kind = .top := huk.symm.trans hk1
      have hvk2 : v₂.kind = .bottom := by cases h : v₂.kind <;> simp_all
      have hvk1 : v₁.kind = .bottom := hvk.trans hvk2
      have hlt12 : v₂.extreme < u₁.extreme := h12_ord.2 hk1
      have hv21_le : v₂.extreme ≤ v₁.extreme := by
        have h1 := hrange_v₁.1
        rw [min_eq_right hlt12.le] at h1
        simpa only [LocalFractal.extreme, hvk1] using h1
      simp only [hk1, hk2, reduceCtorEq, ↓reduceIte, Bar.strictUp] at hd12 hd21 ⊢
      refine ⟨?_, ?_⟩
      · rw [localFractal_range_lo_of_bottom hvk2]
        rw [localFractal_range_lo_of_bottom hvk1] at hd21
        exact lt_of_le_of_lt hv21_le hd21.1
      · rw [localFractal_range_hi_of_top hk2, ← hueq, ← localFractal_range_hi_of_top hk1]
        exact hd12.2
  · rw [List.all_eq_true]
    intro k hk
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
    have hj_lt : j < v₂.center - u₂.center + 1 := by
      have := List.length_take_le (v₂.center - u₂.center + 1) (bs.drop u₂.center)
      omega
    have hj_drop : j < (bs.drop u₂.center).length := by
      have := List.length_take_le' (v₂.center - u₂.center + 1) (bs.drop u₂.center)
      omega
    have hidx_lt : u₂.center + j < bs.length := by
      rw [List.length_drop] at hj_drop; omega
    have hget1 : ((bs.drop u₂.center).take (v₂.center - u₂.center + 1))[j] = bs[u₂.center + j] := by
      rw [List.getElem_take, List.getElem_drop]
    rw [hget1]
    have hmem12 : bs[u₂.center + j] ∈ (bs.drop u₁.center).take (v₂.center - u₁.center + 1) := by
      have hsub_lt : (u₂.center - u₁.center) + j < v₂.center - u₁.center + 1 := by
        simp only [LocalFractal.center] at *; omega
      have hadd : u₁.center + ((u₂.center - u₁.center) + j) = u₂.center + j := by
        simp only [LocalFractal.center] at *; omega
      have hget2 : ((bs.drop u₁.center).take (v₂.center - u₁.center + 1))[(u₂.center - u₁.center) + j]? =
          some bs[u₂.center + j] := by
        rw [List.getElem?_take_of_lt hsub_lt, List.getElem?_drop, hadd, List.getElem?_eq_getElem hidx_lt]
      exact List.mem_of_getElem? hget2
    rw [← hueq]
    exact List.all_eq_true.mp h12.2.2.2.2.2.2 bs[u₂.center + j] hmem12

private theorem rewindPivots_singleton_last_kind (e1 : LocalFractal P → LocalFractal P → Bool)
    (z : LocalFractal P) :
    ∀ (l : List (PenPivotCluster P)),
      l.IsChain (fun c1 c2 => c1.first.1.kind ≠ c2.first.1.kind) →
      (∀ h : l ≠ [], (l.head h).first.1.kind = z.kind) →
      ∀ (m : LocalFractal P × List (LocalFractal P)),
        penPivots.rewindPivots e1 z l = some [⟨m, []⟩] →
        ∀ h : l ≠ [], (l.getLast h).first.1.kind = z.kind
  | [], _, _, _, _, h => absurd rfl h
  | [_], _, hh, _, _, _ => by simpa using hh (by simp)
  | [_, q], _, _, _, hr, _ => by
    exfalso
    unfold penPivots.rewindPivots at hr
    split at hr
    · cases hl : penPivots.linkPivot e1 (some q) z with
      | some _ => simp [hl] at hr
      | none => simp [hl, penPivots.rewindPivots] at hr
    · cases hr
  | p :: q :: e :: es, halt, hh, m, hr, _ => by
    unfold penPivots.rewindPivots at hr
    split at hr
    · cases hl : penPivots.linkPivot e1 (some q) z with
      | some _ => simp [hl] at hr
      | none =>
        simp only [List.head?_cons, hl] at hr
        have hpq := (List.isChain_cons_cons.mp halt).1
        have hqe := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp halt).2).1
        have halt_e := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp halt).2).2
        have hh_e : ∀ h : e :: es ≠ [], ((e :: es).head h).first.1.kind = z.kind := by
          intro _
          have hpk := hh (by simp)
          cases hp1 : p.first.1.kind <;> cases hq1 : q.first.1.kind <;>
            cases he1 : e.first.1.kind <;> simp_all
        have hlast := rewindPivots_singleton_last_kind e1 z (e :: es) halt_e hh_e m hr (by simp)
        simpa using hlast
    · cases hr

private theorem stepPivots_last_z_cases (r : PenRule) (bars : List (MergedBar P))
    (b : MergedBar P) {f0 : LocalFractal P} {fs : List (LocalFractal P)} {z : LocalFractal P}
    (hscan0 : scanLocalFractals bars = f0 :: fs)
    (hscan1 : scanLocalFractals (bars ++ [b]) = scanLocalFractals bars ++ [z]) :
    let e0 : LocalFractal P → LocalFractal P → Bool := fun x y => decide (ValidPenPair r bars x y)
    let e1 : LocalFractal P → LocalFractal P → Bool := fun x y => decide (ValidPenPair r (bars ++ [b]) x y)
    let st0 := (scanLocalFractals bars).foldl (penPivots.stepPivots e0) []
    let st1 := (scanLocalFractals (bars ++ [b])).foldl (penPivots.stepPivots e1) []
    let anc0 := (st0.head?.map (fun c => (c.first.1 :: c.first.2).reverse)).getD []
    let anc1 := (st1.head?.map (fun c => (c.first.1 :: c.first.2).reverse)).getD []
    anc1 = anc0 ∨
      (∃ init, anc1 = init ++ [z] ∧
        (init = [] → ∀ x ∈ scanLocalFractals bars,
          penPivots.equalExtreme x z = false ∧ penPivots.betterExtreme x z = false) ∧
        (∀ p, init.getLast? = some p → ∀ x ∈ scanLocalFractals bars,
          penPivots.equalExtreme x z = true → e1 p x = false)) := by
  intro e0 e1 st0 st1 anc0 anc1
  have he : ∀ x ∈ scanLocalFractals bars, ∀ y ∈ scanLocalFractals bars, e1 x y = e0 x y := by
    intro x hx y hy
    simp only [e0, e1, decide_eq_decide]
    exact validPenPair_append_iff r bars b hx hy
  have hst0_inv : StackInv (scanLocalFractals bars) e0 st0 :=
    (foldl_stepPivots_inv e0 (scanLocalFractals bars) (fun _ h => h) [] (by simp [StackInv])).1
  have hst0_inv1 : StackInv (scanLocalFractals bars) e1 st0 := by
    intro c hc m hm
    obtain ⟨hm1, hm2, hmch⟩ := hst0_inv c hc m hm
    refine ⟨hm1, hm2, ?_⟩
    have hsub : (m.1 :: m.2).reverse ⊆ scanLocalFractals bars := by
      intro u hu
      simp only [List.mem_reverse, List.mem_cons] at hu
      rcases hu with rfl | hu'
      · exact hm1
      · exact hm2 hu'
    have haux : ∀ (l : List (LocalFractal P)), l ⊆ scanLocalFractals bars →
        l.IsChain (EdgeRel e0) → l.IsChain (EdgeRel e1) := by
      intro l
      induction l with
      | nil => intro _ _; exact .nil
      | cons u us ih =>
        intro hl hch
        cases us with
        | nil => exact List.isChain_singleton u
        | cons v vs =>
          obtain ⟨huv, htail⟩ := List.isChain_cons_cons.mp hch
          refine List.isChain_cons_cons.mpr ⟨?_, ih (fun w hw => hl (List.mem_cons_of_mem _ hw)) htail⟩
          simp only [EdgeRel] at huv ⊢
          rw [he u (hl (by simp)) v (hl (by simp))]
          exact huv
    exact haux _ hsub hmch
  have hfold_eq : (scanLocalFractals bars).foldl (penPivots.stepPivots e1) [] = st0 :=
    foldl_stepPivots_congr he (scanLocalFractals bars) (fun _ h => h) [] (by simp [StackInv])
  have hst1_eq : st1 = penPivots.stepPivots e1 st0 z := by
    simp only [st1, hscan1, List.foldl_append, List.foldl_cons, List.foldl_nil, hfold_eq]
  obtain ⟨hpol0, htime0, hnb0⟩ := foldl_stepPivots_noBypass r bars z hscan0
  have hbest0 := foldl_stepPivots_hasBest_k0 r bars hscan0
  change Chan.Proofs.PenInvariantsPolarity.StackPolInv f0.kind st0 at hpol0
  change StackTimeOrdR2 st0 at htime0
  change ∀ x ∈ scanLocalFractals bars, x.kind = f0.kind → HasPeakGe x st0 at hbest0
  have hpw1 := scanLocalFractals_pairwise_first (bars ++ [b])
  rw [hscan1] at hpw1
  have hz_gt : ∀ u ∈ scanLocalFractals bars, u.first < z.first := by
    intro u hu
    have hpair := List.pairwise_append.mp hpw1
    exact hpair.2.2 u hu z (by simp)
  have hmem0_z : ∀ c ∈ st0, ∀ m ∈ c.first :: c.laterRev,
      m.1 ∈ scanLocalFractals (bars ++ [b]) ∧ m.1.first < z.first := by
    intro c hc m hm
    have hm1 := (hst0_inv c hc m hm).1
    exact ⟨by rw [hscan1]; exact List.mem_append_left _ hm1, hz_gt m.1 hm1⟩
  have hz_scan : z ∈ scanLocalFractals (bars ++ [b]) := by rw [hscan1]; simp
  have hnb0_1 : StackNoBypass e1 z (scanLocalFractals bars) st0 := by
    intro above c below hst ⟨m, hm_c, x, hx_mem, hxz, hmx⟩
    have hm1 : m.1 ∈ scanLocalFractals bars := (hst0_inv c (by rw [hst]; simp) m hm_c).1
    rw [he m.1 hm1 x hx_mem] at hmx
    exact hnb0 above c below hst ⟨m, hm_c, x, hx_mem, hxz, hmx⟩
  -- Helper for the rewind case when `rewindPivots e1 z st = some ys`
  have hrew_case : ∀ (pref_st : List (PenPivotCluster P)) (sub_st ys : List (PenPivotCluster P)),
      st0 = pref_st ++ sub_st →
      (∀ T ∈ pref_st, T.first.1.kind ≠ z.kind) →
      Chan.Proofs.PenInvariantsPolarity.StackPolInv f0.kind sub_st →
      StackTimeOrdR2 sub_st →
      (∀ h : sub_st ≠ [], (sub_st.head h).first.1.kind = z.kind) →
      penPivots.rewindPivots e1 z sub_st = some ys →
      ∃ init, ((ys.head?.map (fun c => (c.first.1 :: c.first.2).reverse)).getD []) = init ++ [z] ∧
        (init = [] → ∀ x ∈ scanLocalFractals bars,
          penPivots.equalExtreme x z = false ∧ penPivots.betterExtreme x z = false) ∧
        (∀ p, init.getLast? = some p → ∀ x ∈ scanLocalFractals bars,
          penPivots.equalExtreme x z = true → e1 p x = false) := by
    intro pref_st sub_st ys hsplit hpref_ne hpol_s htime_s hhead_s hrew
    have hmem_s : ∀ c ∈ sub_st, ∀ m ∈ c.first :: c.laterRev,
        m.1 ∈ scanLocalFractals (bars ++ [b]) ∧ m.1.first < z.first :=
      fun c hc => hmem0_z c (by rw [hsplit]; exact List.mem_append_right _ hc)
    obtain ⟨popped, rest', m_z, hsub_pop, _, hys_m, hm_z1, hpop_bet, hlink_d, hnil_m, _⟩ :=
      rewindPivots_spec r (bars ++ [b]) z hz_scan sub_st f0.kind ys hpol_s htime_s hmem_s hhead_s hrew
    refine ⟨m_z.2.reverse, ?_, ?_, ?_⟩
    · simp [hys_m, hm_z1]
    · intro hnil x hx
      have hm2_nil : m_z.2 = [] := List.reverse_eq_nil_iff.mp hnil
      -- If rest' = c :: _, then m_z.2 = dm.1 :: dm.2 ≠ [], contradiction! So rest' = []!
      have hrest_nil : rest' = [] := by
        cases hrc : rest' with
        | nil => rfl
        | cons d ds =>
          obtain ⟨dm, _, hpref, _⟩ := hlink_d d (by simp [hrc])
          rw [hm2_nil] at hpref; cases hpref
      -- Therefore `sub_st = popped`, so EVERY frame in `st0` of kind `z.kind` is in `popped` and beaten by `z`!
      have hzk_f0 : z.kind = f0.kind := by
        have hbot_s : (sub_st.getLast hpol_s.nonempty).first.1.kind = f0.kind := hpol_s.bottom_kind
        have hys_sing : penPivots.rewindPivots e1 z sub_st = some [⟨m_z, []⟩] := by
          rw [hrew, hys_m, hrest_nil]
        have hlast_z := rewindPivots_singleton_last_kind e1 z sub_st hpol_s.alt hhead_s m_z hys_sing hpol_s.nonempty
        exact hlast_z.symm.trans hbot_s
      have hbeats_x : x.kind = z.kind → penPivots.betterExtreme z x = true := by
        intro hxk
        obtain ⟨T, hT_st, hTk, hTnb⟩ := hbest0 x hx (hxk.trans hzk_f0)
        rw [hsplit, List.mem_append] at hT_st
        rcases hT_st with hT_pref | hT_sub
        · exact absurd (hTk.trans hxk) (hpref_ne T hT_pref)
        · rw [hsub_pop, hrest_nil, List.append_nil] at hT_sub
          have hzt := hpop_bet T hT_sub (hTk.trans hxk)
          by_contra hne
          have hxz_f := Bool.eq_false_iff.mpr hne
          obtain ⟨_, hnot_zt⟩ := betterExtreme_false_of_not_better_trans hTk hTnb hxk hxz_f
          simp [hnot_zt] at hzt
      constructor
      · by_contra hne
        have heq := Bool.eq_true_of_not_eq_false hne
        have hzx := hbeats_x ((equalExtreme_iff_r2 x z).mp heq).1
        have hnb := not_betterExtreme_of_eq heq
        simp [hnb] at hzx
      · by_contra hne
        have hbet := Bool.eq_true_of_not_eq_false hne
        have hzx := hbeats_x ((betterExtreme_iff_r2 x z).mp hbet).1
        rw [betterExtreme_iff_r2] at hbet hzx
        cases hz1 : z.kind <;> rw [hz1] at hbet hzx
        · simp only [hbet.1, ↓reduceIte] at hbet hzx; exact lt_asymm hbet.2 hzx.2
        · simp only [hbet.1, reduceCtorEq, ↓reduceIte] at hbet hzx; exact lt_asymm hbet.2 hzx.2
    · intro p hp x hx hxz
      -- Since `m_z.2.reverse.getLast? = some p`, `m_z.2` is nonempty, so `rest'` is nonempty!
      cases hrc : rest' with
      | nil =>
        have hm2 := hnil_m hrc
        rw [hm2] at hp; simp at hp
      | cons c below =>
        obtain ⟨dm, hdm, hpref, _⟩ := hlink_d c (by simp [hrc])
        have hpm : p = dm.1 := by
          rw [hpref, List.reverse_cons, List.getLast?_append_of_ne_nil _ (by simp)] at hp
          simpa using Option.some.inj hp.symm
        subst hpm
        by_contra hne
        have he1_px : e1 dm.1 x = true := Bool.eq_true_of_not_eq_false hne
        have hst_split : st0 = (pref_st ++ popped) ++ c :: below := by
          rw [hsplit, hsub_pop, hrc, List.append_assoc]
        obtain ⟨T, hT_ab, hTk, hTnb⟩ := hnb0_1 (pref_st ++ popped) c below hst_split ⟨dm, hdm, x, hx, hxz, he1_px⟩
        rw [List.mem_append] at hT_ab
        rcases hT_ab with hT_pref | hT_pop
        · exact hpref_ne T hT_pref hTk
        · have hzt := hpop_bet T hT_pop hTk
          simp [hTnb] at hzt
  -- Now split on `st0` (nonempty since `hpol0.nonempty`) and the 4 branches of `stepPivots e1 st0 z`!
  cases hst0 : st0 with
  | nil => exact absurd hst0 hpol0.nonempty
  | cons a rest =>
    rw [hst0] at hst1_eq hpol0 htime0 hnb0_1 hbest0 hmem0_z
    simp only [penPivots.stepPivots] at hst1_eq
    split at hst1_eq
    · -- Branch 1: equalExtreme z a.first.1 => `anc1 = anc0`!
      left
      cases hlink : penPivots.linkPivot e1 rest.head? z with
      | none => simp [anc1, anc0, hst1_eq, hlink, hst0]
      | some m_z => simp [anc1, anc0, hst1_eq, hlink, hst0]
    · split at hst1_eq
      · -- Branch 2: z.kind = a.first.1.kind
        rename_i _ hzk_a
        cases hrew : penPivots.rewindPivots e1 z (a :: rest) with
        | none =>
          left
          simp [anc1, anc0, hst1_eq, hrew, hst0]
        | some ys =>
          right
          rw [hrew, Option.getD_some] at hst1_eq
          simpa only [anc1, hst1_eq] using
            hrew_case [] (a :: rest) ys (by simp [hst0]) (by simp) hpol0 htime0 (fun _ => hzk_a.symm) hrew
      · -- Branch 3 & 4: z.kind ≠ a.first.1.kind
        rename_i _ hzk_ne_a
        cases hlink : penPivots.linkPivot e1 (some a) z with
        | some m_z =>
          right
          rw [hlink] at hst1_eq
          obtain ⟨hm1, _, hmsome⟩ := linkPivot_some_info hlink
          obtain ⟨dm, hdm, hpref, _⟩ := hmsome a rfl
          refine ⟨m_z.2.reverse, ?_, ?_, ?_⟩
          · simp [anc1, hst1_eq, hm1]
          · intro hnil
            have hm2 := List.reverse_eq_nil_iff.mp hnil
            rw [hpref] at hm2; cases hm2
          · intro p hp x hx hxz
            have hpm : p = dm.1 := by
              rw [hpref, List.reverse_cons, List.getLast?_append_of_ne_nil _ (by simp)] at hp
              simpa using Option.some.inj hp.symm
            subst hpm
            by_contra hne
            have he1_px : e1 dm.1 x = true := Bool.eq_true_of_not_eq_false hne
            obtain ⟨T, hT, _, _⟩ := hnb0_1 [] a rest rfl ⟨dm, hdm, x, hx, hxz, he1_px⟩
            simp at hT
        | none =>
          rw [hlink] at hst1_eq
          cases hrew : penPivots.rewindPivots e1 z rest with
          | none =>
            left
            simp [anc1, anc0, hst1_eq, hrew, hst0]
          | some ys =>
            right
            rw [hrew, Option.getD_some] at hst1_eq
            cases rest with
            | nil => simp [penPivots.rewindPivots] at hrew
            | cons d ds =>
              have had : a.first.1.kind ≠ d.first.1.kind := (List.isChain_cons_cons.mp hpol0.alt).1
              have hdz : d.first.1.kind = z.kind := by
                cases ha1 : a.first.1.kind <;> cases hd1 : d.first.1.kind <;>
                  cases hz1 : z.kind <;> simp_all
              have hpol_r : Chan.Proofs.PenInvariantsPolarity.StackPolInv f0.kind (d :: ds) := {
                nonempty := by simp
                cluster_eq := fun c hc => hpol0.cluster_eq c (by simp [hc])
                alt := (List.isChain_cons_cons.mp hpol0.alt).2
                bottom_kind := by simpa using hpol0.bottom_kind
              }
              simpa only [anc1, hst1_eq] using
                hrew_case [a] (d :: ds) ys (by simp [hst0])
                  (by intro T hT; simp only [List.mem_singleton] at hT; subst hT; exact fun h => hzk_ne_a h.symm)
                  hpol_r htime0.2 (fun _ => hdz) hrew

/-! ## 第五层：收尾修补在追加末分型时的分叉与保尾引理（私有） -/

private theorem validPenPair_not_from_max_first (r : PenRule) (bars : List (MergedBar P))
    {A : List (LocalFractal P)} {z x : LocalFractal P}
    (hmax : ∀ u ∈ A, u.first < z.first) (hx : x ∈ A ++ [z]) :
    decide (ValidPenPair r bars z x) = false := by
  rw [decide_eq_false_iff_not]
  intro hvp
  have hsep := hvp.2.1
  rcases List.mem_append.mp hx with hxA | hxz
  · have := hmax x hxA; omega
  · simp only [List.mem_singleton] at hxz; subst hxz; omega

private theorem list_find?_append_singleton {α : Type _} (l : List α) (z : α) (p : α → Bool) :
    (l ++ [z]).find? p = match l.find? p with | some x => some x | none => if p z then some z else none := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.find?_cons]
    cases p x <;> simp [ih]

private theorem list_findSome?_append_singleton {α β : Type _} (l : List α) (z : α) (f : α → Option β) :
    (l ++ [z]).findSome? f = match l.findSome? f with | some y => some y | none => f z := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.findSome?_cons]
    cases f x <;> simp [ih]

private theorem list_find?_eq_none_iff_r2 {α : Type _} {l : List α} {p : α → Bool} :
    l.find? p = none ↔ ∀ x ∈ l, p x = false := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.find?_cons, List.mem_cons]
    cases hpx : p x with
    | true =>
      simp only [reduceCtorEq, false_iff, not_forall]
      exact ⟨x, Or.inl rfl, by simp [hpx]⟩
    | false =>
      simp only [ih]
      constructor
      · intro h y hy
        rcases hy with rfl | hy'
        · exact hpx
        · exact h y hy'
      · intro h y hy
        exact h y (Or.inr hy)

private theorem list_findSome?_eq_none_iff_r2 {α β : Type _} {l : List α} {f : α → Option β} :
    l.findSome? f = none ↔ ∀ x ∈ l, f x = none := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.findSome?_cons, List.mem_cons]
    cases hfx : f x with
    | some y =>
      simp only [reduceCtorEq, false_iff, not_forall]
      exact ⟨x, Or.inl rfl, by simp [hfx]⟩
    | none =>
      simp only [ih]
      constructor
      · intro h y hy
        rcases hy with rfl | hy'
        · exact hfx
        · exact h y hy'
      · intro h y hy
        exact h y (Or.inr hy)

private theorem list_findSome?_eq_some_mem_r2 {α β : Type _} {l : List α} {f : α → Option β} {y : β}
    (h : l.findSome? f = some y) : ∃ x ∈ l, f x = some y := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.findSome?_cons] at h
    cases hfa : f a with
    | some b =>
      rw [hfa] at h
      cases Option.some.inj h
      exact ⟨a, by simp, hfa⟩
    | none =>
      rw [hfa] at h
      obtain ⟨x, hx, hfx⟩ := ih h
      exact ⟨x, by simp [hx], hfx⟩

private theorem list_find?_eq_some_mem_r2 {α : Type _} {l : List α} {p : α → Bool} {x : α}
    (h : l.find? p = some x) : x ∈ l ∧ p x = true := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.find?_cons] at h
    cases hpa : p a with
    | true =>
      rw [hpa] at h
      cases Option.some.inj h
      exact ⟨by simp, hpa⟩
    | false =>
      rw [hpa] at h
      obtain ⟨hx, hpx⟩ := ih h
      exact ⟨by simp [hx], hpx⟩

/-- 当 `xs ⊆ A` 时，在 `A ++ [z]` 上做一步 `penRepair` 要么与在 `A` 上完全一致，
要么直接产出以 `z` 为末元素的链 `ys`。 -/
private theorem penRepair_on_append_z_cases (tie : PenTiePolicy) (r : PenRule)
    (bars : List (MergedBar P)) (b : MergedBar P) {z : LocalFractal P}
    (hscan1 : scanLocalFractals (bars ++ [b]) = scanLocalFractals bars ++ [z]) :
    let A := scanLocalFractals bars
    let e0 : LocalFractal P → LocalFractal P → Bool := fun x y => decide (ValidPenPair r bars x y)
    let e1 : LocalFractal P → LocalFractal P → Bool := fun x y => decide (ValidPenPair r (bars ++ [b]) x y)
    ∀ (xs : List (LocalFractal P)) (prior : Option (LocalFractal P)),
      xs ⊆ A → (∀ p ∈ prior, p ∈ A) →
      penPivots.penRepair tie e1 (A ++ [z]) prior xs = penPivots.penRepair tie e0 A prior xs ∨
        ∃ ys, penPivots.penRepair tie e1 (A ++ [z]) prior xs = some ys ∧ ys.getLast? = some z := by
  intro A e0 e1
  have he : ∀ x ∈ A, ∀ y ∈ A, e1 x y = e0 x y := by
    intro x hx y hy
    simp only [e0, e1, decide_eq_decide]
    exact validPenPair_append_iff r bars b hx hy
  have hpw1 := scanLocalFractals_pairwise_first (bars ++ [b])
  rw [hscan1] at hpw1
  have hz_gt : ∀ u ∈ A, u.first < z.first := by
    intro u hu
    exact (List.pairwise_append.mp hpw1).2.2 u hu z (by simp)
  have hno_from_z : ∀ x ∈ A ++ [z], e1 z x = false :=
    fun x hx => validPenPair_not_from_max_first r (bars ++ [b]) hz_gt hx
  intro xs
  induction xs with
  | nil =>
    intro prior _ _
    left; simp [penPivots.penRepair]
  | cons a rest ih =>
    intro prior hxs hpr
    obtain ⟨ha, hrest⟩ := List.cons_subset.mp hxs
    unfold penPivots.penRepair
    dsimp only
    cases rest with
    | nil =>
      -- Last element `[a]` (`rest = []`, `next = none`)
      -- Compare `prepend`
      have hprep_eq :
          (if prior.isNone then (a :: (A ++ [z])).findSome? (fun x =>
            if penPivots.equalExtreme x a then ((A ++ [z]).find? (e1 · x)).map (·, x) else none)
          else none) =
          (if prior.isNone then
            match (a :: A).findSome? (fun x =>
              if penPivots.equalExtreme x a then (A.find? (e0 · x)).map (·, x) else none) with
            | some xy => some xy
            | none => if penPivots.equalExtreme z a then ((A ++ [z]).find? (e1 · z)).map (·, z) else none
          else none) := by
        split
        · rw [show a :: (A ++ [z]) = (a :: A) ++ [z] from rfl, list_findSome?_append_singleton]
          have hsub_eq : (a :: A).findSome? (fun x =>
              if penPivots.equalExtreme x a then ((A ++ [z]).find? (e1 · x)).map (·, x) else none) =
            (a :: A).findSome? (fun x =>
              if penPivots.equalExtreme x a then (A.find? (e0 · x)).map (·, x) else none) := by
            apply list_findSome?_congr
            intro x hx
            have hxA : x ∈ A := by rcases List.mem_cons.mp hx with rfl | h <;> assumption
            have hfz : (A ++ [z]).find? (e1 · x) = A.find? (e0 · x) := by
              rw [list_find?_append_singleton, hno_from_z x (List.mem_append_left _ hxA)]
              have hcongr : A.find? (e1 · x) = A.find? (e0 · x) :=
                list_find?_congr (fun y hy => he y hy x hxA)
              rw [hcongr]
              cases A.find? (e0 · x) <;> rfl
            rw [hfz]
          rw [hsub_eq]
          cases (a :: A).findSome? (fun x =>
            if penPivots.equalExtreme x a then (A.find? (e0 · x)).map (·, x) else none) <;> rfl
        · rfl
      have hprep1_iff : (if prior.isNone then (a :: (A ++ [z])).findSome? (fun x =>
          if penPivots.equalExtreme x a && [].head?.all (e1 x ·) then ((A ++ [z]).find? (e1 · x)).map (·, x) else none)
          else none) =
        (if prior.isNone then (a :: (A ++ [z])).findSome? (fun x =>
          if penPivots.equalExtreme x a then ((A ++ [z]).find? (e1 · x)).map (·, x) else none)
          else none) := by
        split
        · apply list_findSome?_congr; intro x _; simp
        · rfl
      have hprep0_iff : (if prior.isNone then (a :: A).findSome? (fun x =>
          if penPivots.equalExtreme x a && [].head?.all (e0 x ·) then (A.find? (e0 · x)).map (·, x) else none)
          else none) =
        (if prior.isNone then (a :: A).findSome? (fun x =>
          if penPivots.equalExtreme x a then (A.find? (e0 · x)).map (·, x) else none)
          else none) := by
        split
        · apply list_findSome?_congr; intro x _; simp
        · rfl
      rw [hprep1_iff, hprep0_iff]
      -- Case split on `prepend` on `A`:
      cases hprep0 : (if prior.isNone then (a :: A).findSome? (fun x =>
          if penPivots.equalExtreme x a then (A.find? (e0 · x)).map (·, x) else none) else none) with
      | some xy =>
        have hprep1 : (if prior.isNone then (a :: (A ++ [z])).findSome? (fun x =>
            if penPivots.equalExtreme x a then ((A ++ [z]).find? (e1 · x)).map (·, x) else none)
          else none) = some xy := by
          rw [hprep_eq]
          cases hpi : prior.isNone <;> simp_all
        left; rw [hprep1]
      | none =>
        -- Check whether `prepend` on `A ++ [z]` becomes `some (_, z)`!
        cases hprep1 : (if prior.isNone then (a :: (A ++ [z])).findSome? (fun x =>
            if penPivots.equalExtreme x a then ((A ++ [z]).find? (e1 · x)).map (·, x) else none)
          else none) with
        | some xy =>
          right
          have hxy2 : xy.2 = z := by
            rw [hprep_eq] at hprep1
            cases hpi : prior.isNone
            · simp [hpi] at hprep1
            · simp only [hpi, ↓reduceIte] at hprep0 hprep1
              rw [hprep0] at hprep1
              dsimp only at hprep1
              split at hprep1
              · simp only [Option.map_eq_some_iff] at hprep1
                obtain ⟨y, _, hyz⟩ := hprep1
                exact congrArg Prod.snd hyz.symm
              · cases hprep1
          exact ⟨[xy.1, xy.2], rfl, by simp [hxy2]⟩
        | none =>
          -- Now both `prepend` are `none`; compare `append`!
          have happ_cases :
              (a :: (A ++ [z])).findSome? (fun x =>
                if penPivots.equalExtreme x a && prior.all (e1 · x) then
                  ((A ++ [z]).find? (e1 x ·)).map (x, ·)
                else none) =
              (a :: A).findSome? (fun x =>
                if penPivots.equalExtreme x a && prior.all (e0 · x) then
                  (A.find? (e0 x ·)).map (x, ·)
                else none) ∨
              ∃ p, (a :: (A ++ [z])).findSome? (fun x =>
                if penPivots.equalExtreme x a && prior.all (e1 · x) then
                  ((A ++ [z]).find? (e1 x ·)).map (x, ·)
                else none) = some (p, z) := by
            rw [show a :: (A ++ [z]) = (a :: A) ++ [z] from rfl, list_findSome?_append_singleton]
            have hz_none : (if penPivots.equalExtreme z a && prior.all (e1 · z) then
                ((A ++ [z]).find? (e1 z ·)).map (z, ·) else none) = none := by
              have hfz : (A ++ [z]).find? (e1 z ·) = none :=
                list_find?_eq_none_iff_r2.mpr (fun y hy => hno_from_z y hy)
              simp [hfz]
            suffices ∀ l : List (LocalFractal P), l ⊆ A →
                l.findSome? (fun x =>
                  if penPivots.equalExtreme x a && prior.all (e1 · x) then
                    ((A ++ [z]).find? (e1 x ·)).map (x, ·)
                  else none) =
                l.findSome? (fun x =>
                  if penPivots.equalExtreme x a && prior.all (e0 · x) then
                    (A.find? (e0 x ·)).map (x, ·)
                  else none) ∨
                ∃ p, l.findSome? (fun x =>
                  if penPivots.equalExtreme x a && prior.all (e1 · x) then
                    ((A ++ [z]).find? (e1 x ·)).map (x, ·)
                  else none) = some (p, z) by
              rcases this (a :: A) (List.cons_subset.mpr ⟨ha, fun _ h => h⟩) with heq | ⟨p, hp⟩
              · left
                rw [heq]
                cases (a :: A).findSome? (fun x =>
                  if penPivots.equalExtreme x a && prior.all (e0 · x) then
                    (A.find? (e0 x ·)).map (x, ·)
                  else none) with
                | some _ => rfl
                | none => exact hz_none
              · right; exact ⟨p, by rw [hp]⟩
            intro l hl
            induction l with
            | nil => left; rfl
            | cons x xs' ihl =>
              obtain ⟨hxA, hxs'⟩ := List.cons_subset.mp hl
              have hp_eq : prior.all (e1 · x) = prior.all (e0 · x) := by
                cases hph : prior with
                | none => rfl
                | some p => exact he p (hpr p (by simp [hph])) x hxA
              have hf_eq : A.find? (e1 x ·) = A.find? (e0 x ·) :=
                list_find?_congr (fun y hy => he x hxA y hy)
              have hfx1 : (A ++ [z]).find? (e1 x ·) =
                  match A.find? (e0 x ·) with
                  | some y => some y
                  | none => if e1 x z then some z else none := by
                rw [list_find?_append_singleton, hf_eq]
                cases A.find? (e0 x ·) <;> rfl
              simp only [List.findSome?_cons]
              rw [hp_eq, hfx1]
              by_cases hcond : (penPivots.equalExtreme x a && prior.all (e0 · x)) = true
              · simp only [hcond, ↓reduceIte]
                cases hfx : A.find? (e0 x ·) with
                | some y => left; rfl
                | none =>
                  cases hxz : e1 x z with
                  | true => right; exact ⟨x, by simp⟩
                  | false => simpa using ihl hxs'
              · have hcond' : (penPivots.equalExtreme x a && prior.all (e0 · x)) = false :=
                  Bool.eq_false_iff.mpr hcond
                simp only [hcond', Bool.false_eq_true, ↓reduceIte]
                exact ihl hxs'
          have happ1_iff : (if ([] : List (LocalFractal P)).head?.isNone then (a :: (A ++ [z])).findSome? (fun x =>
              if penPivots.equalExtreme x a && prior.all (e1 · x) then
                ((A ++ [z]).find? (e1 x ·)).map (x, ·)
              else none) else none) =
            (a :: (A ++ [z])).findSome? (fun x =>
              if penPivots.equalExtreme x a && prior.all (e1 · x) then
                ((A ++ [z]).find? (e1 x ·)).map (x, ·)
              else none) := rfl
          have happ0_iff : (if ([] : List (LocalFractal P)).head?.isNone then (a :: A).findSome? (fun x =>
              if penPivots.equalExtreme x a && prior.all (e0 · x) then
                (A.find? (e0 x ·)).map (x, ·)
              else none) else none) =
            (a :: A).findSome? (fun x =>
              if penPivots.equalExtreme x a && prior.all (e0 · x) then
                (A.find? (e0 x ·)).map (x, ·)
              else none) := rfl
          rw [happ1_iff, happ0_iff]
          rcases happ_cases with happ_eq | ⟨p, happ_z⟩
          · rw [happ_eq]
            cases (a :: A).findSome? (fun x =>
                if penPivots.equalExtreme x a && prior.all (e0 · x) then
                  (A.find? (e0 x ·)).map (x, ·)
                else none) with
            | some xy => left; rfl
            | none =>
              have hrep_iff1 : (A ++ [z]).find? (fun x => penPivots.preferPivot tie x a && prior.all (e1 · x) &&
                  ([] : List (LocalFractal P)).head?.all (e1 x ·)) =
                (A ++ [z]).find? (fun x => penPivots.preferPivot tie x a && prior.all (e1 · x)) :=
                list_find?_congr (fun _ _ => by simp)
              have hrep_iff0 : A.find? (fun x => penPivots.preferPivot tie x a && prior.all (e0 · x) &&
                  ([] : List (LocalFractal P)).head?.all (e0 x ·)) =
                A.find? (fun x => penPivots.preferPivot tie x a && prior.all (e0 · x)) :=
                list_find?_congr (fun _ _ => by simp)
              rw [hrep_iff1, hrep_iff0, list_find?_append_singleton]
              have hrep_eq : A.find? (fun x => penPivots.preferPivot tie x a && prior.all (e1 · x)) =
                  A.find? (fun x => penPivots.preferPivot tie x a && prior.all (e0 · x)) := by
                apply list_find?_congr
                intro x hxA
                have hp_eq : prior.all (e1 · x) = prior.all (e0 · x) := by
                  cases hph : prior with
                  | none => rfl
                  | some p => exact he p (hpr p (by simp [hph])) x hxA
                rw [hp_eq]
              rw [hrep_eq]
              cases A.find? (fun x => penPivots.preferPivot tie x a && prior.all (e0 · x)) with
              | some x => left; rfl
              | none =>
                cases hrepz : (penPivots.preferPivot tie z a && prior.all (e1 · z)) with
                | true => right; exact ⟨[z], rfl, rfl⟩
                | false => left; simp [penPivots.penRepair]
          · right; rw [happ_z]; exact ⟨[p, z], rfl, rfl⟩
    | cons nxt tail =>
      have hnxt : nxt ∈ A := hrest (by simp)
      have hprep_eq :
          (if prior.isNone then (a :: (A ++ [z])).findSome? (fun x =>
            if penPivots.equalExtreme x a && (nxt :: tail).head?.all (e1 x ·) then ((A ++ [z]).find? (e1 · x)).map (·, x) else none)
          else none) =
          (if prior.isNone then (a :: A).findSome? (fun x =>
            if penPivots.equalExtreme x a && (nxt :: tail).head?.all (e0 x ·) then (A.find? (e0 · x)).map (·, x) else none)
          else none) := by
        split
        · rw [show a :: (A ++ [z]) = (a :: A) ++ [z] from rfl, list_findSome?_append_singleton]
          have hsub : (a :: A).findSome? (fun x =>
              if penPivots.equalExtreme x a && (nxt :: tail).head?.all (e1 x ·) then ((A ++ [z]).find? (e1 · x)).map (·, x) else none) =
            (a :: A).findSome? (fun x =>
              if penPivots.equalExtreme x a && (nxt :: tail).head?.all (e0 x ·) then (A.find? (e0 · x)).map (·, x) else none) := by
            apply list_findSome?_congr
            intro x hx
            have hxA : x ∈ A := by rcases List.mem_cons.mp hx with rfl | h <;> assumption
            have hxn : (nxt :: tail).head?.all (e1 x ·) = (nxt :: tail).head?.all (e0 x ·) := by
              simpa using he x hxA nxt hnxt
            have hfz : (A ++ [z]).find? (e1 · x) = A.find? (e0 · x) := by
              rw [list_find?_append_singleton, hno_from_z x (List.mem_append_left _ hxA)]
              rw [list_find?_congr (fun y hy => he y hy x hxA)]
              cases A.find? (e0 · x) <;> rfl
            rw [hxn, hfz]
          rw [hsub]
          have hz0 : (nxt :: tail).head?.all (e1 z ·) = false := by
            simpa using hno_from_z nxt (List.mem_append_left _ hnxt)
          cases (a :: A).findSome? (fun x =>
              if penPivots.equalExtreme x a && (nxt :: tail).head?.all (e0 x ·) then (A.find? (e0 · x)).map (·, x) else none) with
          | some _ => rfl
          | none => rw [hz0]; simp
        · rfl
      have happ_nil1 : (if (nxt :: tail).head?.isNone then (a :: (A ++ [z])).findSome? (fun x =>
            if penPivots.equalExtreme x a && prior.all (e1 · x) then ((A ++ [z]).find? (e1 x ·)).map (x, ·) else none)
          else none) = none := rfl
      have happ_nil0 : (if (nxt :: tail).head?.isNone then (a :: A).findSome? (fun x =>
            if penPivots.equalExtreme x a && prior.all (e0 · x) then (A.find? (e0 x ·)).map (x, ·) else none)
          else none) = none := rfl
      have hrep_eq :
          (A ++ [z]).find? (fun x => penPivots.preferPivot tie x a && prior.all (e1 · x) && (nxt :: tail).head?.all (e1 x ·)) =
          A.find? (fun x => penPivots.preferPivot tie x a && prior.all (e0 · x) && (nxt :: tail).head?.all (e0 x ·)) := by
        rw [list_find?_append_singleton]
        have hz0 : (nxt :: tail).head?.all (e1 z ·) = false := by
          simpa using hno_from_z nxt (List.mem_append_left _ hnxt)
        have hsub : A.find? (fun x => penPivots.preferPivot tie x a && prior.all (e1 · x) && (nxt :: tail).head?.all (e1 x ·)) =
            A.find? (fun x => penPivots.preferPivot tie x a && prior.all (e0 · x) && (nxt :: tail).head?.all (e0 x ·)) := by
          apply list_find?_congr
          intro x hxA
          have hp_eq : prior.all (e1 · x) = prior.all (e0 · x) := by
            cases hph : prior with
            | none => rfl
            | some p => exact he p (hpr p (by simp [hph])) x hxA
          have hxn : (nxt :: tail).head?.all (e1 x ·) = (nxt :: tail).head?.all (e0 x ·) := by
            simpa using he x hxA nxt hnxt
          rw [hp_eq, hxn]
        rw [hsub, hz0]
        cases A.find? (fun x => penPivots.preferPivot tie x a && prior.all (e0 · x) && (nxt :: tail).head?.all (e0 x ·)) <;> simp
      have hins_eq :
          ((nxt :: tail).head?.bind fun b' =>
            let interior := (A ++ [z]).filter (fun x => decide (a.first < x.first) && decide (x.first < b'.first))
            interior.findSome? fun x =>
              if e1 a x then (interior.find? (fun y => e1 x y && e1 y b')).map (x, ·) else none) =
          ((nxt :: tail).head?.bind fun b' =>
            let interior := A.filter (fun x => decide (a.first < x.first) && decide (x.first < b'.first))
            interior.findSome? fun x =>
              if e0 a x then (interior.find? (fun y => e0 x y && e0 y b')).map (x, ·) else none) := by
        simp only [List.head?_cons, Option.bind_some]
        have hint_eq : (A ++ [z]).filter (fun x => decide (a.first < x.first) && decide (x.first < nxt.first)) =
            A.filter (fun x => decide (a.first < x.first) && decide (x.first < nxt.first)) := by
          rw [List.filter_append]
          have hnz : ¬ (z.first < nxt.first) := by have := hz_gt nxt hnxt; omega
          simp [hnz]
        rw [hint_eq]
        set interior := A.filter (fun x => decide (a.first < x.first) && decide (x.first < nxt.first))
        have hint_sub : interior ⊆ A := fun x hx => (List.mem_filter.mp hx).1
        apply list_findSome?_congr
        intro x hx
        have hxA := hint_sub hx
        rw [he a ha x hxA]
        have hfy : interior.find? (fun y => e1 x y && e1 y nxt) =
            interior.find? (fun y => e0 x y && e0 y nxt) := by
          apply list_find?_congr
          intro y hy
          rw [he x hxA y (hint_sub hy), he y (hint_sub hy) nxt hnxt]
        rw [hfy]
      rw [hprep_eq, happ_nil1, happ_nil0, hrep_eq, hins_eq]
      cases (if prior.isNone then (a :: A).findSome? (fun x =>
          if penPivots.equalExtreme x a && (nxt :: tail).head?.all (e0 x ·) then (A.find? (e0 · x)).map (·, x) else none) else none) with
      | some _ => left; rfl
      | none =>
        cases A.find? (fun x => penPivots.preferPivot tie x a && prior.all (e0 · x) && (nxt :: tail).head?.all (e0 x ·)) with
        | some _ => left; rfl
        | none =>
          cases ((nxt :: tail).head?.bind fun b' =>
              let interior := A.filter (fun x => decide (a.first < x.first) && decide (x.first < b'.first))
              interior.findSome? fun x =>
                if e0 a x then (interior.find? (fun y => e0 x y && e0 y b')).map (x, ·) else none) with
          | some _ => left; rfl
          | none =>
            rcases ih (some a) hrest (by simpa using ha) with hrec | ⟨ys, hys, hlast⟩
            · left; rw [hrec]
            · right
              refine ⟨a :: ys, by simp [hys], ?_⟩
              cases hys_eq : ys with
              | nil => rw [hys_eq] at hlast; simp at hlast
              | cons u us =>
                rw [hys_eq] at hlast
                simpa [List.getLast?_cons_cons] using hlast

/-- 若以 `z` 为末元素的链在 `z` 处满足无逃逸条件（无更早等值可 `prepend`/`append`/`replace`），
则一步 `penRepair` 之后末元素仍为 `z`。 -/
private theorem penRepair_preserves_last_z_of_no_escape (tie : PenTiePolicy) (r : PenRule)
    (bars : List (MergedBar P)) (b : MergedBar P) {z : LocalFractal P}
    (hscan1 : scanLocalFractals (bars ++ [b]) = scanLocalFractals bars ++ [z]) :
    let A := scanLocalFractals bars
    let e1 : LocalFractal P → LocalFractal P → Bool := fun x y => decide (ValidPenPair r (bars ++ [b]) x y)
    ∀ (xs : List (LocalFractal P)) (prior : Option (LocalFractal P)) (ys : List (LocalFractal P)),
      xs ⊆ A ++ [z] →
      (hlast : xs.getLast? = some z) →
      xs.IsChain (EdgeRel e1) →
      (∀ p ∈ prior, p ∈ A ∧ EdgeRel e1 p (xs.head (by intro h; simp [h] at hlast))) →
      (xs.length = 1 →
        (∀ x ∈ A, penPivots.equalExtreme x z = true →
          (prior = none → ∀ w ∈ A, e1 w x = false) ∧
          (prior.all (e1 · x) = true → (∀ w ∈ A, e1 x w = false) ∧ penPivots.preferPivot tie x z = false)) ∧
        (prior = none → ∀ x ∈ A, penPivots.betterExtreme x z = false)) →
      (∀ p, xs.dropLast.getLast? = some p →
        ∀ x ∈ A, penPivots.equalExtreme x z = true → e1 p x = true →
          (∀ w ∈ A, e1 x w = false) ∧ penPivots.preferPivot tie x z = false) →
      penPivots.penRepair tie e1 (A ++ [z]) prior xs = some ys →
      ys.getLast? = some z := by
  intro A e1
  have hpw1 := scanLocalFractals_pairwise_first (bars ++ [b])
  rw [hscan1] at hpw1
  have hz_gt : ∀ u ∈ A, u.first < z.first := by
    intro u hu
    exact (List.pairwise_append.mp hpw1).2.2 u hu z (by simp)
  have hno_from_z : ∀ x ∈ A ++ [z], e1 z x = false :=
    fun x hx => validPenPair_not_from_max_first r (bars ++ [b]) hz_gt hx
  intro xs
  induction xs with
  | nil => intro _ _ _ hlast; simp at hlast
  | cons a rest ih =>
    intro prior ys hsub hlast hch hpr hlen1 hlen2 hrep
    cases rest with
    | nil =>
      have haz : a = z := by simpa using hlast
      subst a
      obtain ⟨h1_eq, h1_bet⟩ := hlen1 rfl
      unfold penPivots.penRepair at hrep
      dsimp only at hrep
      have hprep_iff : (if prior.isNone then (z :: (A ++ [z])).findSome? (fun x =>
          if penPivots.equalExtreme x z && ([] : List (LocalFractal P)).head?.all (e1 x ·) then
            ((A ++ [z]).find? (e1 · x)).map (·, x)
          else none) else none) =
        (if prior.isNone then (z :: (A ++ [z])).findSome? (fun x =>
          if penPivots.equalExtreme x z then ((A ++ [z]).find? (e1 · x)).map (·, x) else none) else none) := by
        split
        · apply list_findSome?_congr; intro x _; simp
        · rfl
      have happ_iff : (if ([] : List (LocalFractal P)).head?.isNone then (z :: (A ++ [z])).findSome? (fun x =>
          if penPivots.equalExtreme x z && prior.all (e1 · x) then
            ((A ++ [z]).find? (e1 x ·)).map (x, ·)
          else none) else none) =
        (z :: (A ++ [z])).findSome? (fun x =>
          if penPivots.equalExtreme x z && prior.all (e1 · x) then
            ((A ++ [z]).find? (e1 x ·)).map (x, ·)
          else none) := rfl
      have hrep_iff : (A ++ [z]).find? (fun x => penPivots.preferPivot tie x z && prior.all (e1 · x) &&
          ([] : List (LocalFractal P)).head?.all (e1 x ·)) =
        (A ++ [z]).find? (fun x => penPivots.preferPivot tie x z && prior.all (e1 · x)) :=
        list_find?_congr (fun _ _ => by simp)
      rw [hprep_iff, happ_iff, hrep_iff] at hrep
      -- Check prepend: if `some (u, v)`, then `v = z` (because no `x ∈ A` with `equalExtreme x z` has `e1 w x`)!
      cases hprep : (if prior.isNone then (z :: (A ++ [z])).findSome? (fun x =>
          if penPivots.equalExtreme x z then ((A ++ [z]).find? (e1 · x)).map (·, x) else none) else none) with
      | some uv =>
        rw [hprep] at hrep
        simp only [Option.some.injEq] at hrep
        subst ys
        have hprior_none : prior = none := by
          cases hpi : prior with
          | none => rfl
          | some _ => simp [hpi] at hprep
        simp only [hprior_none, Option.isNone_none, ↓reduceIte] at hprep
        obtain ⟨x, hx_mem, hfx⟩ := list_findSome?_eq_some_mem_r2 hprep
        by_cases hxz : x = z
        · subst x
          split at hfx
          · simp only [Option.map_eq_some_iff] at hfx
            obtain ⟨y, _, hyz⟩ := hfx
            have hvz : uv.2 = z := congrArg Prod.snd hyz.symm
            simp [hvz]
          · cases hfx
        · exfalso
          have hxA : x ∈ A := by
            simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx_mem
            rcases hx_mem with h1 | hxA | h2
            · exact absurd h1 hxz
            · exact hxA
            · exact absurd h2 hxz
          split at hfx
          · rename_i heq_xz
            simp only [Option.map_eq_some_iff] at hfx
            obtain ⟨y, hy_find, _⟩ := hfx
            obtain ⟨hy_mem, hyx⟩ := list_find?_eq_some_mem_r2 hy_find
            rcases List.mem_append.mp hy_mem with hyA | hyz
            · have := (h1_eq x hxA heq_xz).1 hprior_none y hyA
              simp [this] at hyx
            · simp only [List.mem_singleton] at hyz; subst hyz
              have := hno_from_z x (List.mem_append_left _ hxA)
              simp [this] at hyx
          · cases hfx
      | none =>
        rw [hprep] at hrep
        -- Check append: impossible!
        have happ_none : (z :: (A ++ [z])).findSome? (fun x =>
            if penPivots.equalExtreme x z && prior.all (e1 · x) then
              ((A ++ [z]).find? (e1 x ·)).map (x, ·)
            else none) = none := by
          apply list_findSome?_eq_none_iff_r2.mpr
          intro x hx_mem
          by_cases hxz : x = z
          · subst x
            have hfz : (A ++ [z]).find? (e1 z ·) = none :=
              list_find?_eq_none_iff_r2.mpr (fun w hw => hno_from_z w hw)
            rw [hfz]; simp
          · have hxA : x ∈ A := by
              simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx_mem
              rcases hx_mem with h1 | hxA | h2
              · exact absurd h1 hxz
              · exact hxA
              · exact absurd h2 hxz
            by_cases hcond : (penPivots.equalExtreme x z && prior.all (e1 · x)) = true
            · simp only [hcond, ↓reduceIte]
              obtain ⟨heq_xz, hpr_x⟩ := Bool.and_eq_true _ _ |>.mp hcond
              have hno_w := (h1_eq x hxA heq_xz).2 hpr_x |>.1
              have hfz : (A ++ [z]).find? (e1 x ·) = none := by
                apply list_find?_eq_none_iff_r2.mpr
                intro w hw
                rcases List.mem_append.mp hw with hwA | hwz
                · exact hno_w w hwA
                · simp only [List.mem_singleton] at hwz; subst w
                  -- `e1 x z = false` because `equalExtreme x z` implies `x.kind = z.kind`!
                  rw [decide_eq_false_iff_not]
                  intro hvp
                  exact hvp.1 ((equalExtreme_iff_r2 x z).mp heq_xz).1
              rw [hfz]; simp
            · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte]
        rw [happ_none] at hrep
        -- Check replace: impossible!
        have hrep_none : (A ++ [z]).find? (fun x => penPivots.preferPivot tie x z && prior.all (e1 · x)) = none := by
          apply list_find?_eq_none_iff_r2.mpr
          intro x hx_mem
          rcases List.mem_append.mp hx_mem with hxA | hxz
          · by_cases hpr_x : prior.all (e1 · x) = true
            · simp only [hpr_x, Bool.and_true]
              by_cases heq_xz : penPivots.equalExtreme x z = true
              · exact ((h1_eq x hxA heq_xz).2 hpr_x).2
              · -- Not equalExtreme, so preferPivot reduces to betterExtreme x z!
                have hnbet : penPivots.betterExtreme x z = false := by
                  cases hpi : prior with
                  | none => exact h1_bet hpi x hxA
                  | some p =>
                    obtain ⟨hpA, hpz⟩ := hpr p (by simp [hpi])
                    have hpx : ValidPenPair r (bars ++ [b]) p x := of_decide_eq_true (by simpa [hpi, e1] using hpr_x)
                    have hpz' : ValidPenPair r (bars ++ [b]) p z := of_decide_eq_true hpz
                    have hpx_le : p.first ≤ x.first := by have := hpx.2.1; omega
                    have hxz_le : x.first ≤ z.first := Nat.le_of_lt (hz_gt x hxA)
                    exact validPenPair_not_better_right_between hpz' (by rw [hscan1]; exact List.mem_append_left _ hxA)
                      hpx_le hxz_le
                simp [penPivots.preferPivot, hnbet, heq_xz]
            · simp [Bool.eq_false_iff.mpr hpr_x]
          · simp only [List.mem_singleton] at hxz; subst x
            simp [penPivots.preferPivot, penPivots.betterExtreme]
        rw [hrep_none] at hrep
        simp [penPivots.penRepair] at hrep
    | cons nxt tail =>
      -- Non-last element `a`, `rest = nxt :: tail`
      have hlast_rest : (nxt :: tail).getLast? = some z := by
        simpa using hlast
      have hch_rest : (nxt :: tail).IsChain (EdgeRel e1) := (List.isChain_cons_cons.mp hch).2
      have ha_nxt : EdgeRel e1 a nxt := (List.isChain_cons_cons.mp hch).1
      unfold penPivots.penRepair at hrep
      dsimp only at hrep
      split at hrep
      · cases Option.some.inj hrep; simpa using hlast_rest
      · exfalso
        rename_i _ _ happ_some _
        simp at happ_some
      · split at hrep
        · cases Option.some.inj hrep; simpa using hlast_rest
        · split at hrep
          · cases Option.some.inj hrep; simpa using hlast_rest
          · simp only [Option.map_eq_some_iff] at hrep
            obtain ⟨ys', hrep', rfl⟩ := hrep
            have haA : a ∈ A := by
              obtain ⟨ha_mem, hrest_sub⟩ := List.cons_subset.mp hsub
              rcases List.mem_append.mp ha_mem with haA' | haz
              · exact haA'
              · exfalso
                simp only [List.mem_singleton] at haz; subst a
                have hno := hno_from_z nxt (hrest_sub (by simp))
                simp only [EdgeRel] at ha_nxt
                simp [hno] at ha_nxt
            have hlast_ys' : ys'.getLast? = some z := by
              apply ih (some a) ys' (fun u hu => hsub (List.mem_cons_of_mem _ hu)) hlast_rest hch_rest
              · intro p hp
                simp only [Option.mem_def, Option.some.injEq] at hp
                subst hp
                exact ⟨haA, ha_nxt⟩
              · intro hlen1'
                have htail_nil : tail = [] := by simp at hlen1'; exact hlen1'
                subst htail_nil
                have hnz : nxt = z := by simpa using hlast_rest
                subst nxt
                refine ⟨?_, fun hc => by cases hc⟩
                intro x hxA hxz
                refine ⟨(fun hc => by cases hc), fun hax => ?_⟩
                have hax' : e1 a x = true := by simpa using hax
                exact hlen2 a (by simp) x hxA hxz hax'
              · intro p hp x hxA hxz hpx
                have hp' : (a :: nxt :: tail).dropLast.getLast? = some p := by
                  cases tail with
                  | nil => simp at hp
                  | cons _ _ => simpa using hp
                exact hlen2 p hp' x hxA hxz hpx
              · exact hrep'
            cases hys'_eq : ys' with
            | nil => rw [hys'_eq] at hlast_ys'; simp at hlast_ys'
            | cons u us =>
              rw [hys'_eq] at hlast_ys'
              simpa [List.getLast?_cons_cons] using hlast_ys'

/-! ## 第六层：左桥接引理、栈簇完备性与左影不变量（私有） -/

private theorem validPenPair_bridge_left {policy : InitIncludePolicy} {raw : List (Bar P)}
    {r : PenRule} {bs : List (MergedBar P)} (hnorm : klineNormalize policy raw = bs)
    {u₁ u₂ v₁ v₂ : LocalFractal P}
    (hv₁ : v₁ ∈ scanLocalFractals bs) (hv₂ : v₂ ∈ scanLocalFractals bs)
    (huk : u₁.kind = u₂.kind) (hvk : v₁.kind = v₂.kind)
    (hueq : u₁.extreme = u₂.extreme)
    (hu2_v1 : u₂.first ≤ v₁.first) (hv_le : v₁.first ≤ v₂.first)
    (h11 : ValidPenPair r bs u₁ v₁) (h22 : ValidPenPair r bs u₂ v₂) :
    ValidPenPair r bs u₁ v₂ := by
  have h22_ord := validPenPair_extreme_order h22
  have hv_at : v₁.extremeAt ≤ v₂.extremeAt := extremeAt_le_of_first_le hnorm hv₁ hv₂ hv_le
  have hrange_v₁ : min u₂.extreme v₂.extreme ≤ v₁.middle.range.lo ∧
      v₁.middle.range.hi ≤ max u₂.extreme v₂.extreme :=
    validPenPair_middle_range h22 hv₁ hu2_v1 hv_le
  have hne22 : u₂.kind ≠ v₂.kind := h22.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [huk]; exact hne22
  · have := h11.2.1; omega
  · have := h11.2.2.1; simp only [LocalFractal.center] at *; omega
  · have := h11.2.2.2.1; omega
  · cases hk1 : u₁.kind with
    | bottom =>
      have hk2 : u₂.kind = .bottom := huk.symm.trans hk1
      have hvk2 : v₂.kind = .top := by cases h : v₂.kind <;> simp_all
      have hvk1 : v₁.kind = .top := hvk.trans hvk2
      have hlt22 : u₂.extreme < v₂.extreme := h22_ord.1 hk2
      have hv12_le : v₁.extreme ≤ v₂.extreme := by
        have h2 := hrange_v₁.2
        rw [max_eq_right hlt22.le] at h2
        simpa only [LocalFractal.extreme, hvk1] using h2
      have hm11 := h11.2.2.2.2.1
      have hm22 := h22.2.2.2.2.1
      simp only [hk1, hk2, ↓reduceIte, Bar.strictUp] at hm11 hm22 ⊢
      refine ⟨?_, ?_⟩
      · simp only [LocalFractal.extreme, hk1, hk2] at hueq
        rw [hueq]; exact hm22.1
      · simp only [LocalFractal.extreme, hvk1, hvk2] at hv12_le
        exact lt_of_lt_of_le hm11.2 hv12_le
    | top =>
      have hk2 : u₂.kind = .top := huk.symm.trans hk1
      have hvk2 : v₂.kind = .bottom := by cases h : v₂.kind <;> simp_all
      have hvk1 : v₁.kind = .bottom := hvk.trans hvk2
      have hlt22 : v₂.extreme < u₂.extreme := h22_ord.2 hk2
      have hv21_le : v₂.extreme ≤ v₁.extreme := by
        have h1 := hrange_v₁.1
        rw [min_eq_right hlt22.le] at h1
        simpa only [LocalFractal.extreme, hvk1] using h1
      have hm11 := h11.2.2.2.2.1
      have hm22 := h22.2.2.2.2.1
      simp only [hk1, hk2, reduceCtorEq, ↓reduceIte, Bar.strictUp] at hm11 hm22 ⊢
      refine ⟨?_, ?_⟩
      · simp only [LocalFractal.extreme, hvk1, hvk2] at hv21_le
        exact lt_of_le_of_lt hv21_le hm11.1
      · simp only [LocalFractal.extreme, hk1, hk2] at hueq
        rw [hueq]; exact hm22.2
  · intro hdisj
    have hd11 := h11.2.2.2.2.2.1 hdisj
    have hd22 := h22.2.2.2.2.2.1 hdisj
    cases hk1 : u₁.kind with
    | bottom =>
      have hk2 : u₂.kind = .bottom := huk.symm.trans hk1
      have hvk2 : v₂.kind = .top := by cases h : v₂.kind <;> simp_all
      have hvk1 : v₁.kind = .top := hvk.trans hvk2
      have hlt22 : u₂.extreme < v₂.extreme := h22_ord.1 hk2
      have hv12_le : v₁.extreme ≤ v₂.extreme := by
        have h2 := hrange_v₁.2
        rw [max_eq_right hlt22.le] at h2
        simpa only [LocalFractal.extreme, hvk1] using h2
      simp only [hk1, hk2, ↓reduceIte, Bar.strictUp] at hd11 hd22 ⊢
      refine ⟨?_, ?_⟩
      · rw [localFractal_range_lo_of_bottom hk1, hueq, ← localFractal_range_lo_of_bottom hk2]
        exact hd22.1
      · rw [localFractal_range_hi_of_top hvk2]
        rw [localFractal_range_hi_of_top hvk1] at hd11
        exact lt_of_lt_of_le hd11.2 hv12_le
    | top =>
      have hk2 : u₂.kind = .top := huk.symm.trans hk1
      have hvk2 : v₂.kind = .bottom := by cases h : v₂.kind <;> simp_all
      have hvk1 : v₁.kind = .bottom := hvk.trans hvk2
      have hlt22 : v₂.extreme < u₂.extreme := h22_ord.2 hk2
      have hv21_le : v₂.extreme ≤ v₁.extreme := by
        have h1 := hrange_v₁.1
        rw [min_eq_right hlt22.le] at h1
        simpa only [LocalFractal.extreme, hvk1] using h1
      simp only [hk1, hk2, reduceCtorEq, ↓reduceIte, Bar.strictUp] at hd11 hd22 ⊢
      refine ⟨?_, ?_⟩
      · rw [localFractal_range_lo_of_bottom hvk2]
        rw [localFractal_range_lo_of_bottom hvk1] at hd11
        exact lt_of_le_of_lt hv21_le hd11.1
      · rw [localFractal_range_hi_of_top hk1, hueq, ← localFractal_range_hi_of_top hk2]
        exact hd22.2
  · rw [List.all_eq_true]
    intro k hk
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
    have hj_lt : j < v₂.center - u₁.center + 1 := by
      have := List.length_take_le (v₂.center - u₁.center + 1) (bs.drop u₁.center)
      omega
    have hj_drop : j < (bs.drop u₁.center).length := by
      have := List.length_take_le' (v₂.center - u₁.center + 1) (bs.drop u₁.center)
      omega
    have hidx_lt : u₁.center + j < bs.length := by
      rw [List.length_drop] at hj_drop; omega
    have hget1 : ((bs.drop u₁.center).take (v₂.center - u₁.center + 1))[j] = bs[u₁.center + j] := by
      rw [List.getElem_take, List.getElem_drop]
    rw [hget1]
    by_cases hge : u₂.center ≤ u₁.center + j
    · have hmem22 : bs[u₁.center + j] ∈ (bs.drop u₂.center).take (v₂.center - u₂.center + 1) := by
        have hsub_lt : (u₁.center + j - u₂.center) < v₂.center - u₂.center + 1 := by
          simp only [LocalFractal.center] at *; omega
        have hadd : u₂.center + (u₁.center + j - u₂.center) = u₁.center + j := by omega
        have hdrop_len : u₁.center + j - u₂.center < (bs.drop u₂.center).length := by
          rw [List.length_drop]; omega
        have htake_len : u₁.center + j - u₂.center < ((bs.drop u₂.center).take (v₂.center - u₂.center + 1)).length := by
          rw [List.length_take]; omega
        have hget22 : ((bs.drop u₂.center).take (v₂.center - u₂.center + 1))[u₁.center + j - u₂.center] = bs[u₁.center + j] := by
          rw [List.getElem_take, List.getElem_drop]; congr 1
        rw [← hget22]
        exact List.getElem_mem htake_len
      have hall22 := List.all_eq_true.mp h22.2.2.2.2.2.2 bs[u₁.center + j] hmem22
      simpa only [hueq] using hall22
    · have hj_le_v1 : j < v₁.center - u₁.center + 1 := by
        simp only [LocalFractal.center] at *; omega
      have htake_len : j < ((bs.drop u₁.center).take (v₁.center - u₁.center + 1)).length := by
        rw [List.length_take]; omega
      have hget11 : ((bs.drop u₁.center).take (v₁.center - u₁.center + 1))[j] = bs[u₁.center + j] := by
        rw [List.getElem_take, List.getElem_drop]
      have hmem11 : bs[u₁.center + j] ∈ (bs.drop u₁.center).take (v₁.center - u₁.center + 1) := by
        rw [← hget11]; exact List.getElem_mem htake_len
      have hall11 := List.all_eq_true.mp h11.2.2.2.2.2.2 bs[u₁.center + j] hmem11
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hall11 ⊢
      have hmin_le : min u₁.extreme v₂.extreme ≤ min u₁.extreme v₁.extreme := by
        rw [hueq]
        cases hk2 : u₂.kind with
        | bottom =>
          have hvk2 : v₂.kind = .top := by cases h : v₂.kind <;> simp_all
          have hvk1 : v₁.kind = .top := hvk.trans hvk2
          have hlt22 : u₂.extreme < v₂.extreme := h22_ord.1 hk2
          have hlt11 : u₁.extreme < v₁.extreme := (validPenPair_extreme_order h11).1 (huk.trans hk2)
          rw [hueq] at hlt11
          rw [min_eq_left hlt22.le, min_eq_left hlt11.le]
        | top =>
          have hvk2 : v₂.kind = .bottom := by cases h : v₂.kind <;> simp_all
          have hvk1 : v₁.kind = .bottom := hvk.trans hvk2
          have hlt22 : v₂.extreme < u₂.extreme := h22_ord.2 hk2
          have hlt11 : v₁.extreme < u₁.extreme := (validPenPair_extreme_order h11).2 (huk.trans hk2)
          rw [hueq] at hlt11
          have hv21_le : v₂.extreme ≤ v₁.extreme := by
            have h1 := hrange_v₁.1
            rw [min_eq_right hlt22.le] at h1
            simpa only [LocalFractal.extreme, hvk1] using h1
          rw [min_eq_right hlt22.le, min_eq_right hlt11.le]
          exact hv21_le
      have hmax_le : max u₁.extreme v₁.extreme ≤ max u₁.extreme v₂.extreme := by
        rw [hueq]
        cases hk2 : u₂.kind with
        | bottom =>
          have hvk2 : v₂.kind = .top := by cases h : v₂.kind <;> simp_all
          have hvk1 : v₁.kind = .top := hvk.trans hvk2
          have hlt22 : u₂.extreme < v₂.extreme := h22_ord.1 hk2
          have hlt11 : u₁.extreme < v₁.extreme := (validPenPair_extreme_order h11).1 (huk.trans hk2)
          rw [hueq] at hlt11
          have hv12_le : v₁.extreme ≤ v₂.extreme := by
            have h2 := hrange_v₁.2
            rw [max_eq_right hlt22.le] at h2
            simpa only [LocalFractal.extreme, hvk1] using h2
          rw [max_eq_right hlt11.le, max_eq_right hlt22.le]
          exact hv12_le
        | top =>
          have hvk2 : v₂.kind = .bottom := by cases h : v₂.kind <;> simp_all
          have hvk1 : v₁.kind = .bottom := hvk.trans hvk2
          have hlt22 : v₂.extreme < u₂.extreme := h22_ord.2 hk2
          have hlt11 : v₁.extreme < u₁.extreme := (validPenPair_extreme_order h11).2 (huk.trans hk2)
          rw [hueq] at hlt11
          rw [max_eq_left hlt11.le, max_eq_left hlt22.le]
      exact ⟨le_trans hmin_le hall11.1, le_trans hall11.2 hmax_le⟩

/-- 栈内簇成员前缀路径与下方簇列一一对应。 -/
private def PathInClusters : List (LocalFractal P) → List (PenPivotCluster P) → Prop
  | [], [] => True
  | p :: ps, d :: ds => (∃ dm ∈ d.first :: d.laterRev, dm.1 = p) ∧ PathInClusters ps ds
  | _, _ => False

private def StackPathMem : List (PenPivotCluster P) → Prop
  | [] => True
  | c :: rest => (∀ m ∈ c.first :: c.laterRev, PathInClusters m.2 rest) ∧ StackPathMem rest

private theorem linkPivot_pathInClusters (edge : LocalFractal P → LocalFractal P → Bool)
    (rest : List (PenPivotCluster P)) (x : LocalFractal P) (m : LocalFractal P × List (LocalFractal P))
    (hpm : StackPathMem rest)
    (hlink : penPivots.linkPivot edge rest.head? x = some m) :
    PathInClusters m.2 rest := by
  obtain ⟨_, hnone, hsome⟩ := linkPivot_some_info hlink
  cases rest with
  | nil => rw [hnone rfl]; trivial
  | cons d ds =>
    obtain ⟨dm, hdm, hpref, _⟩ := hsome d rfl
    rw [hpref]
    exact ⟨⟨dm, hdm, rfl⟩, hpm.1 dm hdm⟩

private theorem rewindPivots_preserves_pathMem (edge : LocalFractal P → LocalFractal P → Bool)
    (x : LocalFractal P) (st ys : List (PenPivotCluster P))
    (hpm : StackPathMem st)
    (hrew : penPivots.rewindPivots edge x st = some ys) :
    StackPathMem ys := by
  cases st with
  | nil => simp [penPivots.rewindPivots] at hrew
  | cons p rest =>
    unfold penPivots.rewindPivots at hrew
    split at hrew
    · cases hlink : penPivots.linkPivot edge rest.head? x with
      | some m =>
        rw [hlink] at hrew
        cases Option.some.inj hrew
        refine ⟨?_, hpm.2⟩
        intro m' hm'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
        subst m'
        exact linkPivot_pathInClusters edge rest x m hpm.2 hlink
      | none =>
        rw [hlink] at hrew
        cases rest with
        | nil => cases hrew
        | cons q earlier =>
          exact rewindPivots_preserves_pathMem edge x earlier ys hpm.2.2 hrew
    · cases hrew
termination_by st.length

private theorem stepPivots_preserves_pathMem (edge : LocalFractal P → LocalFractal P → Bool)
    (st : List (PenPivotCluster P)) (x : LocalFractal P)
    (hpm : StackPathMem st) :
    StackPathMem (penPivots.stepPivots edge st x) := by
  cases st with
  | nil =>
    simp only [penPivots.stepPivots]
    refine ⟨?_, trivial⟩
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst hm; trivial
  | cons a rest =>
    simp only [penPivots.stepPivots]
    split
    · cases hlink : penPivots.linkPivot edge rest.head? x with
      | none => exact hpm
      | some m =>
        refine ⟨?_, hpm.2⟩
        intro m' hm'
        simp only [List.mem_cons] at hm'
        rcases hm' with h1 | h2 | hm_lat
        · subst m'; exact hpm.1 a.first (by simp)
        · subst m'; exact linkPivot_pathInClusters edge rest x m hpm.2 hlink
        · exact hpm.1 m' (by simp [hm_lat])
    · split
      · cases hrew : penPivots.rewindPivots edge x (a :: rest) with
        | none => exact hpm
        | some ys => exact rewindPivots_preserves_pathMem edge x (a :: rest) ys hpm hrew
      · cases hlink : penPivots.linkPivot edge (some a) x with
        | some m =>
          refine ⟨?_, hpm⟩
          intro m' hm'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
          subst m'
          exact linkPivot_pathInClusters edge (a :: rest) x m hpm hlink
        | none =>
          cases hrew : penPivots.rewindPivots edge x rest with
          | none => exact hpm
          | some ys => exact rewindPivots_preserves_pathMem edge x rest ys hpm.2 hrew

private theorem foldl_stepPivots_pathMem (edge : LocalFractal P → LocalFractal P → Bool)
    (xs : List (LocalFractal P)) (st : List (PenPivotCluster P)) (hpm : StackPathMem st) :
    StackPathMem (xs.foldl (penPivots.stepPivots edge) st) := by
  induction xs generalizing st with
  | nil => exact hpm
  | cons x xs ih => exact ih _ (stepPivots_preserves_pathMem edge st x hpm)

/-- 簇内等值前驱完备性：每个簇包含所有满足前驱连边且时间不晚于簇内成员（顶簇无时间上限）的同极值已见分型。 -/
private def ClusterCompleteBelow (edge : LocalFractal P → LocalFractal P → Bool)
    (seen : List (LocalFractal P)) (c : PenPivotCluster P) (below : List (PenPivotCluster P))
    (isTop : Bool) : Prop :=
  ∀ y ∈ seen, penPivots.equalExtreme y c.first.1 = true →
    (isTop = true ∨ ∃ m ∈ c.first :: c.laterRev, y.first ≤ m.1.first) →
    (match below with
      | [] => True
      | prev :: _ => ∃ u ∈ prev.first :: prev.laterRev, edge u.1 y = true) →
    ∃ m' ∈ c.first :: c.laterRev, m'.1 = y

private def StackClusterComplete (edge : LocalFractal P → LocalFractal P → Bool)
    (seen : List (LocalFractal P)) (st : List (PenPivotCluster P)) : Prop :=
  (∀ c below, st = c :: below → ClusterCompleteBelow edge seen c below true) ∧
  (∀ above c below, st = above ++ c :: below → ClusterCompleteBelow edge seen c below false)

private theorem stepPivots_preserves_clusterComplete (r : PenRule) (bars : List (MergedBar P))
    (k0 : FractalKind) (seen : List (LocalFractal P)) (st : List (PenPivotCluster P))
    (w : LocalFractal P)
    (hw_scan : w ∈ scanLocalFractals bars)
    (hpol : Chan.Proofs.PenInvariantsPolarity.StackPolInv k0 st)
    (htime : StackTimeOrdR2 st)
    (hmem : ∀ c ∈ st, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ scanLocalFractals bars ∧ m.1.first < w.first)
    (hbest : ∀ x ∈ seen, x.kind = k0 → HasPeakGe x st)
    (hnb : ∀ z : LocalFractal P, StackNoBypass (fun a b => decide (ValidPenPair r bars a b)) z seen st)
    (hcc : StackClusterComplete (fun a b => decide (ValidPenPair r bars a b)) seen st) :
    StackClusterComplete (fun a b => decide (ValidPenPair r bars a b)) (seen ++ [w])
      (penPivots.stepPivots (fun a b => decide (ValidPenPair r bars a b)) st w) := by
  set edge : LocalFractal P → LocalFractal P → Bool := fun a b => decide (ValidPenPair r bars a b)
  -- Helper: existing suffixes inside `st` keep `ClusterCompleteBelow ... false` when `seen` grows by `w`
  have hkeep_false : ∀ above c below, st = above ++ c :: below →
      ClusterCompleteBelow edge (seen ++ [w]) c below false := by
    intro above c below hst y hy hy_eq hbound hprev
    rcases List.mem_append.mp hy with hy_s | hy_w
    · exact hcc.2 above c below hst y hy_s hy_eq hbound hprev
    · simp only [List.mem_singleton] at hy_w; subst y
      rcases hbound with hfalse | ⟨m, hm, hle⟩
      · cases hfalse
      · have hlt := (hmem c (by rw [hst]; simp) m hm).2
        omega
  -- Helper: new cluster `⟨m_w, []⟩ :: rest'` produced by `rewindPivots`
  have hrew_new : ∀ (pref_st sub_st ys : List (PenPivotCluster P)),
      st = pref_st ++ sub_st →
      (∀ T ∈ pref_st, T.first.1.kind ≠ w.kind) →
      Chan.Proofs.PenInvariantsPolarity.StackPolInv k0 sub_st →
      StackTimeOrdR2 sub_st →
      (∀ h : sub_st ≠ [], (sub_st.head h).first.1.kind = w.kind) →
      penPivots.rewindPivots edge w sub_st = some ys →
      StackClusterComplete edge (seen ++ [w]) ys := by
    intro pref_st sub_st ys hsplit hpref_ne hpol_s htime_s hhead_s hrew
    have hmem_s : ∀ c ∈ sub_st, ∀ m ∈ c.first :: c.laterRev,
        m.1 ∈ scanLocalFractals bars ∧ m.1.first < w.first :=
      fun c hc => hmem c (by rw [hsplit]; exact List.mem_append_right _ hc)
    obtain ⟨popped, rest', m_w, hsub_pop, _, hys_m, hm_w1, hpop_bet, _, _, _⟩ :=
      rewindPivots_spec r bars w hw_scan sub_st k0 ys hpol_s htime_s hmem_s hhead_s hrew
    have htop : ClusterCompleteBelow edge (seen ++ [w]) ⟨m_w, []⟩ rest' true := by
      intro y hy hy_eq _ hprev
      rcases List.mem_append.mp hy with hy_s | hy_w
      · exfalso
        rw [hm_w1] at hy_eq
        cases hrc : rest' with
        | nil =>
          have hwk_k0 : w.kind = k0 := by
            have hbot_s : (sub_st.getLast hpol_s.nonempty).first.1.kind = k0 := hpol_s.bottom_kind
            have hys_sing : penPivots.rewindPivots edge w sub_st = some [⟨m_w, []⟩] := by
              rw [hrew, hys_m, hrc]
            have hlast_w := rewindPivots_singleton_last_kind edge w sub_st hpol_s.alt hhead_s m_w hys_sing hpol_s.nonempty
            exact hlast_w.symm.trans hbot_s
          have hyk : y.kind = w.kind := ((equalExtreme_iff_r2 y w).mp hy_eq).1
          obtain ⟨T, hT_st, hTk, hTnb⟩ := hbest y hy_s (hyk.trans hwk_k0)
          rw [hsplit, List.mem_append] at hT_st
          rcases hT_st with hT_pref | hT_sub
          · exact absurd (hTk.trans hyk) (hpref_ne T hT_pref)
          · rw [hsub_pop, hrc, List.append_nil] at hT_sub
            have hwt := hpop_bet T hT_sub (hTk.trans hyk)
            have hyt := betterExtreme_of_eq_left hy_eq hwt
            simp [hTnb] at hyt
        | cons prev below =>
          rw [hrc] at hprev
          obtain ⟨u, hu_prev, huy⟩ := hprev
          have hst_split : st = (pref_st ++ popped) ++ prev :: below := by
            rw [hsplit, hsub_pop, hrc, List.append_assoc]
          obtain ⟨T, hT_ab, hTk, hTnb⟩ := hnb w (pref_st ++ popped) prev below hst_split ⟨u, hu_prev, y, hy_s, hy_eq, huy⟩
          rw [List.mem_append] at hT_ab
          rcases hT_ab with hT_pref | hT_pop
          · exact hpref_ne T hT_pref hTk
          · have hwt := hpop_bet T hT_pop hTk
            simp [hTnb] at hwt
      · simp only [List.mem_singleton] at hy_w; subst y
        exact ⟨m_w, by simp, hm_w1⟩
    constructor
    · intro c below hys_eq
      rw [hys_m] at hys_eq
      obtain ⟨rfl, rfl⟩ := List.cons.inj hys_eq
      exact htop
    · intro above c below hys_eq
      cases above with
      | nil =>
        simp only [List.nil_append] at hys_eq
        rw [hys_m] at hys_eq
        obtain ⟨rfl, rfl⟩ := List.cons.inj hys_eq
        intro y hy hy_eq _ hprev
        exact htop y hy hy_eq (Or.inl rfl) hprev
      | cons hd tl =>
        rw [hys_m] at hys_eq
        have htl : rest' = tl ++ c :: below := (List.cons.inj hys_eq).2
        have hst_split : st = (pref_st ++ popped ++ tl) ++ c :: below := by
          rw [hsplit, hsub_pop, htl, List.append_assoc, List.append_assoc]
        exact hkeep_false (pref_st ++ popped ++ tl) c below hst_split
  -- Split `st`
  cases hst : st with
  | nil => exact absurd hst hpol.nonempty
  | cons a rest =>
    rw [hst] at hpol htime hmem hbest hnb hcc hkeep_false hrew_new
    simp only [penPivots.stepPivots]
    split
    · rename_i heq_wa
      cases hlink : penPivots.linkPivot edge rest.head? w with
      | none =>
        constructor
        · intro c below hce
          obtain ⟨rfl, rfl⟩ := List.cons.inj hce
          intro y hy hy_eq _ hprev
          rcases List.mem_append.mp hy with hy_s | hy_w
          · exact hcc.1 a rest rfl y hy_s hy_eq (Or.inl rfl) hprev
          · simp only [List.mem_singleton] at hy_w; subst y
            exfalso
            cases hrc : rest with
            | nil =>
              rw [hrc] at hlink; simp [penPivots.linkPivot] at hlink
            | cons prev below' =>
              rw [hrc] at hprev hlink
              obtain ⟨u, hu, huw⟩ := hprev
              obtain ⟨m, hm⟩ := linkPivot_some_of_mem hu huw
              simp [hm] at hlink
        · intro above c below hst_eq
          exact hkeep_false above c below hst_eq
      | some m_w =>
        have hm_w1 := (linkPivot_some_info hlink).1
        have htop_new : ClusterCompleteBelow edge (seen ++ [w]) { a with laterRev := m_w :: a.laterRev } rest true := by
          intro y hy hy_eq _ hprev
          rcases List.mem_append.mp hy with hy_s | hy_w
          · obtain ⟨m', hm', hm1⟩ := hcc.1 a rest rfl y hy_s hy_eq (Or.inl rfl) hprev
            refine ⟨m', ?_, hm1⟩
            simp only [List.mem_cons] at hm' ⊢
            rcases hm' with rfl | hm_lat
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hm_lat)
          · simp only [List.mem_singleton] at hy_w; subst y
            exact ⟨m_w, by simp, hm_w1⟩
        constructor
        · intro c below hce
          obtain ⟨rfl, rfl⟩ := List.cons.inj hce
          exact htop_new
        · intro above c below hst_eq
          cases above with
          | nil =>
            simp only [List.nil_append] at hst_eq
            obtain ⟨rfl, rfl⟩ := List.cons.inj hst_eq
            intro y hy hy_eq _ hprev
            exact htop_new y hy hy_eq (Or.inl rfl) hprev
          | cons hd tl =>
            have htl : rest = tl ++ c :: below := (List.cons.inj hst_eq).2
            exact hkeep_false (a :: tl) c below (by simp [htl])
    · rename_i hneq_wa
      split
      · rename_i hwk_a
        cases hrew : penPivots.rewindPivots edge w (a :: rest) with
        | none =>
          simp only [Option.getD_none]
          constructor
          · intro c below hce
            obtain ⟨rfl, rfl⟩ := List.cons.inj hce
            intro y hy hy_eq _ hprev
            rcases List.mem_append.mp hy with hy_s | hy_w
            · exact hcc.1 a rest rfl y hy_s hy_eq (Or.inl rfl) hprev
            · simp only [List.mem_singleton] at hy_w; subst y
              exact absurd hy_eq hneq_wa
          · exact hkeep_false
        | some ys =>
          simp only [Option.getD_some]
          exact hrew_new [] (a :: rest) ys (by simp) (by simp) hpol htime (fun _ => hwk_a.symm) hrew
      · rename_i hwk_ne_a
        cases hlink : penPivots.linkPivot edge (some a) w with
        | some m_w =>
          have hm_w1 := (linkPivot_some_info hlink).1
          have htop_new : ClusterCompleteBelow edge (seen ++ [w]) ⟨m_w, []⟩ (a :: rest) true := by
            intro y hy hy_eq _ hprev
            rcases List.mem_append.mp hy with hy_s | hy_w
            · exfalso
              rw [hm_w1] at hy_eq
              obtain ⟨u, hu, huy⟩ := hprev
              obtain ⟨T, hT, _, _⟩ := hnb w [] a rest rfl ⟨u, hu, y, hy_s, hy_eq, huy⟩
              simp at hT
            · simp only [List.mem_singleton] at hy_w; subst y
              exact ⟨m_w, by simp, hm_w1⟩
          constructor
          · intro c below hce
            obtain ⟨rfl, rfl⟩ := List.cons.inj hce
            exact htop_new
          · intro above c below hst_eq
            cases above with
            | nil =>
              simp only [List.nil_append] at hst_eq
              obtain ⟨rfl, rfl⟩ := List.cons.inj hst_eq
              intro y hy hy_eq _ hprev
              exact htop_new y hy hy_eq (Or.inl rfl) hprev
            | cons hd tl =>
              have htl : a :: rest = tl ++ c :: below := (List.cons.inj hst_eq).2
              exact hkeep_false tl c below htl
        | none =>
          cases hrew : penPivots.rewindPivots edge w rest with
          | none =>
            simp only [Option.getD_none]
            constructor
            · intro c below hce
              obtain ⟨rfl, rfl⟩ := List.cons.inj hce
              intro y hy hy_eq _ hprev
              rcases List.mem_append.mp hy with hy_s | hy_w
              · exact hcc.1 a rest rfl y hy_s hy_eq (Or.inl rfl) hprev
              · simp only [List.mem_singleton] at hy_w; subst y
                exact absurd hy_eq hneq_wa
            · exact hkeep_false
          | some ys =>
            simp only [Option.getD_some]
            cases rest with
            | nil => simp [penPivots.rewindPivots] at hrew
            | cons d ds =>
              have had : a.first.1.kind ≠ d.first.1.kind := (List.isChain_cons_cons.mp hpol.alt).1
              have hdw : d.first.1.kind = w.kind := by
                cases ha1 : a.first.1.kind <;> cases hd1 : d.first.1.kind <;>
                  cases hw1 : w.kind <;> simp_all
              have hpol_r : Chan.Proofs.PenInvariantsPolarity.StackPolInv k0 (d :: ds) := {
                nonempty := by simp
                cluster_eq := fun c hc => hpol.cluster_eq c (by simp [hc])
                alt := (List.isChain_cons_cons.mp hpol.alt).2
                bottom_kind := by simpa using hpol.bottom_kind
              }
              exact hrew_new [a] (d :: ds) ys (by simp)
                (by intro T hT; simp only [List.mem_singleton] at hT; subst T; exact fun h => hwk_ne_a h.symm)
                hpol_r htime.2 (fun _ => hdw) hrew

private theorem foldl_stepPivots_clusterComplete_aux (r : PenRule) (bars : List (MergedBar P))
    (k0 : FractalKind) :
    ∀ (rest seen : List (LocalFractal P)) (st : List (PenPivotCluster P)),
      rest ⊆ scanLocalFractals bars →
      rest.Pairwise (fun a b => a.first < b.first) →
      (∀ u ∈ seen, ∀ v ∈ rest, u.first < v.first) →
      Chan.Proofs.PenInvariantsPolarity.StackPolInv k0 st →
      StackTimeOrdR2 st →
      (∀ c ∈ st, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ seen ∧ m.1 ∈ scanLocalFractals bars) →
      (∀ x ∈ seen, x.kind = k0 → HasPeakGe x st) →
      (∀ z : LocalFractal P, StackNoBypass (fun a b => decide (ValidPenPair r bars a b)) z seen st) →
      StackClusterComplete (fun a b => decide (ValidPenPair r bars a b)) seen st →
      let st' := rest.foldl (penPivots.stepPivots (fun a b => decide (ValidPenPair r bars a b))) st
      StackClusterComplete (fun a b => decide (ValidPenPair r bars a b)) (seen ++ rest) st' := by
  intro rest
  induction rest with
  | nil =>
    intro seen st _ _ _ _ _ _ _ _ hcc
    rw [List.append_nil]
    exact hcc
  | cons w ws ih =>
    intro seen st hsub hpw hord hpol htime hmem hbest hnb hcc
    obtain ⟨hw_scan, hws_sub⟩ := List.cons_subset.mp hsub
    obtain ⟨hw_lt, hws_pw⟩ := List.pairwise_cons.mp hpw
    set edge : LocalFractal P → LocalFractal P → Bool := fun a b => decide (ValidPenPair r bars a b)
    have hseen_lt : ∀ u ∈ seen, u.first < w.first := fun u hu => hord u hu w (by simp)
    have hmem_w : ∀ c ∈ st, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ scanLocalFractals bars ∧ m.1.first < w.first :=
      fun c hc m hm => ⟨(hmem c hc m hm).2, hseen_lt m.1 (hmem c hc m hm).1⟩
    obtain ⟨hpol', _⟩ := Chan.Proofs.PenInvariantsPolarity.inv_p2_stack_bottom_monotone_replace edge k0 st w hpol
    have htime' : StackTimeOrdR2 (penPivots.stepPivots edge st w) :=
      stepPivots_preserves_time_ord rfl hpol htime hmem_w hw_scan
    have hmem' : ∀ c ∈ penPivots.stepPivots edge st w, ∀ m ∈ c.first :: c.laterRev,
        m.1 ∈ seen ++ [w] ∧ m.1 ∈ scanLocalFractals bars :=
      fun c hc m hm =>
        ⟨stepPivots_preserves_mem (S := seen ++ [w]) edge st w (by simp)
          (fun c hc m hm => List.mem_append_left _ (hmem c hc m hm).1) c hc m hm,
         stepPivots_preserves_mem (S := scanLocalFractals bars) edge st w hw_scan
          (fun c hc m hm => (hmem c hc m hm).2) c hc m hm⟩
    have hbest' : ∀ x ∈ seen ++ [w], x.kind = k0 → HasPeakGe x (penPivots.stepPivots edge st w) := by
      intro x hx hxk
      rcases List.mem_append.mp hx with hx_s | hx_w
      · exact stepPivots_preserves_hasPeakGe_all r bars x w hw_scan hpol htime hmem_w hxk (hbest x hx_s hxk)
      · simp only [List.mem_singleton] at hx_w; cases hx_w
        have hpol_w : Chan.Proofs.PenInvariantsPolarity.StackPolInv w.kind st := hxk ▸ hpol
        exact stepPivots_hasPeakGe_self r bars w hw_scan hpol_w htime hmem_w
    have hnb' : ∀ z : LocalFractal P, StackNoBypass edge z (seen ++ [w]) (penPivots.stepPivots edge st w) :=
      fun z => stepPivots_preserves_noBypass r bars z w hw_scan hpol htime
        (fun c hc m hm => (hmem c hc m hm).1) hmem_w hseen_lt (hnb z)
    have hcc' : StackClusterComplete edge (seen ++ [w]) (penPivots.stepPivots edge st w) :=
      stepPivots_preserves_clusterComplete r bars k0 seen st w hw_scan hpol htime hmem_w hbest hnb hcc
    have hord' : ∀ u ∈ seen ++ [w], ∀ v ∈ ws, u.first < v.first := by
      intro u hu v hv
      rcases List.mem_append.mp hu with hu_s | hu_w
      · exact hord u hu_s v (by simp [hv])
      · simp only [List.mem_singleton] at hu_w; subst hu_w; exact hw_lt v hv
    have hres := ih (seen ++ [w]) (penPivots.stepPivots edge st w) hws_sub hws_pw hord' hpol' htime' hmem' hbest' hnb' hcc'
    have happ : seen ++ [w] ++ ws = seen ++ w :: ws := by simp [List.append_assoc]
    rw [happ] at hres
    exact hres

private theorem foldl_stepPivots_clusterComplete (r : PenRule) (bars : List (MergedBar P))
    {f0 : LocalFractal P} {fs : List (LocalFractal P)}
    (hscan : scanLocalFractals bars = f0 :: fs) :
    let edge : LocalFractal P → LocalFractal P → Bool := fun a b => decide (ValidPenPair r bars a b)
    let st := (scanLocalFractals bars).foldl (penPivots.stepPivots edge) []
    StackPathMem st ∧ StackClusterComplete edge (scanLocalFractals bars) st := by
  intro edge st
  constructor
  · exact foldl_stepPivots_pathMem edge (scanLocalFractals bars) [] trivial
  · have hpw := scanLocalFractals_pairwise_first bars
    rw [hscan] at hpw
    obtain ⟨hf0_lt, hfs_pw⟩ := List.pairwise_cons.mp hpw
    have hpol0 : Chan.Proofs.PenInvariantsPolarity.StackPolInv f0.kind [⟨(f0, []), []⟩] := {
      nonempty := by simp
      cluster_eq := by
        intro c hc m hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        subst hm; simp [penPivots.equalExtreme]
      alt := List.isChain_singleton _
      bottom_kind := by simp
    }
    have htime0 : StackTimeOrdR2 [⟨(f0, []), []⟩] := ⟨by simp, trivial⟩
    have hbest0 : ∀ x ∈ [f0], x.kind = f0.kind → HasPeakGe x [⟨(f0, []), []⟩] := by
      intro x hx _
      simp only [List.mem_singleton] at hx; cases hx
      exact ⟨⟨(f0, []), []⟩, by simp, rfl, by simp [penPivots.betterExtreme]⟩
    have hnb0 : ∀ z : LocalFractal P, StackNoBypass edge z [f0] [⟨(f0, []), []⟩] := by
      intro z above c below hst ⟨m, hm_c, x, hx_mem, _, hmx⟩
      simp only [List.mem_singleton] at hx_mem; subst x
      have hm1 : m.1 = f0 := by
        cases above with
        | nil =>
          simp only [List.nil_append] at hst
          have hc := (List.cons.inj hst).1; subst c
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_c; subst m; rfl
        | cons _ tl =>
          simp only [List.cons_append] at hst
          have hnil := (List.cons.inj hst).2
          exact absurd hnil.symm (List.append_ne_nil_of_right_ne_nil tl (List.cons_ne_nil _ _))
      rw [hm1] at hmx
      have hvp : ValidPenPair r bars f0 f0 := of_decide_eq_true hmx
      exact absurd rfl hvp.1
    have hcc0 : StackClusterComplete edge [f0] [⟨(f0, []), []⟩] := by
      constructor
      · intro c below hce
        obtain ⟨rfl, rfl⟩ := List.cons.inj hce
        intro y hy _ _ _
        simp only [List.mem_singleton] at hy; subst y
        exact ⟨(f0, []), by simp, rfl⟩
      · intro above c below hst
        cases above with
        | nil =>
          simp only [List.nil_append] at hst
          obtain ⟨rfl, rfl⟩ := List.cons.inj hst
          intro y hy _ _ _
          simp only [List.mem_singleton] at hy; subst y
          exact ⟨(f0, []), by simp, rfl⟩
        | cons _ tl =>
          simp only [List.cons_append] at hst
          have hnil := (List.cons.inj hst).2
          exact absurd hnil.symm (List.append_ne_nil_of_right_ne_nil tl (List.cons_ne_nil _ _))
    have hres := foldl_stepPivots_clusterComplete_aux r bars f0.kind fs [f0] [⟨(f0, []), []⟩]
      (fun u hu => by rw [hscan]; exact List.mem_cons_of_mem _ hu)
      hfs_pw
      (fun u hu v hv => by simp only [List.mem_singleton] at hu; subst hu; exact hf0_lt v hv)
      hpol0 htime0
      (by
        intro c hc m hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
        exact ⟨by simp, by rw [hscan]; simp⟩)
      hbest0 hnb0 hcc0
    have hst_eq : st = fs.foldl (penPivots.stepPivots edge) [⟨(f0, []), []⟩] := by
      simp [st, hscan, penPivots.stepPivots]
    rw [hst_eq, hscan]
    exact hres

/-- 左影可达谓词：沿链逐节允许向左替换同极值前驱，刻画 `preferEarlier` 链的可达左影集合。 -/
private def ReachShadow (A : List (LocalFractal P)) (e : LocalFractal P → LocalFractal P → Bool)
    (src : LocalFractal P → Prop) : List (LocalFractal P) → LocalFractal P → Prop
  | [], y => src y
  | a :: rest, y =>
      ReachShadow A e (fun v => v ∈ A ∧ penPivots.equalExtreme v a = true ∧ v.first ≤ a.first ∧
        ∃ u, src u ∧ e u v = true) rest y

private def InLeftShadow (A : List (LocalFractal P)) (e : LocalFractal P → LocalFractal P → Bool) :
    List (LocalFractal P) → LocalFractal P → Prop
  | [] => fun _ => False
  | a :: rest => ReachShadow A e (fun v => v ∈ A ∧ penPivots.equalExtreme v a = true ∧ v.first ≤ a.first) rest

private theorem reachShadow_mono {A : List (LocalFractal P)} {e : LocalFractal P → LocalFractal P → Bool}
    {src₁ src₂ : LocalFractal P → Prop} (himp : ∀ u, src₁ u → src₂ u) :
    ∀ (rest : List (LocalFractal P)) (y : LocalFractal P),
      ReachShadow A e src₁ rest y → ReachShadow A e src₂ rest y := by
  intro rest
  induction rest generalizing src₁ src₂ with
  | nil => exact fun y hy => himp y hy
  | cons a rest ih =>
    intro y hy
    apply ih (src₁ := fun v => v ∈ A ∧ penPivots.equalExtreme v a = true ∧ v.first ≤ a.first ∧ ∃ u, src₁ u ∧ e u v = true)
      (src₂ := fun v => v ∈ A ∧ penPivots.equalExtreme v a = true ∧ v.first ≤ a.first ∧ ∃ u, src₂ u ∧ e u v = true)
    · intro v ⟨hv1, hv2, hv3, u, hu, huv⟩
      exact ⟨hv1, hv2, hv3, u, himp u hu, huv⟩
    · exact hy

private theorem reachShadow_append {A : List (LocalFractal P)} {e : LocalFractal P → LocalFractal P → Bool}
    (src : LocalFractal P → Prop) (l₁ l₂ : List (LocalFractal P)) (y : LocalFractal P) :
    ReachShadow A e src (l₁ ++ l₂) y ↔ ReachShadow A e (ReachShadow A e src l₁) l₂ y := by
  induction l₁ generalizing src with
  | nil => rfl
  | cons a rest ih => exact ih _

private theorem inLeftShadow_self {A : List (LocalFractal P)} {e : LocalFractal P → LocalFractal P → Bool} :
    ∀ (xs : List (LocalFractal P)) (p : LocalFractal P),
      xs ⊆ A → xs.IsChain (EdgeRel e) → xs.getLast? = some p → InLeftShadow A e xs p := by
  intro xs
  induction xs with
  | nil => intro _ _ _ h; simp at h
  | cons a rest ih =>
    intro p hsub hch hlast
    cases rest with
    | nil =>
      have hap : a = p := by simpa using hlast
      subst hap
      exact ⟨hsub (by simp), by simp [penPivots.equalExtreme], le_rfl⟩
    | cons b bs =>
      have haA : a ∈ A := hsub (by simp)
      have hab : e a b = true := (List.isChain_cons_cons.mp hch).1
      have hrest_in := ih p (fun u hu => hsub (List.mem_cons_of_mem _ hu)) (List.isChain_cons_cons.mp hch).2 (by simpa using hlast)
      -- Show `ReachShadow A e (fun v => v ∈ A ∧ equalExtreme v b ∧ v.first ≤ b.first) bs p` strengthens when we only require `v = b`?
      -- Actually, `b` itself is in the step-1 predicate starting from `a`!
      have hstep : ∀ v, (v ∈ A ∧ penPivots.equalExtreme v b = true ∧ v.first ≤ b.first ∧ ∃ u, (u ∈ A ∧ penPivots.equalExtreme u a = true ∧ u.first ≤ a.first) ∧ e u v = true) →
          v ∈ A ∧ penPivots.equalExtreme v b = true ∧ v.first ≤ b.first := fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩
      -- Wait: we want the reverse direction! Better: prove directly by generalizing `src`!
      clear hstep hrest_in
      suffices ∀ (l : List (LocalFractal P)) (src : LocalFractal P → Prop) (q : LocalFractal P),
          l ⊆ A → l.IsChain (EdgeRel e) → l.getLast? = some q →
          (∀ h : l ≠ [], src (l.head h)) →
          ReachShadow A e src (l.tail) q by
        exact this (a :: b :: bs) (fun v => v ∈ A ∧ penPivots.equalExtreme v a = true ∧ v.first ≤ a.first) p
          hsub hch hlast (fun _ => ⟨haA, by simp [penPivots.equalExtreme], le_rfl⟩)
      intro l
      induction l with
      | nil => intro _ _ _ _ h _; simp at h
      | cons x xs ihx =>
        intro src q hsub' hch' hlast' hsrc'
        cases xs with
        | nil =>
          have hxq : x = q := by simpa using hlast'
          subst hxq
          exact hsrc' (by simp)
        | cons y ys =>
          have hxy : e x y = true := (List.isChain_cons_cons.mp hch').1
          have hyA : y ∈ A := hsub' (by simp)
          exact ihx (fun v => v ∈ A ∧ penPivots.equalExtreme v y = true ∧ v.first ≤ y.first ∧ ∃ u, src u ∧ e u v = true) q
            (fun u hu => hsub' (List.mem_cons_of_mem _ hu)) (List.isChain_cons_cons.mp hch').2 (by simpa using hlast')
            (fun _ => ⟨hyA, by simp [penPivots.equalExtreme], le_rfl, x, hsrc' (by simp), hxy⟩)

/-- 沿栈内前缀路径 `ps` 对应的簇列 `cs`，`ps.reverse` 的整个左影集合完全落入顶簇 `c` 的成员集合中。 -/
private theorem inLeftShadow_reverse_mem_cluster {A : List (LocalFractal P)}
    {e : LocalFractal P → LocalFractal P → Bool}
    {st : List (PenPivotCluster P)}
    (hpol_eq : ∀ c ∈ st, ∀ m ∈ c.first :: c.laterRev, penPivots.equalExtreme m.1 c.first.1 = true)
    (hcc : StackClusterComplete e A st) :
    ∀ (above : List (PenPivotCluster P)) (c : PenPivotCluster P) (below : List (PenPivotCluster P)),
      st = above ++ c :: below →
      ∀ (p : LocalFractal P) (ps : List (LocalFractal P)),
        (∃ m ∈ c.first :: c.laterRev, m.1 = p) →
        PathInClusters ps below →
        ∀ y, InLeftShadow A e (ps.reverse ++ [p]) y →
          ∃ m' ∈ c.first :: c.laterRev, m'.1 = y := by
  intro above c below
  induction below generalizing above c with
  | nil =>
    intro hst p ps ⟨m, hm_c, hm1⟩ hpath y hy
    cases ps with
    | nil =>
      simp only [List.reverse_nil, List.nil_append, InLeftShadow, ReachShadow] at hy
      obtain ⟨hyA, hy_eq_p, hy_le⟩ := hy
      have hm_eq_c : penPivots.equalExtreme m.1 c.first.1 = true :=
        hpol_eq c (by rw [hst]; simp) m hm_c
      have hy_eq_c : penPivots.equalExtreme y c.first.1 = true := by
        rw [equalExtreme_iff_r2] at hy_eq_p hm_eq_c ⊢
        rw [hm1] at hm_eq_c
        exact ⟨hy_eq_p.1.trans hm_eq_c.1, hy_eq_p.2.trans hm_eq_c.2⟩
      exact hcc.2 above c [] hst y hyA hy_eq_c (Or.inr ⟨m, hm_c, hm1 ▸ hy_le⟩) trivial
    | cons _ _ => simp [PathInClusters] at hpath
  | cons d ds ih =>
    intro hst p ps ⟨m, hm_c, hm1⟩ hpath y hy
    cases ps with
    | nil => simp [PathInClusters] at hpath
    | cons q qs =>
      obtain ⟨hq_d, hpath_qs⟩ := hpath
      have hrev_ne : (q :: qs).reverse ≠ [] := by simp
      have hhy : y ∈ A ∧ penPivots.equalExtreme y p = true ∧ y.first ≤ p.first ∧
          ∃ u, InLeftShadow A e (q :: qs).reverse u ∧ e u y = true := by
        cases hrl : (q :: qs).reverse with
        | nil => exact absurd hrl hrev_ne
        | cons r0 rs =>
          rw [hrl, List.cons_append] at hy
          simp only [InLeftShadow] at hy ⊢
          rw [reachShadow_append] at hy
          simpa [ReachShadow] using hy
      obtain ⟨hyA, hy_eq_p, hy_le, u, hu_sh, huy⟩ := hhy
      have hst' : st = (above ++ [c]) ++ d :: ds := by rw [hst, List.append_assoc]; rfl
      have hu_sh' : InLeftShadow A e (qs.reverse ++ [q]) u := by
        simpa [List.reverse_cons] using hu_sh
      obtain ⟨um, hum_d, hum1⟩ := ih (above ++ [c]) d hst' q qs hq_d hpath_qs u hu_sh'
      have hm_eq_c : penPivots.equalExtreme m.1 c.first.1 = true :=
        hpol_eq c (by rw [hst]; simp) m hm_c
      have hy_eq_c : penPivots.equalExtreme y c.first.1 = true := by
        rw [equalExtreme_iff_r2] at hy_eq_p hm_eq_c ⊢
        rw [hm1] at hm_eq_c
        exact ⟨hy_eq_p.1.trans hm_eq_c.1, hy_eq_p.2.trans hm_eq_c.2⟩
      exact hcc.2 above c (d :: ds) hst y hyA hy_eq_c (Or.inr ⟨m, hm_c, hm1 ▸ hy_le⟩)
        ⟨um, hum_d, hum1 ▸ huy⟩

/-! ## 第六层下：左拉回引理与 `preferLater` 顶簇闭环（私有） -/

private theorem validPenPair_pullback_left {policy : InitIncludePolicy} {raw : List (Bar P)}
    {r : PenRule} {bs : List (MergedBar P)} (hnorm : klineNormalize policy raw = bs)
    {u p a x : LocalFractal P}
    (hu : u ∈ scanLocalFractals bs) (hp : p ∈ scanLocalFractals bs)
    (ha : a ∈ scanLocalFractals bs) (hx : x ∈ scanLocalFractals bs)
    (hup_le : u.first ≤ p.first)
    (hua : ValidPenPair r bs u a) (hpa : ValidPenPair r bs p a) (hpx : ValidPenPair r bs p x)
    (hxa : penPivots.equalExtreme x a = true ∨ penPivots.betterExtreme x a = true) :
    ValidPenPair r bs u x := by
  have huk_p : u.kind = p.kind := by
    have h1 := hua.1; have h2 := hpa.1
    cases hu1 : u.kind <;> cases hp1 : p.kind <;> cases ha1 : a.kind <;> simp_all
  have hxk_a : x.kind = a.kind := by
    rcases hxa with heq | hbet
    · exact ((equalExtreme_iff_r2 x a).mp heq).1
    · exact ((betterExtreme_iff_r2 x a).mp hbet).1
  by_cases hxa_le : x.first ≤ a.first
  · rcases hxa with heq | hbet
    · have hxeq : x.extreme = a.extreme := ((equalExtreme_iff_r2 x a).mp heq).2
      exact validPenPair_left_crossing hnorm hu hp huk_p hxk_a hup_le hxa_le hxeq hua hpx
    · exfalso
      have hux_le : u.first ≤ x.first := by have := hpx.2.1; omega
      have hnb := validPenPair_not_better_right_between hua hx hux_le hxa_le
      simp [hnb] at hbet
  · have hax_le : a.first ≤ x.first := by omega
    have hpa_lt : p.first ≤ a.first := by have := hpa.2.1; omega
    have hax_at : a.extremeAt ≤ x.extremeAt := extremeAt_le_of_first_le hnorm ha hx hax_le
    have hrange_p := validPenPair_middle_range hua hp hup_le hpa_lt
    have hua_ord := validPenPair_extreme_order hua
    have hpx_ord := validPenPair_extreme_order hpx
    have hua_ne : u.kind ≠ a.kind := hua.1
    have hxa_ord : (a.kind = .top → a.extreme ≤ x.extreme) ∧ (a.kind = .bottom → x.extreme ≤ a.extreme) := by
      rcases hxa with heq | hbet
      · have h2 := ((equalExtreme_iff_r2 x a).mp heq).2
        exact ⟨fun _ => le_of_eq h2.symm, fun _ => le_of_eq h2⟩
      · rw [betterExtreme_iff_r2] at hbet
        constructor
        · intro hak; simp only [hak, ↓reduceIte] at hbet; exact le_of_lt hbet.2
        · intro hak; simp only [hak, reduceCtorEq, ↓reduceIte] at hbet; exact le_of_lt hbet.2
    have hup_ord : (u.kind = .bottom → u.extreme ≤ p.extreme) ∧ (u.kind = .top → p.extreme ≤ u.extreme) := by
      constructor
      · intro huk
        have hlt := hua_ord.1 huk
        have h1 := hrange_p.1
        rw [min_eq_left hlt.le] at h1
        have hpk : p.kind = .bottom := huk_p.symm.trans huk
        simpa only [LocalFractal.extreme, hpk] using h1
      · intro huk
        have hlt := hua_ord.2 huk
        have h2 := hrange_p.2
        rw [max_eq_left hlt.le] at h2
        have hpk : p.kind = .top := huk_p.symm.trans huk
        simpa only [LocalFractal.extreme, hpk] using h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hxk_a]; exact hua.1
    · have := hua.2.1; omega
    · have := hua.2.2.1; simp only [LocalFractal.center] at *; omega
    · have := hua.2.2.2.1; omega
    · cases huk : u.kind with
      | bottom =>
        have hpk : p.kind = .bottom := huk_p.symm.trans huk
        have hak : a.kind = .top := by cases h : a.kind <;> simp_all
        have hxk : x.kind = .top := hxk_a.trans hak
        have hm_ua := hua.2.2.2.2.1
        have hm_px := hpx.2.2.2.2.1
        simp only [huk, hpk, ↓reduceIte, Bar.strictUp] at hm_ua hm_px ⊢
        have hu_le_p : u.middle.range.lo ≤ p.middle.range.lo := by
          simpa only [LocalFractal.extreme, huk, hpk] using hup_ord.1 huk
        have ha_le_x : a.middle.range.hi ≤ x.middle.range.hi := by
          simpa only [LocalFractal.extreme, hak, hxk] using hxa_ord.1 hak
        exact ⟨lt_of_le_of_lt hu_le_p hm_px.1, lt_of_lt_of_le hm_ua.2 ha_le_x⟩
      | top =>
        have hpk : p.kind = .top := huk_p.symm.trans huk
        have hak : a.kind = .bottom := by cases h : a.kind <;> simp_all
        have hxk : x.kind = .bottom := hxk_a.trans hak
        have hm_ua := hua.2.2.2.2.1
        have hm_px := hpx.2.2.2.2.1
        simp only [huk, hpk, reduceCtorEq, ↓reduceIte, Bar.strictUp] at hm_ua hm_px ⊢
        have hp_le_u : p.middle.range.hi ≤ u.middle.range.hi := by
          simpa only [LocalFractal.extreme, huk, hpk] using hup_ord.2 huk
        have hx_le_a : x.middle.range.lo ≤ a.middle.range.lo := by
          simpa only [LocalFractal.extreme, hak, hxk] using hxa_ord.2 hak
        exact ⟨lt_of_le_of_lt hx_le_a hm_ua.1, lt_of_lt_of_le hm_px.2 hp_le_u⟩
    · intro hdisj
      have hd_ua := hua.2.2.2.2.2.1 hdisj
      have hd_px := hpx.2.2.2.2.2.1 hdisj
      cases huk : u.kind with
      | bottom =>
        have hpk : p.kind = .bottom := huk_p.symm.trans huk
        have hak : a.kind = .top := by cases h : a.kind <;> simp_all
        have hxk : x.kind = .top := hxk_a.trans hak
        simp only [huk, hpk, ↓reduceIte, Bar.strictUp] at hd_ua hd_px ⊢
        have hu_le_p : u.range.lo ≤ p.range.lo := by
          rw [localFractal_range_lo_of_bottom huk, localFractal_range_lo_of_bottom hpk]
          exact hup_ord.1 huk
        have ha_le_x : a.range.hi ≤ x.range.hi := by
          rw [localFractal_range_hi_of_top hak, localFractal_range_hi_of_top hxk]
          exact hxa_ord.1 hak
        exact ⟨lt_of_le_of_lt hu_le_p hd_px.1, lt_of_lt_of_le hd_ua.2 ha_le_x⟩
      | top =>
        have hpk : p.kind = .top := huk_p.symm.trans huk
        have hak : a.kind = .bottom := by cases h : a.kind <;> simp_all
        have hxk : x.kind = .bottom := hxk_a.trans hak
        simp only [huk, hpk, reduceCtorEq, ↓reduceIte, Bar.strictUp] at hd_ua hd_px ⊢
        have hp_le_u : p.range.hi ≤ u.range.hi := by
          rw [localFractal_range_hi_of_top huk, localFractal_range_hi_of_top hpk]
          exact hup_ord.2 huk
        have hx_le_a : x.range.lo ≤ a.range.lo := by
          rw [localFractal_range_lo_of_bottom hak, localFractal_range_lo_of_bottom hxk]
          exact hxa_ord.2 hak
        exact ⟨lt_of_le_of_lt hx_le_a hd_ua.1, lt_of_lt_of_le hd_px.2 hp_le_u⟩
    · rw [List.all_eq_true]
      intro k hk
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
      have hj_lt : j < x.center - u.center + 1 := by
        have := List.length_take_le (x.center - u.center + 1) (bs.drop u.center)
        omega
      have hj_drop : j < (bs.drop u.center).length := by
        have := List.length_take_le' (x.center - u.center + 1) (bs.drop u.center)
        omega
      have hidx_lt : u.center + j < bs.length := by
        rw [List.length_drop] at hj_drop; omega
      have hget1 : ((bs.drop u.center).take (x.center - u.center + 1))[j] = bs[u.center + j] := by
        rw [List.getElem_take, List.getElem_drop]
      rw [hget1]
      by_cases hge : p.center ≤ u.center + j
      · have hmem_px : bs[u.center + j] ∈ (bs.drop p.center).take (x.center - p.center + 1) := by
          have hsub_lt : (u.center + j - p.center) < x.center - p.center + 1 := by
            simp only [LocalFractal.center] at *; omega
          have hdrop_len : u.center + j - p.center < (bs.drop p.center).length := by
            rw [List.length_drop]; omega
          have htake_len : u.center + j - p.center < ((bs.drop p.center).take (x.center - p.center + 1)).length := by
            rw [List.length_take]; omega
          have hget_px : ((bs.drop p.center).take (x.center - p.center + 1))[u.center + j - p.center] = bs[u.center + j] := by
            rw [List.getElem_take, List.getElem_drop]; congr 1; omega
          rw [← hget_px]; exact List.getElem_mem htake_len
        have hall_px := List.all_eq_true.mp hpx.2.2.2.2.2.2 bs[u.center + j] hmem_px
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hall_px ⊢
        have hmin_le : min u.extreme x.extreme ≤ min p.extreme x.extreme := by
          cases huk : u.kind with
          | bottom =>
            have hpk : p.kind = .bottom := huk_p.symm.trans huk
            have hlt_px := hpx_ord.1 hpk
            have hu_le_p := hup_ord.1 huk
            rw [min_eq_left (le_trans hu_le_p hlt_px.le), min_eq_left hlt_px.le]
            exact hu_le_p
          | top =>
            have hpk : p.kind = .top := huk_p.symm.trans huk
            have hlt_px := hpx_ord.2 hpk
            have hp_le_u := hup_ord.2 huk
            rw [min_eq_right (le_trans hlt_px.le hp_le_u), min_eq_right hlt_px.le]
        have hmax_le : max p.extreme x.extreme ≤ max u.extreme x.extreme := by
          cases huk : u.kind with
          | bottom =>
            have hpk : p.kind = .bottom := huk_p.symm.trans huk
            have hlt_px := hpx_ord.1 hpk
            have hu_le_p := hup_ord.1 huk
            rw [max_eq_right hlt_px.le, max_eq_right (le_trans hu_le_p hlt_px.le)]
          | top =>
            have hpk : p.kind = .top := huk_p.symm.trans huk
            have hlt_px := hpx_ord.2 hpk
            have hp_le_u := hup_ord.2 huk
            rw [max_eq_left hlt_px.le, max_eq_left (le_trans hlt_px.le hp_le_u)]
            exact hp_le_u
        exact ⟨le_trans hmin_le hall_px.1, le_trans hall_px.2 hmax_le⟩
      · have hj_le_a : j < a.center - u.center + 1 := by
          simp only [LocalFractal.center] at *; omega
        have htake_len : j < ((bs.drop u.center).take (a.center - u.center + 1)).length := by
          rw [List.length_take]; omega
        have hget_ua : ((bs.drop u.center).take (a.center - u.center + 1))[j] = bs[u.center + j] := by
          rw [List.getElem_take, List.getElem_drop]
        have hmem_ua : bs[u.center + j] ∈ (bs.drop u.center).take (a.center - u.center + 1) := by
          rw [← hget_ua]; exact List.getElem_mem htake_len
        have hall_ua := List.all_eq_true.mp hua.2.2.2.2.2.2 bs[u.center + j] hmem_ua
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hall_ua ⊢
        have hmin_le : min u.extreme x.extreme ≤ min u.extreme a.extreme := by
          cases huk : u.kind with
          | bottom =>
            have hak : a.kind = .top := by cases h : a.kind <;> simp_all
            have hlt_ua := hua_ord.1 huk
            have ha_le_x := hxa_ord.1 hak
            rw [min_eq_left (le_trans hlt_ua.le ha_le_x), min_eq_left hlt_ua.le]
          | top =>
            have hak : a.kind = .bottom := by cases h : a.kind <;> simp_all
            have hlt_ua := hua_ord.2 huk
            have hx_le_a := hxa_ord.2 hak
            rw [min_eq_right (le_trans hx_le_a hlt_ua.le), min_eq_right hlt_ua.le]
            exact hx_le_a
        have hmax_le : max u.extreme a.extreme ≤ max u.extreme x.extreme := by
          cases huk : u.kind with
          | bottom =>
            have hak : a.kind = .top := by cases h : a.kind <;> simp_all
            have hlt_ua := hua_ord.1 huk
            have ha_le_x := hxa_ord.1 hak
            rw [max_eq_right hlt_ua.le, max_eq_right (le_trans hlt_ua.le ha_le_x)]
            exact ha_le_x
          | top =>
            have hak : a.kind = .bottom := by cases h : a.kind <;> simp_all
            have hlt_ua := hua_ord.2 huk
            have hx_le_a := hxa_ord.2 hak
            rw [max_eq_left hlt_ua.le, max_eq_left (le_trans hx_le_a hlt_ua.le)]
        exact ⟨le_trans hmin_le hall_ua.1, le_trans hall_ua.2 hmax_le⟩

private theorem penRepair_length_le (tie : PenTiePolicy) (edge : LocalFractal P → LocalFractal P → Bool)
    (allP : List (LocalFractal P)) :
    ∀ (xs : List (LocalFractal P)) (prior : Option (LocalFractal P)) (ys : List (LocalFractal P)),
      penPivots.penRepair tie edge allP prior xs = some ys → xs.length ≤ ys.length := by
  intro xs
  induction xs with
  | nil => intro _ _ h; simp [penPivots.penRepair] at h
  | cons a rest ih =>
    intro prior ys hrep
    unfold penPivots.penRepair at hrep
    dsimp only at hrep
    split at hrep
    · cases Option.some.inj hrep; simp
    · rename_i _ _ happ _
      have hnil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons _ _ => simp at happ
      subst hnil
      cases Option.some.inj hrep; simp
    · split at hrep
      · cases Option.some.inj hrep; simp
      · split at hrep
        · cases Option.some.inj hrep; simp
        · simp only [Option.map_eq_some_iff] at hrep
          obtain ⟨ys', hrep', rfl⟩ := hrep
          have := ih (some a) ys' hrep'
          simp; omega

private theorem pathInClusters_length :
    ∀ (ps : List (LocalFractal P)) (cs : List (PenPivotCluster P)),
      PathInClusters ps cs → ps.length = cs.length := by
  intro ps cs
  induction ps generalizing cs with
  | nil =>
    cases cs with
    | nil => intro _; rfl
    | cons _ _ => intro h; cases h
  | cons p ps ih =>
    cases cs with
    | nil => intro h; cases h
    | cons d ds => intro h; simp [ih ds h.2]

private theorem penRepair_preserves_sub_chain (tie : PenTiePolicy)
    (edge : LocalFractal P → LocalFractal P → Bool) (allP : List (LocalFractal P)) :
    ∀ (xs : List (LocalFractal P)) (prior : Option (LocalFractal P)) (ys : List (LocalFractal P)),
      xs ⊆ allP →
      xs.IsChain (EdgeRel edge) →
      (∀ p ∈ prior, p ∈ allP ∧ ∀ h : xs ≠ [], EdgeRel edge p (xs.head h)) →
      penPivots.penRepair tie edge allP prior xs = some ys →
      ys ⊆ allP ∧ ys.IsChain (EdgeRel edge) ∧ (∀ p ∈ prior, ∀ h : ys ≠ [], EdgeRel edge p (ys.head h)) := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ _ h; simp [penPivots.penRepair] at h
  | cons a rest ih =>
    intro prior ys hsub hch hpr hrep
    have ha_mem : a ∈ allP := hsub (by simp)
    have hrest_sub : rest ⊆ allP := fun u hu => hsub (List.mem_cons_of_mem _ hu)
    unfold penPivots.penRepair at hrep
    dsimp only at hrep
    split at hrep
    · rename_i _ _ u v hprep
      cases Option.some.inj hrep
      have hp_none : prior = none := by
        cases hpi : prior with
        | none => rfl
        | some _ => simp [hpi] at hprep
      simp only [hp_none, Option.isNone_none, ↓reduceIte] at hprep
      obtain ⟨x, hx_mem, hfx⟩ := list_findSome?_eq_some_mem_r2 hprep
      have hx_all : x ∈ allP := by rcases List.mem_cons.mp hx_mem with rfl | h <;> assumption
      split at hfx
      · rename_i hcond
        obtain ⟨_, hnext⟩ := Bool.and_eq_true _ _ |>.mp hcond
        simp only [Option.map_eq_some_iff] at hfx
        obtain ⟨y, hy_find, hyx⟩ := hfx
        obtain ⟨hy_all, hyx_e⟩ := list_find?_eq_some_mem_r2 hy_find
        have hu_eq : u = y := congrArg Prod.fst hyx.symm
        have hv_eq : v = x := congrArg Prod.snd hyx.symm
        subst u; subst v
        refine ⟨List.cons_subset.mpr ⟨hy_all, List.cons_subset.mpr ⟨hx_all, hrest_sub⟩⟩, ?_, by simp [hp_none]⟩
        cases rest with
        | nil => exact List.isChain_cons_cons.mpr ⟨hyx_e, List.isChain_singleton x⟩
        | cons b bs =>
          have hxb : edge x b = true := by simpa using hnext
          exact List.isChain_cons_cons.mpr ⟨hyx_e, List.isChain_cons_cons.mpr ⟨hxb, (List.isChain_cons_cons.mp hch).2⟩⟩
      · cases hfx
    · rename_i _ _ u v happ _
      cases Option.some.inj hrep
      have hrest_nil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons _ _ => simp at happ
      subst hrest_nil
      simp only [List.head?_nil, Option.isNone_none, ↓reduceIte] at happ
      obtain ⟨x, hx_mem, hfx⟩ := list_findSome?_eq_some_mem_r2 happ
      have hx_all : x ∈ allP := by rcases List.mem_cons.mp hx_mem with rfl | h <;> assumption
      split at hfx
      · rename_i hcond
        obtain ⟨_, hpr_x⟩ := Bool.and_eq_true _ _ |>.mp hcond
        simp only [Option.map_eq_some_iff] at hfx
        obtain ⟨y, hy_find, hxy⟩ := hfx
        obtain ⟨hy_all, hxy_e⟩ := list_find?_eq_some_mem_r2 hy_find
        have hu_eq : u = x := congrArg Prod.fst hxy.symm
        have hv_eq : v = y := congrArg Prod.snd hxy.symm
        subst u; subst v
        refine ⟨by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> assumption,
          List.isChain_cons_cons.mpr ⟨hxy_e, List.isChain_singleton y⟩, ?_⟩
        intro p hp _
        simp only [Option.mem_def] at hp
        simpa [hp] using hpr_x
      · cases hfx
    · split at hrep
      · rename_i _ _ _ _ x hfind
        cases Option.some.inj hrep
        obtain ⟨hx_all, hcond⟩ := list_find?_eq_some_mem_r2 hfind
        obtain ⟨h1, hnext⟩ := Bool.and_eq_true _ _ |>.mp hcond
        obtain ⟨_, hpr_x⟩ := Bool.and_eq_true _ _ |>.mp h1
        refine ⟨List.cons_subset.mpr ⟨hx_all, hrest_sub⟩, ?_, ?_⟩
        · cases rest with
          | nil => exact List.isChain_singleton x
          | cons b bs =>
            have hxb : edge x b = true := by simpa using hnext
            exact List.isChain_cons_cons.mpr ⟨hxb, (List.isChain_cons_cons.mp hch).2⟩
        · intro p hp _
          simp only [Option.mem_def] at hp
          simpa [hp] using hpr_x
      · split at hrep
        · rename_i _ _ _ _ _ _ u v hins
          cases Option.some.inj hrep
          cases rest with
          | nil => simp at hins
          | cons b bs =>
            simp only [List.head?_cons, Option.bind_some] at hins
            obtain ⟨x, hx_int, hfx⟩ := list_findSome?_eq_some_mem_r2 hins
            have hx_all : x ∈ allP := (List.mem_filter.mp hx_int).1
            split at hfx
            · rename_i hax
              simp only [Option.map_eq_some_iff] at hfx
              obtain ⟨y, hy_find, hxy⟩ := hfx
              obtain ⟨hy_int, hy_cond⟩ := list_find?_eq_some_mem_r2 hy_find
              have hy_all : y ∈ allP := (List.mem_filter.mp hy_int).1
              obtain ⟨hxy_e, hyb_e⟩ := Bool.and_eq_true _ _ |>.mp hy_cond
              have hu_eq : u = x := congrArg Prod.fst hxy.symm
              have hv_eq : v = y := congrArg Prod.snd hxy.symm
              subst u; subst v
              refine ⟨List.cons_subset.mpr ⟨ha_mem, List.cons_subset.mpr ⟨hx_all, List.cons_subset.mpr ⟨hy_all, hrest_sub⟩⟩⟩,
                List.isChain_cons_cons.mpr ⟨hax, List.isChain_cons_cons.mpr ⟨hxy_e,
                  List.isChain_cons_cons.mpr ⟨hyb_e, (List.isChain_cons_cons.mp hch).2⟩⟩⟩,
                fun p hp _ => (hpr p hp).2 (by simp)⟩
            · cases hfx
        · simp only [Option.map_eq_some_iff] at hrep
          obtain ⟨ys', hrep', rfl⟩ := hrep
          cases rest with
          | nil => simp [penPivots.penRepair] at hrep'
          | cons b bs =>
            obtain ⟨hab, hch_rest⟩ := List.isChain_cons_cons.mp hch
            obtain ⟨hys'_sub, hys'_ch, hys'_pr⟩ :=
              ih (some a) ys' hrest_sub hch_rest
                (fun p hp => by simp only [Option.mem_def, Option.some.injEq] at hp; subst p; exact ⟨ha_mem, fun _ => hab⟩)
                hrep'
            have hys'_ne : ys' ≠ [] := by
              have hlen := penRepair_length_le tie edge allP (b :: bs) (some a) ys' hrep'
              intro hnil; rw [hnil] at hlen; simp at hlen
            refine ⟨List.cons_subset.mpr ⟨ha_mem, hys'_sub⟩, ?_, fun p hp _ => (hpr p hp).2 (by simp)⟩
            cases hys'_eq : ys' with
            | nil => exact absurd hys'_eq hys'_ne
            | cons y0 ys'' =>
              rw [hys'_eq] at hys'_ch hys'_pr
              exact List.isChain_cons_cons.mpr ⟨hys'_pr a rfl (by simp), hys'_ch⟩

/-- 在归一化 K 线列上，对 `tie = .preferLater`，从在线折栈锚链出发的每一步 `penRepair` 都保持末端点落入顶簇 `c_top` 内。 -/
private theorem penRepair_preferLater_preserves_top_cluster {policy : InitIncludePolicy} {raw : List (Bar P)}
    {r : PenRule} {bs : List (MergedBar P)} (hnorm : klineNormalize policy raw = bs)
    {f0 : LocalFractal P} {fs : List (LocalFractal P)}
    (hscan : scanLocalFractals bs = f0 :: fs)
    {c_top : PenPivotCluster P} {below : List (PenPivotCluster P)}
    (hst : (scanLocalFractals bs).foldl (penPivots.stepPivots (fun x y => decide (ValidPenPair r bs x y))) [] = c_top :: below) :
    let allP := scanLocalFractals bs
    let e : LocalFractal P → LocalFractal P → Bool := fun x y => decide (ValidPenPair r bs x y)
    ∀ (xs ys : List (LocalFractal P)),
      xs ⊆ allP →
      xs.IsChain (EdgeRel e) →
      (c_top :: below).length ≤ xs.length →
      (∃ m ∈ c_top.first :: c_top.laterRev, xs.getLast? = some m.1) →
      (∀ prev below' p a, below = prev :: below' →
        xs.dropLast.getLast? = some p → xs.getLast? = some a →
        ∃ u ∈ prev.first :: prev.laterRev, u.1.first ≤ p.first ∧ e u.1 a = true) →
      (∀ prev a nxt, below = [prev] → xs = [a, nxt] → penPivots.equalExtreme a prev.first.1 = true) →
      penPivots.penRepair .preferLater e allP none xs = some ys →
      (∃ m ∈ c_top.first :: c_top.laterRev, ys.getLast? = some m.1) ∧
      (∀ prev below' p a, below = prev :: below' →
        ys.dropLast.getLast? = some p → ys.getLast? = some a →
        ∃ u ∈ prev.first :: prev.laterRev, u.1.first ≤ p.first ∧ e u.1 a = true) ∧
      (∀ prev a nxt, below = [prev] → ys = [a, nxt] → penPivots.equalExtreme a prev.first.1 = true) := by
  intro allP e
  have hbest := foldl_stepPivots_hasBest_k0 r bs hscan
  obtain ⟨hpm, hcc⟩ := foldl_stepPivots_clusterComplete r bs hscan
  have hpol_nb : ∀ z : LocalFractal P,
      Chan.Proofs.PenInvariantsPolarity.StackPolInv f0.kind (c_top :: below) ∧
      StackNoBypass e z allP (c_top :: below) := by
    intro z
    obtain ⟨hpol, _, hnb⟩ := foldl_stepPivots_noBypass r bs z hscan
    rw [hst] at hpol hnb
    exact ⟨hpol, hnb⟩
  have hpol : Chan.Proofs.PenInvariantsPolarity.StackPolInv f0.kind (c_top :: below) := (hpol_nb f0).1
  have hst_inv : StackInv allP e (c_top :: below) := by
    have hinv := (foldl_stepPivots_inv e allP (fun _ h => h) [] (by simp [StackInv])).1
    rw [hst] at hinv; exact hinv
  dsimp only at hbest hpm hcc
  rw [hst] at hbest hpm hcc
  have htop_no_out : ∀ m ∈ c_top.first :: c_top.laterRev, ∀ w ∈ allP, e m.1 w = false := by
    intro m hm w hw
    by_contra hne
    have hmw : e m.1 w = true := Bool.eq_true_of_not_eq_false hne
    obtain ⟨T, hT, _, _⟩ := (hpol_nb w).2 [] c_top below rfl ⟨m, hm, w, hw, by simp [penPivots.equalExtreme], hmw⟩
    simp at hT
  have hmem_top : ∀ x ∈ allP, penPivots.equalExtreme x c_top.first.1 = true →
      (below = [] ∨ ∃ prev below' u, below = prev :: below' ∧ u ∈ prev.first :: prev.laterRev ∧ e u.1 x = true) →
      ∃ m ∈ c_top.first :: c_top.laterRev, m.1 = x := by
    intro x hx hxeq hcond
    apply hcc.1 c_top below rfl x hx hxeq (Or.inl rfl)
    rcases hcond with rfl | ⟨prev, below', u, rfl, hu, hux⟩
    · trivial
    · exact ⟨u, hu, hux⟩
  -- Helper: when `below = []`, `c_top` is bottom of stack, so `equalExtreme` -> in `c_top` and `betterExtreme` -> false!
  have hbelow_nil_facts : below = [] →
      (∀ x ∈ allP, penPivots.equalExtreme x c_top.first.1 = true → ∃ m ∈ c_top.first :: c_top.laterRev, m.1 = x) ∧
      (∀ x ∈ allP, penPivots.betterExtreme x c_top.first.1 = false) := by
    intro hbn
    constructor
    · intro x hx hxeq; exact hmem_top x hx hxeq (Or.inl hbn)
    · intro x hx
      by_contra hne
      have hbet : penPivots.betterExtreme x c_top.first.1 = true := Bool.eq_true_of_not_eq_false hne
      have hbot : c_top.first.1.kind = f0.kind := by have := hpol.bottom_kind; simp [hbn] at this; exact this
      have hxk : x.kind = f0.kind := ((betterExtreme_iff_r2 x c_top.first.1).mp hbet).1.trans hbot
      obtain ⟨T, hT, _, hTnb⟩ := hbest x hx hxk
      rw [hbn] at hT
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      subst hT
      simp [hTnb] at hbet
  -- Helper: when `below = prev :: below'` and `u ∈ prev`, `e u.1 x = true` -> `betterExtreme x c_top.first.1 = false`!
  have hbelow_cons_no_bet : ∀ prev below' u x, below = prev :: below' →
      u ∈ prev.first :: prev.laterRev → x ∈ allP → e u.1 x = true →
      penPivots.betterExtreme x c_top.first.1 = false := by
    intro prev below' u x hbc hu hx hux
    obtain ⟨T, hT, _, hTnb⟩ := (hpol_nb x).2 [c_top] prev below' (by simp [hbc])
      ⟨u, hu, x, hx, by simp [penPivots.equalExtreme], hux⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    subst hT
    exact hTnb
  -- Main proof by induction on `xs`, keeping track of whether `prior = none` or `prior = some p`
  suffices ∀ (xs : List (LocalFractal P)) (prior : Option (LocalFractal P)) (ys : List (LocalFractal P)),
      xs ⊆ allP →
      xs.IsChain (EdgeRel e) →
      (∀ p ∈ prior, p ∈ allP ∧ ∀ h : xs ≠ [], EdgeRel e p (xs.head h)) →
      (below = [] ∨ prior ≠ none ∨ 2 ≤ xs.length) →
      (prior = none → (c_top :: below).length ≤ xs.length) →
      (prior = none → ∀ prev a nxt, below = [prev] → xs = [a, nxt] → penPivots.equalExtreme a prev.first.1 = true) →
      (xs.length = 1 → ∀ prev below', below = prev :: below' →
        ∃ p, prior = some p ∧ ∃ u ∈ prev.first :: prev.laterRev, u.1.first ≤ p.first ∧
          ∀ a, xs = [a] → e u.1 a = true) →
      (∃ m ∈ c_top.first :: c_top.laterRev, xs.getLast? = some m.1) →
      (∀ prev below' p a, below = prev :: below' →
        xs.dropLast.getLast? = some p → xs.getLast? = some a →
        ∃ u ∈ prev.first :: prev.laterRev, u.1.first ≤ p.first ∧ e u.1 a = true) →
      penPivots.penRepair .preferLater e allP prior xs = some ys →
      (∃ m ∈ c_top.first :: c_top.laterRev, ys.getLast? = some m.1) ∧
      (∀ prev below' p a, below = prev :: below' →
        ys.dropLast.getLast? = some p → ys.getLast? = some a →
        ∃ u ∈ prev.first :: prev.laterRev, u.1.first ≤ p.first ∧ e u.1 a = true) ∧
      (ys.length = 1 → ∀ prev below' p a, below = prev :: below' →
        prior = some p → ys = [a] →
        ∃ u ∈ prev.first :: prev.laterRev, u.1.first ≤ p.first ∧ e u.1 a = true) ∧
      (prior = none → ∀ prev a nxt, below = [prev] → ys = [a, nxt] → penPivots.equalExtreme a prev.first.1 = true) by
    intro xs ys hsub hch hlen hlast hprev hlen2eq hrep
    have hcases : below = [] ∨ (none : Option (LocalFractal P)) ≠ none ∨ 2 ≤ xs.length := by
      cases below with
      | nil => exact Or.inl rfl
      | cons _ _ => right; right; simp at hlen; omega
    have h1 : xs.length = 1 → ∀ prev below', below = prev :: below' →
        ∃ p, (none : Option (LocalFractal P)) = some p ∧ ∃ u ∈ prev.first :: prev.laterRev, u.1.first ≤ p.first ∧
          ∀ a, xs = [a] → e u.1 a = true := by
      intro hlen1 prev below' hbc; rw [hbc] at hlen; simp at hlen; omega
    have res := this xs none ys hsub hch (by simp) hcases (fun _ => hlen) (fun _ => hlen2eq) h1 hlast hprev hrep
    exact ⟨res.1, res.2.1, res.2.2.2 rfl⟩
  intro xs
  induction xs with
  | nil => intro _ _ _ _ _ _ _ _ _ hlast; simp at hlast
  | cons a rest ih =>
    intro prior ys hsub hch hpr hlen_ok hst_len hlen2eq hlen1 hlast hprev hrep
    have ha_mem : a ∈ allP := hsub (by simp)
    cases rest with
    | nil =>
      -- `xs = [a]`, so `a ∈ c_top`!
      obtain ⟨ma, hma, hlast_a⟩ := hlast
      have hma1 : ma.1 = a := by simpa using hlast_a.symm
      have ha_eq_top : penPivots.equalExtreme a c_top.first.1 = true := by
        rw [← hma1]; exact hpol.cluster_eq c_top (by simp) ma hma
      -- Show `append` at `[a]` is impossible!
      have happ_none : (if ([] : List (LocalFractal P)).head?.isNone then (a :: allP).findSome? (fun x =>
          if penPivots.equalExtreme x a && prior.all (e · x) then
            (allP.find? (e x ·)).map (x, ·)
          else none) else none) = none := by
        simp only [List.head?_nil, Option.isNone_none, ↓reduceIte]
        apply list_findSome?_eq_none_iff_r2.mpr
        intro x hx_mem
        have hx_all : x ∈ allP := by rcases List.mem_cons.mp hx_mem with rfl | h <;> assumption
        by_cases hcond : (penPivots.equalExtreme x a && prior.all (e · x)) = true
        · simp only [hcond, ↓reduceIte]
          obtain ⟨hxa, hpr_x⟩ := Bool.and_eq_true _ _ |>.mp hcond
          have hxeq_top : penPivots.equalExtreme x c_top.first.1 = true := by
            rw [equalExtreme_iff_r2] at hxa ha_eq_top ⊢
            exact ⟨hxa.1.trans ha_eq_top.1, hxa.2.trans ha_eq_top.2⟩
          have hx_top : ∃ m ∈ c_top.first :: c_top.laterRev, m.1 = x := by
            cases hbc : below with
            | nil => exact (hbelow_nil_facts hbc).1 x hx_all hxeq_top
            | cons prev below' =>
              obtain ⟨p, hpi, u, hu, hup_le, hua_fn⟩ := hlen1 rfl prev below' hbc
              have hpa : ValidPenPair r bs p a := of_decide_eq_true ((hpr p (by simp [hpi])).2 (by simp))
              have hp_all : p ∈ allP := (hpr p (by simp [hpi])).1
              have hpx : ValidPenPair r bs p x := of_decide_eq_true (by simpa [hpi, e] using hpr_x)
              have hua : ValidPenPair r bs u.1 a := of_decide_eq_true (hua_fn a rfl)
              have hu_all : u.1 ∈ allP := (hst_inv prev (by simp [hbc]) u hu).1
              have hux : ValidPenPair r bs u.1 x :=
                validPenPair_pullback_left hnorm hu_all hp_all ha_mem hx_all hup_le hua hpa hpx (Or.inl hxa)
              exact hmem_top x hx_all hxeq_top (Or.inr ⟨prev, below', u, hbc, hu, decide_eq_true hux⟩)
          obtain ⟨mx, hmx, hmx1⟩ := hx_top
          have hfz : allP.find? (e x ·) = none :=
            list_find?_eq_none_iff_r2.mpr (fun w hw => hmx1 ▸ htop_no_out mx hmx w hw)
          rw [hfz]; rfl
        · simp [hcond]
      unfold penPivots.penRepair at hrep
      dsimp only at hrep
      rw [happ_none] at hrep
      split at hrep
      · -- `prepend` on `[a]` -> `[u, v]` (only possible when `prior = none`, so `below = []`!)
        rename_i _ _ u v hprep
        cases Option.some.inj hrep
        have hpi_none : prior = none := by
          cases hpi : prior with
          | none => rfl
          | some _ => simp [hpi] at hprep
        have hbn : below = [] := by
          rcases hlen_ok with hbn | hne | hge
          · exact hbn
          · exact absurd hpi_none hne
          · simp at hge
        simp only [hpi_none, Option.isNone_none, ↓reduceIte] at hprep
        obtain ⟨x, hx_mem, hfx⟩ := list_findSome?_eq_some_mem_r2 hprep
        have hx_all : x ∈ allP := by rcases List.mem_cons.mp hx_mem with rfl | h <;> assumption
        split at hfx
        · rename_i hcond
          obtain ⟨hxa, _⟩ := Bool.and_eq_true _ _ |>.mp hcond
          simp only [Option.map_eq_some_iff] at hfx
          obtain ⟨y, _, hyx⟩ := hfx
          have hv_eq : v = x := congrArg Prod.snd hyx.symm
          subst v
          have hxeq_top : penPivots.equalExtreme x c_top.first.1 = true := by
            rw [equalExtreme_iff_r2] at hxa ha_eq_top ⊢
            exact ⟨hxa.1.trans ha_eq_top.1, hxa.2.trans ha_eq_top.2⟩
          obtain ⟨mx, hmx, hmx1⟩ := (hbelow_nil_facts hbn).1 x hx_all hxeq_top
          exact ⟨⟨mx, hmx, by simp [hmx1]⟩,
            (fun _ _ _ _ hbc => by rw [hbn] at hbc; cases hbc),
            (fun hlen_y => by simp at hlen_y),
            (fun _ _ _ _ hbc _ => by rw [hbn] at hbc; cases hbc)⟩
        · cases hfx
      · -- `append` impossible
        rename_i _ _ _ _ hcontra _
        cases hcontra
      · -- `replace` on `[a]` -> `[x]`!
        split at hrep
        · rename_i _ _ _ _ x hfind
          cases Option.some.inj hrep
          obtain ⟨hx_all, hcond⟩ := list_find?_eq_some_mem_r2 hfind
          obtain ⟨h1, _⟩ := Bool.and_eq_true _ _ |>.mp hcond
          obtain ⟨hpref, hpr_x⟩ := Bool.and_eq_true _ _ |>.mp h1
          have hxa_or : penPivots.equalExtreme x a = true ∨ penPivots.betterExtreme x a = true := by
            simp only [penPivots.preferPivot, Bool.or_eq_true, Bool.and_eq_true] at hpref
            rcases hpref with hbet | ⟨heq, _⟩
            · exact Or.inr hbet
            · exact Or.inl heq
          cases hbc : below with
          | nil =>
            have hnbet_top := (hbelow_nil_facts hbc).2 x hx_all
            have hnbet_a : penPivots.betterExtreme x a = false := by
              by_contra hne
              have hb := Bool.eq_true_of_not_eq_false hne
              have hb' := betterExtreme_of_eq_right hb ha_eq_top
              simp [hnbet_top] at hb'
            have hxa : penPivots.equalExtreme x a = true := by
              rcases hxa_or with heq | hbet
              · exact heq
              · simp [hnbet_a] at hbet
            have hxeq_top : penPivots.equalExtreme x c_top.first.1 = true := by
              rw [equalExtreme_iff_r2] at hxa ha_eq_top ⊢
              exact ⟨hxa.1.trans ha_eq_top.1, hxa.2.trans ha_eq_top.2⟩
            obtain ⟨mx, hmx, hmx1⟩ := (hbelow_nil_facts hbc).1 x hx_all hxeq_top
            exact ⟨⟨mx, hmx, by simp [hmx1]⟩,
              (fun _ _ _ _ hc => by cases hc),
              (fun _ _ _ _ _ hc => by cases hc),
              (fun _ _ _ _ hc _ => by cases hc)⟩
          | cons prev below' =>
            obtain ⟨p, hpi, u, hu, hup_le, hua_fn⟩ := hlen1 rfl prev below' hbc
            have hpa : ValidPenPair r bs p a := of_decide_eq_true ((hpr p (by simp [hpi])).2 (by simp))
            have hp_all : p ∈ allP := (hpr p (by simp [hpi])).1
            have hpx : ValidPenPair r bs p x := of_decide_eq_true (by simpa [hpi, e] using hpr_x)
            have hua : ValidPenPair r bs u.1 a := of_decide_eq_true (hua_fn a rfl)
            have hu_all : u.1 ∈ allP := (hst_inv prev (by simp [hbc]) u hu).1
            have hux : ValidPenPair r bs u.1 x :=
              validPenPair_pullback_left hnorm hu_all hp_all ha_mem hx_all hup_le hua hpa hpx hxa_or
            have hnbet_top := hbelow_cons_no_bet prev below' u x hbc hu hx_all (decide_eq_true hux)
            have hxa : penPivots.equalExtreme x a = true := by
              rcases hxa_or with heq | hbet
              · exact heq
              · have hb' := betterExtreme_of_eq_right hbet ha_eq_top
                simp [hnbet_top] at hb'
            have hxeq_top : penPivots.equalExtreme x c_top.first.1 = true := by
              rw [equalExtreme_iff_r2] at hxa ha_eq_top ⊢
              exact ⟨hxa.1.trans ha_eq_top.1, hxa.2.trans ha_eq_top.2⟩
            obtain ⟨mx, hmx, hmx1⟩ := hmem_top x hx_all hxeq_top (Or.inr ⟨prev, below', u, hbc, hu, decide_eq_true hux⟩)
            refine ⟨⟨mx, hmx, by simp [hmx1]⟩,
              (fun _ _ _ _ _ hdl _ => by simp at hdl),
              (fun _ prev' below'' p' a' hbc' hpi' hys' => ?_),
              (fun _ _ _ _ _ hys' => by cases hys')⟩
            obtain ⟨rfl, rfl⟩ := List.cons.inj hbc'
            rw [hpi] at hpi'; cases Option.some.inj hpi'
            have hax' : x = a' := by simpa using hys'
            subst a'
            exact ⟨u, hu, hup_le, decide_eq_true hux⟩
        · simp [penPivots.penRepair] at hrep
    | cons nxt tail =>
      -- `xs = a :: nxt :: tail` (length ≥ 2)
      have hlast_m : ∃ m ∈ c_top.first :: c_top.laterRev, (nxt :: tail).getLast? = some m.1 := by
        obtain ⟨m, hm, hlm⟩ := hlast
        exact ⟨m, hm, by simpa using hlm⟩
      have hch_rest : (nxt :: tail).IsChain (EdgeRel e) := (List.isChain_cons_cons.mp hch).2
      have ha_nxt : EdgeRel e a nxt := (List.isChain_cons_cons.mp hch).1
      unfold penPivots.penRepair at hrep
      dsimp only at hrep
      split at hrep
      · -- `prepend` on `a :: nxt :: tail` -> `u :: v :: nxt :: tail` (only when `prior = none`)
        rename_i _ _ u v hprep
        cases Option.some.inj hrep
        have hpi_none : prior = none := by
          cases hpi : prior with
          | none => rfl
          | some _ => simp [hpi] at hprep
        simp only [hpi_none, Option.isNone_none, ↓reduceIte] at hprep
        obtain ⟨x, hx_mem, hfx⟩ := list_findSome?_eq_some_mem_r2 hprep
        have hx_all : x ∈ allP := by rcases List.mem_cons.mp hx_mem with rfl | h <;> assumption
        split at hfx
        · rename_i hcond
          obtain ⟨hxa, hxn⟩ := Bool.and_eq_true _ _ |>.mp hcond
          simp only [Option.map_eq_some_iff] at hfx
          obtain ⟨y, _, hyx⟩ := hfx
          have hv_eq : v = x := congrArg Prod.snd hyx.symm
          subst v
          refine ⟨(by obtain ⟨m, hm, hlm⟩ := hlast_m; exact ⟨m, hm, by simpa [List.getLast?_cons_cons] using hlm⟩), ?_,
            (fun hlen_y => by simp at hlen_y),
            (fun _ _ _ _ _ hys' => by cases hys')⟩
          intro prev below' p a_last hbc hdl hgl
          cases tail with
          | nil =>
            have hgl_nxt : nxt = a_last := by simpa using hgl
            subst a_last
            have hp_x : x = p := by simpa using hdl
            subst p
            have hbelow'_nil : below' = [] := by
              have hlen_st := hst_len hpi_none
              rw [hbc] at hlen_st
              cases below' with
              | nil => rfl
              | cons _ _ => simp at hlen_st
            subst hbelow'_nil
            obtain ⟨u0, hu0, hu0_le, hu0_nxt⟩ := hprev prev [] a nxt hbc (by simp) (by simp)
            by_cases hxu : u0.1.first ≤ x.first
            · exact ⟨u0, hu0, hxu, hu0_nxt⟩
            · have ha_eq_prev : penPivots.equalExtreme a prev.first.1 = true := hlen2eq hpi_none prev a nxt hbc rfl
              have hx_eq_prev : penPivots.equalExtreme x prev.first.1 = true := by
                rw [equalExtreme_iff_r2] at hxa ha_eq_prev ⊢
                exact ⟨hxa.1.trans ha_eq_prev.1, hxa.2.trans ha_eq_prev.2⟩
              obtain ⟨mx, hmx, hmx1⟩ := hcc.2 [c_top] prev [] (by simp [hbc]) x hx_all hx_eq_prev
                (Or.inr ⟨u0, hu0, by omega⟩) trivial
              have hxn' : e x nxt = true := by simpa using hxn
              exact ⟨mx, hmx, by rw [hmx1], hmx1.symm ▸ hxn'⟩
          | cons nxt2 tail2 =>
            have hdl' : (a :: nxt :: nxt2 :: tail2).dropLast.getLast? = some p := by
              simpa [List.dropLast_cons_of_ne_nil] using hdl
            have hgl' : (a :: nxt :: nxt2 :: tail2).getLast? = some a_last := by
              simpa [List.getLast?_cons_cons] using hgl
            exact hprev prev below' p a_last hbc hdl' hgl'
        · cases hfx
      · -- `append` impossible since `rest = nxt :: tail`
        rename_i _ _ _ _ happ _
        simp at happ
      · split at hrep
        · -- `replace` at `a` -> `x :: nxt :: tail`
          rename_i _ _ _ _ x hfind
          cases Option.some.inj hrep
          obtain ⟨hx_all, hcond⟩ := list_find?_eq_some_mem_r2 hfind
          obtain ⟨h1, hxn⟩ := Bool.and_eq_true _ _ |>.mp hcond
          obtain ⟨hpref, hpr_x⟩ := Bool.and_eq_true _ _ |>.mp h1
          refine ⟨(by obtain ⟨m, hm, hlm⟩ := hlast_m; exact ⟨m, hm, by simpa [List.getLast?_cons_cons] using hlm⟩), ?_,
            (fun hlen_y => by simp at hlen_y), ?_⟩
          · intro prev below' p a_last hbc hdl hgl
            cases tail with
            | nil =>
              have hgl_nxt : nxt = a_last := by simpa using hgl
              subst a_last
              have hp_x : x = p := by simpa using hdl
              subst p
              obtain ⟨u0, hu0, hu0_le, hu0_nxt⟩ := hprev prev below' a nxt hbc (by simp) (by simp)
              have hnbet_xa : penPivots.betterExtreme x a = false := by
                by_cases hax : a.first ≤ x.first
                · have hxn' : ValidPenPair r bs x nxt := of_decide_eq_true (by simpa [e] using hxn)
                  have hxa_le : x.first ≤ nxt.first := by have := hxn'.2.1; omega
                  exact validPenPair_not_better_left_between (of_decide_eq_true ha_nxt) hx_all hax hxa_le
                · cases hpi : prior with
                  | some q =>
                    have hqa : ValidPenPair r bs q a := of_decide_eq_true ((hpr q (by simp [hpi])).2 (by simp))
                    have hqx : ValidPenPair r bs q x := of_decide_eq_true (by simpa [hpi, e] using hpr_x)
                    have hqx_le : q.first ≤ x.first := by have := hqx.2.1; omega
                    exact validPenPair_not_better_right_between hqa hx_all hqx_le (by omega)
                  | none =>
                    have hbelow'_nil : below' = [] := by
                      have hlen_st := hst_len hpi
                      rw [hbc] at hlen_st
                      cases below' with
                      | nil => rfl
                      | cons _ _ => simp at hlen_st
                    subst hbelow'_nil
                    have ha_eq_prev : penPivots.equalExtreme a prev.first.1 = true := hlen2eq hpi prev a nxt hbc rfl
                    by_contra hne
                    have hbet_xa : penPivots.betterExtreme x a = true := Bool.eq_true_of_not_eq_false hne
                    have hbet_xp : penPivots.betterExtreme x prev.first.1 = true := betterExtreme_of_eq_right hbet_xa ha_eq_prev
                    have hbot : prev.first.1.kind = f0.kind := by have := hpol.bottom_kind; simp [hbc] at this; exact this
                    have hxk : x.kind = f0.kind := ((betterExtreme_iff_r2 x prev.first.1).mp hbet_xp).1.trans hbot
                    obtain ⟨T, hT, hTk, hTnb⟩ := hbest x hx_all hxk
                    rw [hbc] at hT
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
                    rcases hT with hTc | hTp
                    · subst T
                      have hne_kind : c_top.first.1.kind ≠ prev.first.1.kind := by
                        have := hpol.alt; rw [hbc] at this; exact (List.isChain_cons_cons.mp this).1
                      exact hne_kind (hTk.trans (hxk.trans hbot.symm))
                    · subst T; simp [hTnb] at hbet_xp
              have hax_le : a.first ≤ x.first := by
                simp only [penPivots.preferPivot, hnbet_xa, Bool.false_or, Bool.and_eq_true, reduceCtorEq, ↓reduceIte,
                  decide_eq_true_eq] at hpref
                omega
              exact ⟨u0, hu0, le_trans hu0_le hax_le, hu0_nxt⟩
            | cons nxt2 tail2 =>
              have hdl' : (a :: nxt :: nxt2 :: tail2).dropLast.getLast? = some p := by
                simpa [List.dropLast_cons_of_ne_nil] using hdl
              have hgl' : (a :: nxt :: nxt2 :: tail2).getLast? = some a_last := by
                simpa [List.getLast?_cons_cons] using hgl
              exact hprev prev below' p a_last hbc hdl' hgl'
          · intro hpi prev a' nxt' hbc hys'
            cases tail with
            | nil =>
              have hax' : x = a' := (List.cons.inj hys').1
              have hnn' : nxt = nxt' := (List.cons.inj (List.cons.inj hys').2).1
              subst a'; subst nxt'
              have ha_eq_prev : penPivots.equalExtreme a prev.first.1 = true := hlen2eq hpi prev a nxt hbc rfl
              have hnbet_xa : penPivots.betterExtreme x a = false := by
                by_contra hne
                have hbet_xa : penPivots.betterExtreme x a = true := Bool.eq_true_of_not_eq_false hne
                have hbet_xp : penPivots.betterExtreme x prev.first.1 = true := betterExtreme_of_eq_right hbet_xa ha_eq_prev
                have hbot : prev.first.1.kind = f0.kind := by have := hpol.bottom_kind; simp [hbc] at this; exact this
                have hxk : x.kind = f0.kind := ((betterExtreme_iff_r2 x prev.first.1).mp hbet_xp).1.trans hbot
                obtain ⟨T, hT, hTk, hTnb⟩ := hbest x hx_all hxk
                rw [hbc] at hT
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
                rcases hT with hTc | hTp
                · subst T
                  have hne_kind : c_top.first.1.kind ≠ prev.first.1.kind := by
                    have := hpol.alt; rw [hbc] at this; exact (List.isChain_cons_cons.mp this).1
                  exact hne_kind (hTk.trans (hxk.trans hbot.symm))
                · subst T; simp [hTnb] at hbet_xp
              have hxa : penPivots.equalExtreme x a = true := by
                simp only [penPivots.preferPivot, hnbet_xa, Bool.false_or, Bool.and_eq_true] at hpref
                exact hpref.1
              rw [equalExtreme_iff_r2] at hxa ha_eq_prev ⊢
              exact ⟨hxa.1.trans ha_eq_prev.1, hxa.2.trans ha_eq_prev.2⟩
            | cons _ _ => cases hys'
        · split at hrep
          · -- `insertions` between `a` and `nxt` -> `a :: u :: v :: nxt :: tail`
            rename_i _ _ _ _ _ _ u v hins
            cases Option.some.inj hrep
            simp only [List.head?_cons, Option.bind_some] at hins
            obtain ⟨x, hx_int, hfx⟩ := list_findSome?_eq_some_mem_r2 hins
            split at hfx
            · rename_i hax
              simp only [Option.map_eq_some_iff] at hfx
              obtain ⟨y, hy_find, hxy⟩ := hfx
              obtain ⟨hy_int, hy_cond⟩ := list_find?_eq_some_mem_r2 hy_find
              have hv_eq : v = y := congrArg Prod.snd hxy.symm
              subst v
              have hav_lt : a.first < y.first := by
                have h1 := (List.mem_filter.mp hy_int).2
                simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
                exact h1.1
              refine ⟨(by obtain ⟨m, hm, hlm⟩ := hlast_m; exact ⟨m, hm, by simpa [List.getLast?_cons_cons] using hlm⟩), ?_,
                (fun hlen_y => by simp at hlen_y),
                (fun _ _ _ _ _ hys' => by cases hys')⟩
              intro prev below' p a_last hbc hdl hgl
              cases tail with
              | nil =>
                have hgl_nxt : nxt = a_last := by simpa using hgl
                subst a_last
                have hp_y : y = p := by simpa using hdl
                subst p
                obtain ⟨u0, hu0, hu0_le, hu0_nxt⟩ := hprev prev below' a nxt hbc (by simp) (by simp)
                exact ⟨u0, hu0, le_trans hu0_le (le_of_lt hav_lt), hu0_nxt⟩
              | cons nxt2 tail2 =>
                have hdl' : (a :: nxt :: nxt2 :: tail2).dropLast.getLast? = some p := by
                  simpa [List.dropLast_cons_of_ne_nil] using hdl
                have hgl' : (a :: nxt :: nxt2 :: tail2).getLast? = some a_last := by
                  simpa [List.getLast?_cons_cons] using hgl
                exact hprev prev below' p a_last hbc hdl' hgl'
            · cases hfx
          · -- Recurse into `nxt :: tail` with `prior = some a`!
            simp only [Option.map_eq_some_iff] at hrep
            obtain ⟨ys', hrep', rfl⟩ := hrep
            have hys'_ne : ys' ≠ [] := by
              have hlen_y := penRepair_length_le .preferLater e allP (nxt :: tail) (some a) ys' hrep'
              intro hnil; rw [hnil] at hlen_y; simp at hlen_y
            obtain ⟨hrec_last, hrec_prev, hrec_len1, _⟩ :=
              ih (some a) ys' (fun u hu => hsub (List.mem_cons_of_mem _ hu)) hch_rest
                (fun p hp => by simp only [Option.mem_def, Option.some.injEq] at hp; subst p; exact ⟨ha_mem, fun _ => ha_nxt⟩)
                (Or.inr (Or.inl (by simp)))
                (fun h => by cases h)
                (fun h => by cases h)
                (by
                  intro hlen_nt prev below' hbc
                  have htail_nil : tail = [] := by simp at hlen_nt; exact hlen_nt
                  subst htail_nil
                  obtain ⟨u0, hu0, hu0_le, hu0_nxt⟩ := hprev prev below' a nxt hbc (by simp) (by simp)
                  exact ⟨a, rfl, u0, hu0, hu0_le, fun a' ha' => by
                    have : nxt = a' := by simpa using ha'
                    subst a'; exact hu0_nxt⟩)
                hlast_m
                (by
                  intro prev below' p a_last hbc hdl hgl
                  cases tail with
                  | nil => simp at hdl
                  | cons nxt2 tail2 =>
                    exact hprev prev below' p a_last hbc (by simpa [List.dropLast_cons_of_ne_nil] using hdl)
                      (by simpa [List.getLast?_cons_cons] using hgl))
                hrep'
            refine ⟨?_, ?_, (fun hlen_y => by simp at hlen_y; exact absurd hlen_y hys'_ne), ?_⟩
            · obtain ⟨m, hm, hlm⟩ := hrec_last
              cases hys'_eq : ys' with
              | nil => exact absurd hys'_eq hys'_ne
              | cons y0 ys'' =>
                rw [hys'_eq] at hlm
                exact ⟨m, hm, by simpa [List.getLast?_cons_cons] using hlm⟩
            · intro prev below' p a_last hbc hdl hgl
              cases hys'_eq : ys' with
              | nil => exact absurd hys'_eq hys'_ne
              | cons y0 ys'' =>
                rw [hys'_eq] at hrec_prev hrec_len1 hdl hgl
                cases ys'' with
                | nil =>
                  have hp_a : a = p := by simpa using hdl
                  subst p
                  have hy0_a : y0 = a_last := by simpa using hgl
                  subst a_last
                  exact hrec_len1 rfl prev below' a y0 hbc rfl rfl
                | cons y1 ys''' =>
                  exact hrec_prev prev below' p a_last hbc
                    (by simpa [List.dropLast_cons_of_ne_nil] using hdl)
                    (by simpa [List.getLast?_cons_cons] using hgl)
            · intro hpi prev a' nxt' hbc hys'
              have haa' : a = a' := (List.cons.inj hys').1
              subst a'
              have hlen_y : ys'.length = 1 := by
                have h2 := (List.cons.inj hys').2
                rw [h2]; rfl
              have htail_nil : tail = [] := by
                have hle := penRepair_length_le .preferLater e allP (nxt :: tail) (some a) ys' hrep'
                rw [hlen_y] at hle
                cases tail with
                | nil => rfl
                | cons _ _ => simp at hle
              subst htail_nil
              exact hlen2eq hpi prev a nxt hbc rfl

/-- 在归一化 K 线列上，对 `tie = .preferLater`，`saturatePivots` 输出链的末端点必在折栈顶簇 `c_top` 中。 -/
private theorem saturatePivots_last_mem_top_cluster_preferLater {policy : InitIncludePolicy} {raw : List (Bar P)}
    {r : PenRule} {bs : List (MergedBar P)} (hnorm : klineNormalize policy raw = bs)
    {f0 : LocalFractal P} {fs : List (LocalFractal P)}
    (hscan : scanLocalFractals bs = f0 :: fs)
    {c_top : PenPivotCluster P} {below : List (PenPivotCluster P)}
    (hst : (scanLocalFractals bs).foldl (penPivots.stepPivots (fun x y => decide (ValidPenPair r bs x y))) [] = c_top :: below)
    (fuel : Nat) :
    let allP := scanLocalFractals bs
    let e : LocalFractal P → LocalFractal P → Bool := fun x y => decide (ValidPenPair r bs x y)
    let anc := (c_top.first.1 :: c_top.first.2).reverse
    ∃ m ∈ c_top.first :: c_top.laterRev,
      (penPivots.saturatePivots .preferLater e allP fuel anc).getLast? = some m.1 := by
  intro allP e anc
  have hst_inv : StackInv allP e (c_top :: below) := by
    have hinv := (foldl_stepPivots_inv e allP (fun _ h => h) [] (by simp [StackInv])).1
    rw [hst] at hinv; exact hinv
  obtain ⟨hpm, _⟩ := foldl_stepPivots_clusterComplete r bs hscan
  obtain ⟨hpol, _, _⟩ := foldl_stepPivots_noBypass r bs f0 hscan
  rw [hst] at hpm hpol
  obtain ⟨hf_mem, hf_sub, hf_ch⟩ := hst_inv c_top (by simp) c_top.first (by simp)
  have hanc_sub : anc ⊆ allP := by
    intro u hu
    simp only [anc, List.mem_reverse, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · exact hf_mem
    · exact hf_sub hu'
  have hanc_len : (c_top :: below).length ≤ anc.length := by
    have hp_len := pathInClusters_length c_top.first.2 below (hpm.1 c_top.first (by simp))
    simp [anc, hp_len]
  have hanc_last : ∃ m ∈ c_top.first :: c_top.laterRev, anc.getLast? = some m.1 :=
    ⟨c_top.first, by simp, by simp [anc]⟩
  have hanc_prev : ∀ prev below' p a, below = prev :: below' →
      anc.dropLast.getLast? = some p → anc.getLast? = some a →
      ∃ u ∈ prev.first :: prev.laterRev, u.1.first ≤ p.first ∧ e u.1 a = true := by
    intro prev below' p a hbc hdl hgl
    have ha_eq : c_top.first.1 = a := by simpa [anc] using hgl
    subst a
    have hpath := hpm.1 c_top.first (by simp)
    rw [hbc] at hpath
    cases hc2 : c_top.first.2 with
    | nil => rw [hc2] at hpath; cases hpath
    | cons p0 ps =>
      dsimp only [anc] at hdl
      rw [hc2] at hpath hdl hf_ch
      have hp_eq : p0 = p := by
        simp only [List.reverse_cons, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
          List.dropLast_singleton, List.append_nil, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton, Option.some.injEq] at hdl
        exact hdl
      subst p
      obtain ⟨⟨u, hu, hu1⟩, _⟩ := hpath
      have hp0_a : e p0 c_top.first.1 = true := by
        have hch_rev : (ps.reverse ++ [p0, c_top.first.1]).IsChain (EdgeRel e) := by
          simpa [List.reverse_cons, List.append_assoc] using hf_ch
        have hch_pair : ([p0, c_top.first.1]).IsChain (EdgeRel e) := (List.isChain_append.mp hch_rev).2.1
        exact (List.isChain_cons_cons.mp hch_pair).1
      exact ⟨u, hu, by rw [hu1], hu1.symm ▸ hp0_a⟩
  have hanc_len2 : ∀ prev a nxt, below = [prev] → anc = [a, nxt] → penPivots.equalExtreme a prev.first.1 = true := by
    intro prev a nxt hbc hanc_eq
    have hpath := hpm.1 c_top.first (by simp)
    rw [hbc] at hpath
    cases hc2 : c_top.first.2 with
    | nil => rw [hc2] at hpath; cases hpath
    | cons p0 ps =>
      dsimp only [anc] at hanc_eq
      rw [hc2] at hpath hanc_eq
      cases ps with
      | nil =>
        have hap0 : p0 = a := by simpa using (List.cons.inj hanc_eq).1
        subst a
        obtain ⟨⟨u, hu, hu1⟩, _⟩ := hpath
        rw [← hu1]
        exact hpol.cluster_eq prev (by simp [hbc]) u hu
      | cons _ _ => cases hpath.2
  suffices ∀ (k : Nat) (xs : List (LocalFractal P)),
      xs ⊆ allP → xs.IsChain (EdgeRel e) → (c_top :: below).length ≤ xs.length →
      (∃ m ∈ c_top.first :: c_top.laterRev, xs.getLast? = some m.1) →
      (∀ prev below' p a, below = prev :: below' →
        xs.dropLast.getLast? = some p → xs.getLast? = some a →
        ∃ u ∈ prev.first :: prev.laterRev, u.1.first ≤ p.first ∧ e u.1 a = true) →
      (∀ prev a nxt, below = [prev] → xs = [a, nxt] → penPivots.equalExtreme a prev.first.1 = true) →
      ∃ m ∈ c_top.first :: c_top.laterRev,
        (penPivots.saturatePivots .preferLater e allP k xs).getLast? = some m.1 by
    exact this fuel anc hanc_sub hf_ch hanc_len hanc_last hanc_prev hanc_len2
  intro k
  induction k with
  | zero => intro xs _ _ _ hlast _ _; exact hlast
  | succ k ih =>
    intro xs hsub hch hlen hlast hprev hlen2
    unfold penPivots.saturatePivots
    cases hrep : penPivots.penRepair .preferLater e allP none xs with
    | none => exact hlast
    | some ys =>
      obtain ⟨hys_sub, hys_ch, _⟩ := penRepair_preserves_sub_chain .preferLater e allP xs none ys hsub hch (by simp) hrep
      have hys_len : (c_top :: below).length ≤ ys.length :=
        le_trans hlen (penRepair_length_le .preferLater e allP xs none ys hrep)
      obtain ⟨hys_last, hys_prev, hys_len2⟩ :=
        penRepair_preferLater_preserves_top_cluster hnorm hscan hst xs ys hsub hch hlen hlast hprev hlen2 hrep
      exact ih ys hys_sub hys_ch hys_len hys_last hys_prev hys_len2

/-! ## 第七层：前缀锁定、带下界左影与 `preferEarlier` 顶簇闭环（私有） -/

private theorem validPenPair_bridge_left_or_better {policy : InitIncludePolicy} {raw : List (Bar P)}
    {r : PenRule} {bs : List (MergedBar P)} (hnorm : klineNormalize policy raw = bs)
    {u₁ u₂ v₁ v₂ : LocalFractal P}
    (hv₁ : v₁ ∈ scanLocalFractals bs) (hv₂ : v₂ ∈ scanLocalFractals bs)
    (hvk : v₁.kind = v₂.kind)
    (hu2_v1 : u₂.first ≤ v₁.first) (hv_le : v₁.first ≤ v₂.first)
    (h11 : ValidPenPair r bs u₁ v₁) (h22 : ValidPenPair r bs u₂ v₂)
    (hu_rel : penPivots.equalExtreme u₁ u₂ = true ∨ (penPivots.betterExtreme u₁ u₂ = true ∧ u₁.first ≤ u₂.first)) :
    ValidPenPair r bs u₁ v₂ := by
  rcases hu_rel with heq | ⟨hbet, _⟩
  · obtain ⟨huk, hueq⟩ := (equalExtreme_iff_r2 u₁ u₂).mp heq
    exact validPenPair_bridge_left hnorm hv₁ hv₂ huk hvk hueq hu2_v1 hv_le h11 h22
  · have huk : u₁.kind = u₂.kind := ((betterExtreme_iff_r2 u₁ u₂).mp hbet).1
    have hu_ord : (u₁.kind = .bottom → u₁.extreme ≤ u₂.extreme) ∧ (u₁.kind = .top → u₂.extreme ≤ u₁.extreme) := by
      rw [betterExtreme_iff_r2] at hbet
      constructor
      · intro hk1
        have hk2 : u₂.kind = .bottom := huk.symm.trans hk1
        simp only [hk2, reduceCtorEq, ↓reduceIte] at hbet; exact le_of_lt hbet.2
      · intro hk1
        have hk2 : u₂.kind = .top := huk.symm.trans hk1
        simp only [hk2, ↓reduceIte] at hbet; exact le_of_lt hbet.2
    have h22_ord := validPenPair_extreme_order h22
    have h11_ord := validPenPair_extreme_order h11
    have hv_at : v₁.extremeAt ≤ v₂.extremeAt := extremeAt_le_of_first_le hnorm hv₁ hv₂ hv_le
    have hrange_v₁ := validPenPair_middle_range h22 hv₁ hu2_v1 hv_le
    have hne22 : u₂.kind ≠ v₂.kind := h22.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [huk]; exact hne22
    · have := h11.2.1; omega
    · have := h11.2.2.1; simp only [LocalFractal.center] at *; omega
    · have := h11.2.2.2.1; omega
    · cases hk1 : u₁.kind with
      | bottom =>
        have hk2 : u₂.kind = .bottom := huk.symm.trans hk1
        have hvk2 : v₂.kind = .top := by cases h : v₂.kind <;> simp_all
        have hvk1 : v₁.kind = .top := hvk.trans hvk2
        have hlt22 : u₂.extreme < v₂.extreme := h22_ord.1 hk2
        have hv12_le : v₁.extreme ≤ v₂.extreme := by
          have h2 := hrange_v₁.2; rw [max_eq_right hlt22.le] at h2
          simpa only [LocalFractal.extreme, hvk1] using h2
        have hm11 := h11.2.2.2.2.1
        have hm22 := h22.2.2.2.2.1
        simp only [hk1, hk2, ↓reduceIte, Bar.strictUp] at hm11 hm22 ⊢
        have hu12 : u₁.middle.range.lo ≤ u₂.middle.range.lo := by
          simpa only [LocalFractal.extreme, hk1, hk2] using hu_ord.1 hk1
        have hv12' : v₁.middle.range.hi ≤ v₂.middle.range.hi := by
          simpa only [LocalFractal.extreme, hvk1, hvk2] using hv12_le
        exact ⟨lt_of_le_of_lt hu12 hm22.1, lt_of_lt_of_le hm11.2 hv12'⟩
      | top =>
        have hk2 : u₂.kind = .top := huk.symm.trans hk1
        have hvk2 : v₂.kind = .bottom := by cases h : v₂.kind <;> simp_all
        have hvk1 : v₁.kind = .bottom := hvk.trans hvk2
        have hlt22 : v₂.extreme < u₂.extreme := h22_ord.2 hk2
        have hv21_le : v₂.extreme ≤ v₁.extreme := by
          have h1 := hrange_v₁.1; rw [min_eq_right hlt22.le] at h1
          simpa only [LocalFractal.extreme, hvk1] using h1
        have hm11 := h11.2.2.2.2.1
        have hm22 := h22.2.2.2.2.1
        simp only [hk1, hk2, reduceCtorEq, ↓reduceIte, Bar.strictUp] at hm11 hm22 ⊢
        have hu21 : u₂.middle.range.hi ≤ u₁.middle.range.hi := by
          simpa only [LocalFractal.extreme, hk1, hk2] using hu_ord.2 hk1
        have hv21' : v₂.middle.range.lo ≤ v₁.middle.range.lo := by
          simpa only [LocalFractal.extreme, hvk1, hvk2] using hv21_le
        exact ⟨lt_of_le_of_lt hv21' hm11.1, lt_of_lt_of_le hm22.2 hu21⟩
    · intro hdisj
      have hd11 := h11.2.2.2.2.2.1 hdisj
      have hd22 := h22.2.2.2.2.2.1 hdisj
      cases hk1 : u₁.kind with
      | bottom =>
        have hk2 : u₂.kind = .bottom := huk.symm.trans hk1
        have hvk2 : v₂.kind = .top := by cases h : v₂.kind <;> simp_all
        have hvk1 : v₁.kind = .top := hvk.trans hvk2
        have hlt22 : u₂.extreme < v₂.extreme := h22_ord.1 hk2
        have hv12_le : v₁.extreme ≤ v₂.extreme := by
          have h2 := hrange_v₁.2; rw [max_eq_right hlt22.le] at h2
          simpa only [LocalFractal.extreme, hvk1] using h2
        simp only [hk1, hk2, ↓reduceIte, Bar.strictUp] at hd11 hd22 ⊢
        have hu12 : u₁.range.lo ≤ u₂.range.lo := by
          rw [localFractal_range_lo_of_bottom hk1, localFractal_range_lo_of_bottom hk2]
          exact hu_ord.1 hk1
        have hv12' : v₁.range.hi ≤ v₂.range.hi := by
          rw [localFractal_range_hi_of_top hvk1, localFractal_range_hi_of_top hvk2]
          exact hv12_le
        exact ⟨lt_of_le_of_lt hu12 hd22.1, lt_of_lt_of_le hd11.2 hv12'⟩
      | top =>
        have hk2 : u₂.kind = .top := huk.symm.trans hk1
        have hvk2 : v₂.kind = .bottom := by cases h : v₂.kind <;> simp_all
        have hvk1 : v₁.kind = .bottom := hvk.trans hvk2
        have hlt22 : v₂.extreme < u₂.extreme := h22_ord.2 hk2
        have hv21_le : v₂.extreme ≤ v₁.extreme := by
          have h1 := hrange_v₁.1; rw [min_eq_right hlt22.le] at h1
          simpa only [LocalFractal.extreme, hvk1] using h1
        simp only [hk1, hk2, reduceCtorEq, ↓reduceIte, Bar.strictUp] at hd11 hd22 ⊢
        have hu21 : u₂.range.hi ≤ u₁.range.hi := by
          rw [localFractal_range_hi_of_top hk1, localFractal_range_hi_of_top hk2]
          exact hu_ord.2 hk1
        have hv21' : v₂.range.lo ≤ v₁.range.lo := by
          rw [localFractal_range_lo_of_bottom hvk1, localFractal_range_lo_of_bottom hvk2]
          exact hv21_le
        exact ⟨lt_of_le_of_lt hv21' hd11.1, lt_of_lt_of_le hd22.2 hu21⟩
    · rw [List.all_eq_true]
      intro k hk
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
      have hj_lt : j < v₂.center - u₁.center + 1 := by
        have := List.length_take_le (v₂.center - u₁.center + 1) (bs.drop u₁.center); omega
      have hj_drop : j < (bs.drop u₁.center).length := by
        have := List.length_take_le' (v₂.center - u₁.center + 1) (bs.drop u₁.center); omega
      have hidx_lt : u₁.center + j < bs.length := by rw [List.length_drop] at hj_drop; omega
      have hget1 : ((bs.drop u₁.center).take (v₂.center - u₁.center + 1))[j] = bs[u₁.center + j] := by
        rw [List.getElem_take, List.getElem_drop]
      rw [hget1]
      by_cases hge : u₂.center ≤ u₁.center + j
      · have hmem22 : bs[u₁.center + j] ∈ (bs.drop u₂.center).take (v₂.center - u₂.center + 1) := by
          have hsub_lt : (u₁.center + j - u₂.center) < v₂.center - u₂.center + 1 := by
            simp only [LocalFractal.center] at *; omega
          have hdrop_len : u₁.center + j - u₂.center < (bs.drop u₂.center).length := by
            rw [List.length_drop]; omega
          have htake_len : u₁.center + j - u₂.center < ((bs.drop u₂.center).take (v₂.center - u₂.center + 1)).length := by
            rw [List.length_take]; omega
          have hget22 : ((bs.drop u₂.center).take (v₂.center - u₂.center + 1))[u₁.center + j - u₂.center] = bs[u₁.center + j] := by
            rw [List.getElem_take, List.getElem_drop]; congr 1; omega
          rw [← hget22]; exact List.getElem_mem htake_len
        have hall22 := List.all_eq_true.mp h22.2.2.2.2.2.2 bs[u₁.center + j] hmem22
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hall22 ⊢
        have hmin_le : min u₁.extreme v₂.extreme ≤ min u₂.extreme v₂.extreme := by
          cases hk1 : u₁.kind with
          | bottom =>
            have hk2 : u₂.kind = .bottom := huk.symm.trans hk1
            have hlt22 := h22_ord.1 hk2
            have hu12 := hu_ord.1 hk1
            rw [min_eq_left (le_trans hu12 hlt22.le), min_eq_left hlt22.le]; exact hu12
          | top =>
            have hk2 : u₂.kind = .top := huk.symm.trans hk1
            have hlt22 := h22_ord.2 hk2
            have hu21 := hu_ord.2 hk1
            rw [min_eq_right (le_trans hlt22.le hu21), min_eq_right hlt22.le]
        have hmax_le : max u₂.extreme v₂.extreme ≤ max u₁.extreme v₂.extreme := by
          cases hk1 : u₁.kind with
          | bottom =>
            have hk2 : u₂.kind = .bottom := huk.symm.trans hk1
            have hlt22 := h22_ord.1 hk2
            have hu12 := hu_ord.1 hk1
            rw [max_eq_right hlt22.le, max_eq_right (le_trans hu12 hlt22.le)]
          | top =>
            have hk2 : u₂.kind = .top := huk.symm.trans hk1
            have hlt22 := h22_ord.2 hk2
            have hu21 := hu_ord.2 hk1
            rw [max_eq_left hlt22.le, max_eq_left (le_trans hlt22.le hu21)]; exact hu21
        exact ⟨le_trans hmin_le hall22.1, le_trans hall22.2 hmax_le⟩
      · have hj_le_v1 : j < v₁.center - u₁.center + 1 := by
          simp only [LocalFractal.center] at *; omega
        have htake_len : j < ((bs.drop u₁.center).take (v₁.center - u₁.center + 1)).length := by
          rw [List.length_take]; omega
        have hget11 : ((bs.drop u₁.center).take (v₁.center - u₁.center + 1))[j] = bs[u₁.center + j] := by
          rw [List.getElem_take, List.getElem_drop]
        have hmem11 : bs[u₁.center + j] ∈ (bs.drop u₁.center).take (v₁.center - u₁.center + 1) := by
          rw [← hget11]; exact List.getElem_mem htake_len
        have hall11 := List.all_eq_true.mp h11.2.2.2.2.2.2 bs[u₁.center + j] hmem11
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hall11 ⊢
        have hmin_le : min u₁.extreme v₂.extreme ≤ min u₁.extreme v₁.extreme := by
          cases hk1 : u₁.kind with
          | bottom =>
            have hk2 : u₂.kind = .bottom := huk.symm.trans hk1
            have hlt22 := h22_ord.1 hk2
            have hlt11 := h11_ord.1 hk1
            have hu12 := hu_ord.1 hk1
            rw [min_eq_left (le_trans hu12 hlt22.le), min_eq_left hlt11.le]
          | top =>
            have hk2 : u₂.kind = .top := huk.symm.trans hk1
            have hvk2 : v₂.kind = .bottom := by cases h : v₂.kind <;> simp_all
            have hvk1 : v₁.kind = .bottom := hvk.trans hvk2
            have hlt22 := h22_ord.2 hk2
            have hlt11 := h11_ord.2 hk1
            have hu21 := hu_ord.2 hk1
            have hv21_le : v₂.extreme ≤ v₁.extreme := by
              have h1 := hrange_v₁.1; rw [min_eq_right hlt22.le] at h1
              simpa only [LocalFractal.extreme, hvk1] using h1
            rw [min_eq_right (le_trans hlt22.le hu21), min_eq_right hlt11.le]; exact hv21_le
        have hmax_le : max u₁.extreme v₁.extreme ≤ max u₁.extreme v₂.extreme := by
          cases hk1 : u₁.kind with
          | bottom =>
            have hk2 : u₂.kind = .bottom := huk.symm.trans hk1
            have hvk2 : v₂.kind = .top := by cases h : v₂.kind <;> simp_all
            have hvk1 : v₁.kind = .top := hvk.trans hvk2
            have hlt22 := h22_ord.1 hk2
            have hlt11 := h11_ord.1 hk1
            have hu12 := hu_ord.1 hk1
            have hv12_le : v₁.extreme ≤ v₂.extreme := by
              have h2 := hrange_v₁.2; rw [max_eq_right hlt22.le] at h2
              simpa only [LocalFractal.extreme, hvk1] using h2
            rw [max_eq_right hlt11.le, max_eq_right (le_trans hu12 hlt22.le)]; exact hv12_le
          | top =>
            have hk2 : u₂.kind = .top := huk.symm.trans hk1
            have hlt22 := h22_ord.2 hk2
            have hlt11 := h11_ord.2 hk1
            have hu21 := hu_ord.2 hk1
            rw [max_eq_left hlt11.le, max_eq_left (le_trans hlt22.le hu21)]
        exact ⟨le_trans hmin_le hall11.1, le_trans hall11.2 hmax_le⟩

/-- 节点 `a`（紧邻前驱 `prior`，紧邻后继 `b`）无 `prepend` 且无 `replace`（在 `preferEarlier` 下）。 -/
private def NoPrependReplaceAt (e : LocalFractal P → LocalFractal P → Bool)
    (allP : List (LocalFractal P)) (prior : Option (LocalFractal P)) (a b : LocalFractal P) : Prop :=
  (prior = none → (a :: allP).findSome? (fun x =>
    if penPivots.equalExtreme x a && e x b then (allP.find? (e · x)).map (·, x) else none) = none) ∧
  (allP.find? (fun x => penPivots.preferPivot .preferEarlier x a && prior.all (e · x) && e x b) = none)

/-- 节点 `a` 在 `preferEarlier` 下无 `prepend`、无 `replace` 且 `(a, b)` 间无 `insertions`。 -/
private def NoLocalRepairAt (e : LocalFractal P → LocalFractal P → Bool)
    (allP : List (LocalFractal P)) (prior : Option (LocalFractal P)) (a b : LocalFractal P) : Prop :=
  NoPrependReplaceAt e allP prior a b ∧
  (let interior := allP.filter (fun x => decide (a.first < x.first) && decide (x.first < b.first))
   interior.findSome? (fun x => if e a x then (interior.find? (fun y => e x y && e y b)).map (x, ·) else none) = none)

/-- 锁定前缀：除末节点只要求无 `prepend`/`replace` 外，其余节点满足 `NoLocalRepairAt`。 -/
private def PrefixLocked (e : LocalFractal P → LocalFractal P → Bool)
    (allP : List (LocalFractal P)) (prior : Option (LocalFractal P)) :
    List (LocalFractal P) → LocalFractal P → Prop
  | [], _ => True
  | [l], r0 => NoPrependReplaceAt e allP prior l r0
  | l :: l' :: ls, r0 => NoLocalRepairAt e allP prior l l' ∧ PrefixLocked e allP (some l) (l' :: ls) r0

private theorem noPrependReplaceAt_shrink_right {policy : InitIncludePolicy} {raw : List (Bar P)}
    {r : PenRule} {bs : List (MergedBar P)} (hnorm : klineNormalize policy raw = bs)
    {prior : Option (LocalFractal P)} {a b b' : LocalFractal P}
    (hb : b ∈ scanLocalFractals bs) (hb' : b' ∈ scanLocalFractals bs)
    (hbk : b'.kind = b.kind) (hab' : ValidPenPair r bs a b') (hab : ValidPenPair r bs a b)
    (hb_le : b'.first ≤ b.first)
    (hno : NoPrependReplaceAt (fun x y => decide (ValidPenPair r bs x y)) (scanLocalFractals bs) prior a b) :
    NoPrependReplaceAt (fun x y => decide (ValidPenPair r bs x y)) (scanLocalFractals bs) prior a b' := by
  set allP := scanLocalFractals bs
  set e : LocalFractal P → LocalFractal P → Bool := fun x y => decide (ValidPenPair r bs x y)
  have ha_b'_le : a.first ≤ b'.first := by have := hab'.2.1; omega
  constructor
  · intro hpi
    have h1 := list_findSome?_eq_none_iff_r2.mp (hno.1 hpi)
    apply list_findSome?_eq_none_iff_r2.mpr
    intro x hx_mem
    by_cases hcond : (penPivots.equalExtreme x a && e x b') = true
    · obtain ⟨hxa, hxb'⟩ := Bool.and_eq_true _ _ |>.mp hcond
      have hxb : e x b = true := decide_eq_true (validPenPair_bridge_left_or_better hnorm hb' hb hbk
        ha_b'_le hb_le (of_decide_eq_true hxb') hab (Or.inl hxa))
      have h1x := h1 x hx_mem
      simp only [hxa, hxb, Bool.and_self, ↓reduceIte] at h1x
      simp only [hcond, ↓reduceIte, h1x]
    · simp [hcond]
  · have h2 := list_find?_eq_none_iff_r2.mp hno.2
    apply list_find?_eq_none_iff_r2.mpr
    intro x hx_all
    by_cases hcond : (penPivots.preferPivot .preferEarlier x a && prior.all (e · x) && e x b') = true
    · exfalso
      obtain ⟨h1, hxb'⟩ := Bool.and_eq_true _ _ |>.mp hcond
      obtain ⟨hpref, hpr_x⟩ := Bool.and_eq_true _ _ |>.mp h1
      have hxb'_vp : ValidPenPair r bs x b' := of_decide_eq_true hxb'
      have hu_rel : penPivots.equalExtreme x a = true ∨ (penPivots.betterExtreme x a = true ∧ x.first ≤ a.first) := by
        simp only [penPivots.preferPivot, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at hpref
        rcases hpref with hbet | ⟨heq, _⟩
        · by_cases hxa_le : x.first ≤ a.first
          · exact Or.inr ⟨hbet, hxa_le⟩
          · exfalso
            have hx_b'_le : x.first ≤ b'.first := by have := hxb'_vp.2.1; omega
            have hnb := validPenPair_not_better_left_between hab' hx_all (by omega) hx_b'_le
            simp [hnb] at hbet
        · exact Or.inl heq
      have hxb : e x b = true := decide_eq_true (validPenPair_bridge_left_or_better hnorm hb' hb hbk
        ha_b'_le hb_le hxb'_vp hab hu_rel)
      have h2x := h2 x hx_all
      simp [hpref, hpr_x, hxb] at h2x
    · exact Bool.eq_false_iff.mpr hcond

private theorem prefixLocked_shrink_right {policy : InitIncludePolicy} {raw : List (Bar P)}
    {r : PenRule} {bs : List (MergedBar P)} (hnorm : klineNormalize policy raw = bs)
    (locked : List (LocalFractal P)) (prior : Option (LocalFractal P)) {b b' : LocalFractal P}
    (hb : b ∈ scanLocalFractals bs) (hb' : b' ∈ scanLocalFractals bs)
    (hbk : b'.kind = b.kind) (hb_le : b'.first ≤ b.first)
    (hlast_edge : ∀ l, locked.getLast? = some l → ValidPenPair r bs l b' ∧ ValidPenPair r bs l b)
    (hpl : PrefixLocked (fun x y => decide (ValidPenPair r bs x y)) (scanLocalFractals bs) prior locked b) :
    PrefixLocked (fun x y => decide (ValidPenPair r bs x y)) (scanLocalFractals bs) prior locked b' := by
  induction locked generalizing prior with
  | nil => trivial
  | cons l ls ih =>
    cases ls with
    | nil =>
      obtain ⟨hlb', hlb⟩ := hlast_edge l (by simp)
      exact noPrependReplaceAt_shrink_right hnorm hb hb' hbk hlb' hlb hb_le hpl
    | cons l' ls' =>
      refine ⟨hpl.1, ih (some l) ?_ hpl.2⟩
      intro x hx
      exact hlast_edge x (by simpa [List.getLast?_cons_cons] using hx)

/-- 锁定前缀下的一步 `penRepair .preferEarlier`：要么在末锁定节点与 `r0` 之间插入 `(v₁, v₂)`，
要么跳过整个锁定前缀直接递归到 `r0 :: tail`。 -/
private theorem penRepair_on_prefixLocked (e : LocalFractal P → LocalFractal P → Bool)
    (allP : List (LocalFractal P)) :
    ∀ (locked : List (LocalFractal P)) (prior : Option (LocalFractal P))
      (r0 : LocalFractal P) (tail ys : List (LocalFractal P)),
      PrefixLocked e allP prior locked r0 →
      penPivots.penRepair .preferEarlier e allP prior (locked ++ r0 :: tail) = some ys →
      (∃ l_last init v₁ v₂, locked = init ++ [l_last] ∧
        ys = locked ++ v₁ :: v₂ :: r0 :: tail ∧
        v₁ ∈ allP ∧ v₂ ∈ allP ∧
        l_last.first < v₁.first ∧ v₁.first < r0.first ∧
        l_last.first < v₂.first ∧ v₂.first < r0.first ∧
        e l_last v₁ = true ∧ e v₁ v₂ = true ∧ e v₂ r0 = true) ∨
      (∃ ys', penPivots.penRepair .preferEarlier e allP (locked.getLast?.or prior) (r0 :: tail) = some ys' ∧
        ys = locked ++ ys' ∧
        (∀ l_last, locked.getLast? = some l_last → NoLocalRepairAt e allP (locked.dropLast.getLast?.or prior) l_last r0)) := by
  intro locked
  induction locked with
  | nil =>
    intro prior r0 tail ys _ hrep
    right
    exact ⟨ys, by simpa using hrep, by simp, fun _ h => by simp at h⟩
  | cons l ls ih =>
    intro prior r0 tail ys hpl hrep
    cases ls with
    | nil =>
      simp only [List.singleton_append] at hrep
      unfold penPivots.penRepair at hrep
      dsimp only at hrep
      have hprep : (if prior.isNone then (l :: allP).findSome? (fun x =>
          if penPivots.equalExtreme x l && (r0 :: tail).head?.all (e x ·) then (allP.find? (e · x)).map (·, x) else none) else none) = none := by
        cases hpi : prior with
        | none => simpa using hpl.1 hpi
        | some _ => rfl
      have happ : (if (r0 :: tail).head?.isNone then (l :: allP).findSome? (fun x =>
          if penPivots.equalExtreme x l && prior.all (e · x) then (allP.find? (e x ·)).map (x, ·) else none) else none) = none := rfl
      have hrep0 : allP.find? (fun x => penPivots.preferPivot .preferEarlier x l && prior.all (e · x) &&
          (r0 :: tail).head?.all (e x ·)) = none := by
        simpa using hpl.2
      rw [hprep, happ, hrep0] at hrep
      dsimp only at hrep
      cases hins : ((r0 :: tail).head?.bind fun b =>
          let interior := allP.filter (fun x => decide (l.first < x.first) && decide (x.first < b.first))
          interior.findSome? fun x => if e l x then (interior.find? (fun y => e x y && e y b)).map (x, ·) else none) with
      | some uv =>
        rw [hins] at hrep
        cases Option.some.inj hrep
        simp only [List.head?_cons, Option.bind_some] at hins
        obtain ⟨x, hx_int, hfx⟩ := list_findSome?_eq_some_mem_r2 hins
        obtain ⟨hx_all, hx_flt⟩ := List.mem_filter.mp hx_int
        obtain ⟨hlx, hxr⟩ := Bool.and_eq_true _ _ |>.mp hx_flt
        split at hfx
        · rename_i helx
          simp only [Option.map_eq_some_iff] at hfx
          obtain ⟨y, hy_find, hxy⟩ := hfx
          obtain ⟨hy_int, hy_cond⟩ := list_find?_eq_some_mem_r2 hy_find
          obtain ⟨hy_all, hy_flt⟩ := List.mem_filter.mp hy_int
          obtain ⟨hly, hyr⟩ := Bool.and_eq_true _ _ |>.mp hy_flt
          obtain ⟨hexy, heyr⟩ := Bool.and_eq_true _ _ |>.mp hy_cond
          have hu_eq : uv.1 = x := congrArg Prod.fst hxy.symm
          have hv_eq : uv.2 = y := congrArg Prod.snd hxy.symm
          left
          refine ⟨l, [], uv.1, uv.2, rfl, rfl, hu_eq ▸ hx_all, hv_eq ▸ hy_all,
            hu_eq ▸ of_decide_eq_true hlx, hu_eq ▸ of_decide_eq_true hxr,
            hv_eq ▸ of_decide_eq_true hly, hv_eq ▸ of_decide_eq_true hyr,
            hu_eq ▸ helx, hu_eq ▸ hv_eq ▸ hexy, hv_eq ▸ heyr⟩
        · cases hfx
      | none =>
        rw [hins] at hrep
        simp only [Option.map_eq_some_iff] at hrep
        obtain ⟨ys', hrep', rfl⟩ := hrep
        right
        refine ⟨ys', hrep', rfl, ?_⟩
        intro l' hl'
        have hll' : l = l' := by simpa using hl'
        subst l'
        exact ⟨hpl, by simpa using hins⟩
    | cons l' ls' =>
      simp only [List.cons_append] at hrep
      unfold penPivots.penRepair at hrep
      dsimp only at hrep
      have hprep : (if prior.isNone then (l :: allP).findSome? (fun x =>
          if penPivots.equalExtreme x l && (l' :: (ls' ++ r0 :: tail)).head?.all (e x ·) then (allP.find? (e · x)).map (·, x) else none) else none) = none := by
        cases hpi : prior with
        | none => simpa using hpl.1.1.1 hpi
        | some _ => rfl
      have happ : (if (l' :: (ls' ++ r0 :: tail)).head?.isNone then (l :: allP).findSome? (fun x =>
          if penPivots.equalExtreme x l && prior.all (e · x) then (allP.find? (e x ·)).map (x, ·) else none) else none) = none := rfl
      have hrep0 : allP.find? (fun x => penPivots.preferPivot .preferEarlier x l && prior.all (e · x) &&
          (l' :: (ls' ++ r0 :: tail)).head?.all (e x ·)) = none := by
        simpa using hpl.1.1.2
      have hins0 : ((l' :: (ls' ++ r0 :: tail)).head?.bind fun b =>
          let interior := allP.filter (fun x => decide (l.first < x.first) && decide (x.first < b.first))
          interior.findSome? fun x => if e l x then (interior.find? (fun y => e x y && e y b)).map (x, ·) else none) = none := by
        simpa using hpl.1.2
      rw [hprep, happ, hrep0, hins0] at hrep
      simp only [Option.map_eq_some_iff] at hrep
      obtain ⟨ys₁, hrep₁, rfl⟩ := hrep
      rcases ih (some l) r0 tail ys₁ hpl.2 hrep₁ with
        ⟨l_last, init, v₁, v₂, hls_eq, hys₁_eq, hv1, hv2, h1, h2, h3, h4, h5, h6, h7⟩ |
        ⟨ys', hrep', hys₁_eq, hloc⟩
      · left
        exact ⟨l_last, l :: init, v₁, v₂, by simp [hls_eq], by simp [hys₁_eq], hv1, hv2, h1, h2, h3, h4, h5, h6, h7⟩
      · right
        have hgl_eq : (l :: l' :: ls').getLast?.or prior = (l' :: ls').getLast?.or (some l) := by
          obtain ⟨z, hz⟩ : ∃ z, (l' :: ls').getLast? = some z :=
            ⟨(l' :: ls').getLast (by simp), List.getLast?_eq_some_getLast (by simp)⟩
          simp [List.getLast?_cons_cons, hz]
        refine ⟨ys', by rw [hgl_eq]; exact hrep', by simp [hys₁_eq], ?_⟩
        intro l_last hl_last
        have hl_last' : (l' :: ls').getLast? = some l_last := by simpa [List.getLast?_cons_cons] using hl_last
        have hres := hloc l_last hl_last'
        have hdl_eq : (l :: l' :: ls').dropLast.getLast?.or prior = (l' :: ls').dropLast.getLast?.or (some l) := by
          cases ls' with
          | nil => simp
          | cons l2 ls2 =>
            obtain ⟨z, hz⟩ : ∃ z, (l' :: (l2 :: ls2).dropLast).getLast? = some z :=
              ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
            simp [List.dropLast_cons_of_ne_nil, List.getLast?_cons_cons, hz]
        rw [hdl_eq]
        exact hres

/-- 将一个新锁定节点追加到 `PrefixLocked` 末尾。 -/
private theorem prefixLocked_append_one (e : LocalFractal P → LocalFractal P → Bool)
    (allP : List (LocalFractal P)) :
    ∀ (locked : List (LocalFractal P)) (prior : Option (LocalFractal P)) (r0 r1 : LocalFractal P),
      PrefixLocked e allP prior locked r0 →
      (∀ l_last, locked.getLast? = some l_last → NoLocalRepairAt e allP (locked.dropLast.getLast?.or prior) l_last r0) →
      NoPrependReplaceAt e allP (locked.getLast?.or prior) r0 r1 →
      PrefixLocked e allP prior (locked ++ [r0]) r1 := by
  intro locked
  induction locked with
  | nil =>
    intro prior r0 r1 _ _ hno
    exact hno
  | cons l ls ih =>
    intro prior r0 r1 hpl hloc hno
    cases ls with
    | nil =>
      exact ⟨hloc l (by simp), hno⟩
    | cons l' ls' =>
      have hgl_eq : (l :: l' :: ls').getLast?.or prior = (l' :: ls').getLast?.or (some l) := by
        obtain ⟨z, hz⟩ : ∃ z, (l' :: ls').getLast? = some z :=
          ⟨(l' :: ls').getLast (by simp), List.getLast?_eq_some_getLast (by simp)⟩
        simp [List.getLast?_cons_cons, hz]
      refine ⟨hpl.1, ih (some l) r0 r1 hpl.2 ?_ (by rw [← hgl_eq]; exact hno)⟩
      intro l_last hl_last
      have hres := hloc l_last (by simpa [List.getLast?_cons_cons] using hl_last)
      have hdl_eq : (l :: l' :: ls').dropLast.getLast?.or prior = (l' :: ls').dropLast.getLast?.or (some l) := by
        cases ls' with
        | nil => simp
        | cons l2 ls2 =>
          obtain ⟨z, hz⟩ : ∃ z, (l' :: (l2 :: ls2).dropLast).getLast? = some z :=
            ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
          simp [List.dropLast_cons_of_ne_nil, List.getLast?_cons_cons, hz]
      rw [hdl_eq] at hres
      exact hres

/-- 带可选前驱下界的左影集合。 -/
private def InLeftShadowBounded (A : List (LocalFractal P)) (e : LocalFractal P → LocalFractal P → Bool)
    (lb : Option (LocalFractal P)) : List (LocalFractal P) → LocalFractal P → Prop
  | [] => fun _ => False
  | a :: rest =>
      ReachShadow A e (fun v => v ∈ A ∧ penPivots.equalExtreme v a = true ∧ v.first ≤ a.first ∧ lb.all (e · v) = true) rest

private theorem inLeftShadowBounded_none_iff (A : List (LocalFractal P)) (e : LocalFractal P → LocalFractal P → Bool)
    (l : List (LocalFractal P)) (y : LocalFractal P) :
    InLeftShadowBounded A e none l y ↔ InLeftShadow A e l y := by
  cases l with
  | nil => rfl
  | cons a rest =>
    simp only [InLeftShadowBounded, InLeftShadow, Option.all_none, and_true]

private theorem inLeftShadowBounded_self (A : List (LocalFractal P)) (e : LocalFractal P → LocalFractal P → Bool) :
    ∀ (l : List (LocalFractal P)) (lb : Option (LocalFractal P)) (p : LocalFractal P),
      l ⊆ A → l.IsChain (EdgeRel e) → l.getLast? = some p →
      (∀ h : l ≠ [], lb.all (e · (l.head h)) = true) →
      InLeftShadowBounded A e lb l p := by
  intro l lb p hsub hch hlast hlb
  cases l with
  | nil => simp at hlast
  | cons a rest =>
    suffices ∀ (xs : List (LocalFractal P)) (src : LocalFractal P → Prop) (q : LocalFractal P),
        xs ⊆ A → xs.IsChain (EdgeRel e) → xs.getLast? = some q →
        (∀ h : xs ≠ [], src (xs.head h)) →
        ReachShadow A e src xs.tail q by
      exact this (a :: rest) (fun v => v ∈ A ∧ penPivots.equalExtreme v a = true ∧ v.first ≤ a.first ∧ lb.all (e · v) = true)
        p hsub hch hlast (fun _ => ⟨hsub (by simp), by simp [penPivots.equalExtreme], le_rfl, hlb (by simp)⟩)
    intro xs
    induction xs with
    | nil => intro _ _ _ _ h _; simp at h
    | cons x xs' ihx =>
      intro src q hsub' hch' hlast' hsrc'
      cases xs' with
      | nil =>
        have hxq : x = q := by simpa using hlast'
        subst x; exact hsrc' (by simp)
      | cons y ys =>
        have hxy : e x y = true := (List.isChain_cons_cons.mp hch').1
        exact ihx (fun v => v ∈ A ∧ penPivots.equalExtreme v y = true ∧ v.first ≤ y.first ∧ ∃ u, src u ∧ e u v = true) q
          (fun u hu => hsub' (List.mem_cons_of_mem _ hu)) (List.isChain_cons_cons.mp hch').2 (by simpa using hlast')
          (fun _ => ⟨hsub' (by simp), by simp [penPivots.equalExtreme], le_rfl, x, hsrc' (by simp), hxy⟩)

private theorem reachShadow_replace_left {A : List (LocalFractal P)} {e : LocalFractal P → LocalFractal P → Bool}
    {src : LocalFractal P → Prop} :
    ∀ (l₁ : List (LocalFractal P)) (a a' : LocalFractal P) (l₂ : List (LocalFractal P)) (y : LocalFractal P),
      penPivots.equalExtreme a' a = true → a'.first ≤ a.first →
      ReachShadow A e src (l₁ ++ a' :: l₂) y →
      ReachShadow A e src (l₁ ++ a :: l₂) y := by
  intro l₁
  induction l₁ generalizing src with
  | nil =>
    intro a a' l₂ y heq hle hy
    simp only [List.nil_append, ReachShadow] at hy ⊢
    apply reachShadow_mono _ l₂ y hy
    intro v ⟨hv1, hv2, hv3, u, hu, huv⟩
    have hv_eq : penPivots.equalExtreme v a = true := by
      rw [equalExtreme_iff_r2] at hv2 heq ⊢
      exact ⟨hv2.1.trans heq.1, hv2.2.trans heq.2⟩
    exact ⟨hv1, hv_eq, le_trans hv3 hle, u, hu, huv⟩
  | cons x xs ih =>
    intro a a' l₂ y heq hle hy
    exact ih a a' l₂ y heq hle hy

private theorem inLeftShadowBounded_replace_left {A : List (LocalFractal P)} {e : LocalFractal P → LocalFractal P → Bool}
    {lb : Option (LocalFractal P)} :
    ∀ (l₁ : List (LocalFractal P)) (a a' : LocalFractal P) (l₂ : List (LocalFractal P)) (y : LocalFractal P),
      penPivots.equalExtreme a' a = true → a'.first ≤ a.first →
      InLeftShadowBounded A e lb (l₁ ++ a' :: l₂) y →
      InLeftShadowBounded A e lb (l₁ ++ a :: l₂) y := by
  intro l₁ a a' l₂ y heq hle hy
  cases l₁ with
  | nil =>
    simp only [List.nil_append, InLeftShadowBounded] at hy ⊢
    apply reachShadow_mono _ l₂ y hy
    intro v ⟨hv1, hv2, hv3, hv4⟩
    have hv_eq : penPivots.equalExtreme v a = true := by
      rw [equalExtreme_iff_r2] at hv2 heq ⊢
      exact ⟨hv2.1.trans heq.1, hv2.2.trans heq.2⟩
    exact ⟨hv1, hv_eq, le_trans hv3 hle, hv4⟩
  | cons x xs =>
    simp only [List.cons_append, InLeftShadowBounded] at hy ⊢
    exact reachShadow_replace_left xs a a' l₂ y heq hle hy

private theorem inLeftShadowBounded_of_insert {policy : InitIncludePolicy} {raw : List (Bar P)}
    {r : PenRule} {bs : List (MergedBar P)} (hnorm : klineNormalize policy raw = bs)
    {b v₁ v₂ r₁ : LocalFractal P} {tail : List (LocalFractal P)}
    (hb : b ∈ scanLocalFractals bs)
    (hbr1 : ValidPenPair r bs b r₁)
    {src : LocalFractal P → Prop} (hb_src : src b)
    (y : LocalFractal P)
    (hy : InLeftShadowBounded (scanLocalFractals bs) (fun u v => decide (ValidPenPair r bs u v)) (some b) (v₁ :: v₂ :: r₁ :: tail) y) :
    ReachShadow (scanLocalFractals bs) (fun u v => decide (ValidPenPair r bs u v)) src (r₁ :: tail) y := by
  set allP := scanLocalFractals bs
  set e : LocalFractal P → LocalFractal P → Bool := fun u v => decide (ValidPenPair r bs u v)
  simp only [InLeftShadowBounded, ReachShadow] at hy ⊢
  apply reachShadow_mono _ tail y hy
  intro y1 ⟨hy1_all, hy1_eq, hy1_le, u2, ⟨hu2_all, _, _, u1, ⟨_, _, _, hbu1⟩, hu12⟩, hu2_y1⟩
  have hbu1_vp : ValidPenPair r bs b u1 := of_decide_eq_true (by simpa [e] using hbu1)
  have hu12_vp : ValidPenPair r bs u1 u2 := of_decide_eq_true hu12
  have hu2y1_vp : ValidPenPair r bs u2 y1 := of_decide_eq_true hu2_y1
  have hbu2_le : b.first ≤ u2.first := by have := hbu1_vp.2.1; have := hu12_vp.2.1; omega
  have hbu2_kind : b.kind = u2.kind := by
    have h1 := hbu1_vp.1; have h2 := hu12_vp.1
    cases hb1 : b.kind <;> cases h1' : u1.kind <;> cases h2' : u2.kind <;> simp_all
  obtain ⟨hy1k, hy1e⟩ := (equalExtreme_iff_r2 y1 r₁).mp hy1_eq
  have hby1 : ValidPenPair r bs b y1 :=
    validPenPair_left_crossing hnorm hb hu2_all hbu2_kind hy1k hbu2_le hy1_le hy1e hbr1 hu2y1_vp
  exact ⟨hy1_all, hy1_eq, hy1_le, b, hb_src, decide_eq_true hby1⟩

private theorem inLeftShadowBounded_gt_lb {r : PenRule} {bs : List (MergedBar P)}
    {b : LocalFractal P} {l : List (LocalFractal P)} (hl : l ≠ []) (y : LocalFractal P)
    (hy : InLeftShadowBounded (scanLocalFractals bs) (fun u v => decide (ValidPenPair r bs u v)) (some b) l y) :
    b.first < y.first := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a rest =>
    suffices ∀ (xs : List (LocalFractal P)) (src : LocalFractal P → Prop) (q : LocalFractal P),
        (∀ u, src u → b.first < u.first) →
        ReachShadow (scanLocalFractals bs) (fun u v => decide (ValidPenPair r bs u v)) src xs q →
        b.first < q.first by
      apply this rest _ y _ hy
      intro u ⟨_, _, _, hbu⟩
      have hvp : ValidPenPair r bs b u := of_decide_eq_true (by simpa using hbu)
      have := hvp.2.1; omega
    intro xs
    induction xs with
    | nil => intro src q hsrc hq; exact hsrc q hq
    | cons x xs' ihx =>
      intro src q hsrc hq
      apply ihx _ q _ hq
      intro v ⟨_, _, _, u, hu, huv⟩
      have hvp : ValidPenPair r bs u v := of_decide_eq_true huv
      have := hsrc u hu; have := hvp.2.1; omega

/-- 在归一化 K 线列上，对 `tie = .preferEarlier`，`saturatePivots` 保持末端点落入折栈顶簇 `c_top`。 -/
private theorem penRepair_preferEarlier_tail_step {policy : InitIncludePolicy} {raw : List (Bar P)}
    {r : PenRule} {bs : List (MergedBar P)} (hnorm : klineNormalize policy raw = bs)
    {c_top prev : PenPivotCluster P} {below' : List (PenPivotCluster P)}
    (hst_inv : StackInv (scanLocalFractals bs) (fun x y => decide (ValidPenPair r bs x y)) (c_top :: prev :: below'))
    (htop_no_out : ∀ m ∈ c_top.first :: c_top.laterRev, ∀ w ∈ scanLocalFractals bs,
      decide (ValidPenPair r bs m.1 w) = false)
    (hmem_top : ∀ x ∈ scanLocalFractals bs, penPivots.equalExtreme x c_top.first.1 = true →
      (∃ u ∈ prev.first :: prev.laterRev, decide (ValidPenPair r bs u.1 x) = true) →
      ∃ m ∈ c_top.first :: c_top.laterRev, m.1 = x)
    (hbelow_cons_no_bet : ∀ u x, u ∈ prev.first :: prev.laterRev → x ∈ scanLocalFractals bs →
      decide (ValidPenPair r bs u.1 x) = true → penPivots.betterExtreme x c_top.first.1 = false)
    (pref : List (LocalFractal P)) (r0 : LocalFractal P) (rest_tl : List (LocalFractal P))
    (a : LocalFractal P) (lb : Option (LocalFractal P))
    (ma : LocalFractal P × List (LocalFractal P))
    (hma : ma ∈ c_top.first :: c_top.laterRev) (hma1 : ma.1 = a)
    (ha_eq_top : penPivots.equalExtreme a c_top.first.1 = true)
    (ha_mem : a ∈ scanLocalFractals bs)
    (hrest_sub : r0 :: rest_tl ⊆ scanLocalFractals bs)
    (hrest_a_ch : ((r0 :: rest_tl) ++ [a]).IsChain (EdgeRel (fun x y => decide (ValidPenPair r bs x y))))
    (hrest_ch : (r0 :: rest_tl).IsChain (EdgeRel (fun x y => decide (ValidPenPair r bs x y))))
    (hlb_ok : match lb with
      | none => pref = [] → ∀ r0', (r0 :: rest_tl).head? = some r0' → ∀ x ∈ scanLocalFractals bs,
          x.first ≤ r0'.first → penPivots.betterExtreme x r0' = false
      | some b => pref.getLast? = some b ∧ ∀ r0', (r0 :: rest_tl).head? = some r0' →
          PrefixLocked (fun x y => decide (ValidPenPair r bs x y)) (scanLocalFractals bs) none pref r0')
    (hsh_ok : ∀ y, InLeftShadowBounded (scanLocalFractals bs) (fun x y => decide (ValidPenPair r bs x y)) lb (r0 :: rest_tl) y →
      decide (ValidPenPair r bs y a) = true →
      ∃ u ∈ prev.first :: prev.laterRev, u.1.first ≤ y.first ∧ decide (ValidPenPair r bs u.1 a) = true)
    (prior_r : Option (LocalFractal P)) (ys_r : List (LocalFractal P))
    (hpr_eq : prior_r = pref.getLast?)
    (hpref_last : ∀ l_last, pref.getLast? = some l_last → ValidPenPair r bs l_last r0 ∧
      NoLocalRepairAt (fun x y => decide (ValidPenPair r bs x y)) (scanLocalFractals bs) pref.dropLast.getLast? l_last r0)
    (hpref_lock : PrefixLocked (fun x y => decide (ValidPenPair r bs x y)) (scanLocalFractals bs) none pref r0)
    (hrep_r : penPivots.penRepair .preferEarlier (fun x y => decide (ValidPenPair r bs x y)) (scanLocalFractals bs) prior_r ((r0 :: rest_tl) ++ [a]) = some ys_r) :
    let allP := scanLocalFractals bs
    let e : LocalFractal P → LocalFractal P → Bool := fun x y => decide (ValidPenPair r bs x y)
    (∃ m ∈ c_top.first :: c_top.laterRev, (pref ++ ys_r).getLast? = some m.1) ∧
    (∃ (pref' rest' : List (LocalFractal P)) (a' : LocalFractal P) (lb' : Option (LocalFractal P)),
      pref ++ ys_r = pref' ++ rest' ++ [a'] ∧
      rest' ≠ [] ∧
      (match lb' with
        | none => pref' = [] → ∀ r0', rest'.head? = some r0' → ∀ x ∈ allP, x.first ≤ r0'.first → penPivots.betterExtreme x r0' = false
        | some b => pref'.getLast? = some b ∧ ∀ r0', rest'.head? = some r0' → PrefixLocked e allP none pref' r0') ∧
      (∀ y, InLeftShadowBounded allP e lb' rest' y → e y a' = true →
        ∃ u ∈ prev.first :: prev.laterRev, u.1.first ≤ y.first ∧ e u.1 a' = true)) := by
  intro allP e
  suffices ∀ (cur done : List (LocalFractal P)) (out : List (LocalFractal P)),
      r0 :: rest_tl = done ++ cur →
      PrefixLocked e allP none (pref ++ done) ((cur ++ [a]).head (by simp)) →
      (∀ l_last, (pref ++ done).getLast? = some l_last →
        ValidPenPair r bs l_last ((cur ++ [a]).head (by simp)) ∧
        NoLocalRepairAt e allP (pref ++ done).dropLast.getLast? l_last ((cur ++ [a]).head (by simp))) →
      penPivots.penRepair .preferEarlier e allP (pref ++ done).getLast? (cur ++ [a]) = some out →
      (∃ m ∈ c_top.first :: c_top.laterRev, (pref ++ done ++ out).getLast? = some m.1) ∧
      (∃ (pref' rest' : List (LocalFractal P)) (a' : LocalFractal P) (lb' : Option (LocalFractal P)),
        pref ++ done ++ out = pref' ++ rest' ++ [a'] ∧
        rest' ≠ [] ∧
        (match lb' with
          | none => pref' = [] → ∀ r0', rest'.head? = some r0' → ∀ x ∈ allP, x.first ≤ r0'.first → penPivots.betterExtreme x r0' = false
          | some b => pref'.getLast? = some b ∧ ∀ r0', rest'.head? = some r0' → PrefixLocked e allP none pref' r0') ∧
        (∀ y, InLeftShadowBounded allP e lb' rest' y → e y a' = true →
          ∃ u ∈ prev.first :: prev.laterRev, u.1.first ≤ y.first ∧ e u.1 a' = true)) by
    have h := this (r0 :: rest_tl) [] ys_r (by simp only [List.nil_append])
      (by simpa only [List.append_nil, List.cons_append, List.head_cons] using hpref_lock)
      (by simpa only [List.append_nil, List.cons_append, List.head_cons] using hpref_last)
      (by simpa only [List.append_nil, hpr_eq] using hrep_r)
    simpa only [List.append_nil] using h
  intro cur
  induction cur with
  | nil =>
    -- Reached `[a]`! `r0 :: rest_tl = done`, so `p := done.getLast` is in `InLeftShadowBounded`!
    intro done out hdone_eq hpl_d hlast_d hrep_a
    have hdone_ne : done ≠ [] := by intro h; rw [h, List.append_nil] at hdone_eq; cases hdone_eq
    obtain ⟨d_init, p, hdone_snoc⟩ : ∃ d_init p, done = d_init ++ [p] :=
      ⟨done.dropLast, done.getLast hdone_ne, (List.dropLast_append_getLast hdone_ne).symm⟩
    have hp_last : (pref ++ done).getLast? = some p := by
      rw [hdone_snoc, ← List.append_assoc, List.getLast?_append_of_ne_nil _ (by simp)]; simp
    have hp_mem : p ∈ allP := hrest_sub (by rw [hdone_eq, hdone_snoc]; simp)
    have hpa_vp : ValidPenPair r bs p a := (hlast_d p hp_last).1
    have hp_sh : InLeftShadowBounded allP e lb (r0 :: rest_tl) p := by
      apply inLeftShadowBounded_self allP e (r0 :: rest_tl) lb p hrest_sub hrest_ch
      · rw [hdone_eq, List.append_nil, hdone_snoc, List.getLast?_append_of_ne_nil _ (by simp)]; simp
      · intro _
        cases lb with
        | none => rfl
        | some b =>
          have hpb : pref.getLast? = some b := hlb_ok.1
          have hbr0 : ValidPenPair r bs b r0 := (hpref_last b hpb).1
          exact decide_eq_true hbr0
    obtain ⟨u_p, hu_p, hup_le, hupa⟩ := hsh_ok p hp_sh (decide_eq_true hpa_vp)
    have hu_p_all : u_p.1 ∈ allP := (hst_inv prev (by simp) u_p hu_p).1
    -- `append` at `[a]` is impossible!
    have happ_none : (if ([] : List (LocalFractal P)).head?.isNone then (a :: allP).findSome? (fun x =>
        if penPivots.equalExtreme x a && (pref ++ done).getLast?.all (e · x) then
          (allP.find? (e x ·)).map (x, ·)
        else none) else none) = none := by
      simp only [List.head?_nil, Option.isNone_none, ↓reduceIte]
      apply list_findSome?_eq_none_iff_r2.mpr
      intro x hx_mem
      have hx_all : x ∈ allP := by rcases List.mem_cons.mp hx_mem with rfl | h <;> assumption
      by_cases hcond : (penPivots.equalExtreme x a && (pref ++ done).getLast?.all (e · x)) = true
      · simp only [hcond, ↓reduceIte]
        obtain ⟨hxa, hpr_x⟩ := Bool.and_eq_true _ _ |>.mp hcond
        have hpx : ValidPenPair r bs p x := of_decide_eq_true (by simpa [hp_last, e] using hpr_x)
        have hux : ValidPenPair r bs u_p.1 x :=
          validPenPair_pullback_left hnorm hu_p_all hp_mem ha_mem hx_all hup_le (of_decide_eq_true hupa) hpa_vp hpx (Or.inl hxa)
        have hxeq_top : penPivots.equalExtreme x c_top.first.1 = true := by
          rw [equalExtreme_iff_r2] at hxa ha_eq_top ⊢; exact ⟨hxa.1.trans ha_eq_top.1, hxa.2.trans ha_eq_top.2⟩
        obtain ⟨mx, hmx, hmx1⟩ := hmem_top x hx_all hxeq_top ⟨u_p, hu_p, decide_eq_true hux⟩
        have hfz : allP.find? (e x ·) = none :=
          list_find?_eq_none_iff_r2.mpr (fun w hw => hmx1 ▸ htop_no_out mx hmx w hw)
        rw [hfz]; rfl
      · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte]
    simp only [List.nil_append] at hrep_a
    unfold penPivots.penRepair at hrep_a
    dsimp only at hrep_a
    have hprep_none : (if (pref ++ done).getLast?.isNone then (a :: allP).findSome? (fun x =>
        if penPivots.equalExtreme x a && ([] : List (LocalFractal P)).head?.all (e x ·) then
          (allP.find? (e · x)).map (·, x) else none) else none) = none := by
      simp [hp_last]
    rw [hprep_none, happ_none] at hrep_a
    dsimp only at hrep_a
    split at hrep_a
    · -- `replace` at `a` -> `[a']`!
      rename_i _ a' hfind
      cases Option.some.inj hrep_a
      obtain ⟨ha'_all, hcond⟩ := list_find?_eq_some_mem_r2 hfind
      obtain ⟨h1, _⟩ := Bool.and_eq_true _ _ |>.mp hcond
      obtain ⟨hpref_a', hpr_a'⟩ := Bool.and_eq_true _ _ |>.mp h1
      have hpa' : ValidPenPair r bs p a' := of_decide_eq_true (by simpa [hp_last, e] using hpr_a')
      have ha'a_or : penPivots.equalExtreme a' a = true ∨ penPivots.betterExtreme a' a = true := by
        simp only [penPivots.preferPivot, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at hpref_a'
        rcases hpref_a' with hbet | ⟨heq, _⟩
        · exact Or.inr hbet
        · exact Or.inl heq
      have hua' : ValidPenPair r bs u_p.1 a' :=
        validPenPair_pullback_left hnorm hu_p_all hp_mem ha_mem ha'_all hup_le (of_decide_eq_true hupa) hpa_vp hpa' ha'a_or
      have hnbet_top := hbelow_cons_no_bet u_p a' hu_p ha'_all (decide_eq_true hua')
      have hnbet_a : penPivots.betterExtreme a' a = false := by
        by_contra hne
        have hb := Bool.eq_true_of_not_eq_false hne
        have hb' := betterExtreme_of_eq_right hb ha_eq_top
        simp [hnbet_top] at hb'
      have ha'a_eq : penPivots.equalExtreme a' a = true := by
        rcases ha'a_or with heq | hbet
        · exact heq
        · simp [hnbet_a] at hbet
      have ha'_lt : a'.first < a.first := by
        simp only [penPivots.preferPivot, hnbet_a, ↓reduceIte, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hpref_a'
        exact hpref_a'.2
      have ha'_eq_top : penPivots.equalExtreme a' c_top.first.1 = true := by
        rw [equalExtreme_iff_r2] at ha'a_eq ha_eq_top ⊢; exact ⟨ha'a_eq.1.trans ha_eq_top.1, ha'a_eq.2.trans ha_eq_top.2⟩
      obtain ⟨ma', hma', hma'1⟩ := hmem_top a' ha'_all ha'_eq_top ⟨u_p, hu_p, decide_eq_true hua'⟩
      refine ⟨⟨ma', hma', by rw [List.append_assoc, List.getLast?_append_of_ne_nil _ (by simp)]; simp [hma'1]⟩,
        pref, r0 :: rest_tl, a', lb, ?_, by simp, hlb_ok, ?_⟩
      · rw [hdone_eq, List.append_nil]
      · -- Check `(iv)` for `a'`: for any `y ∈ InLeftShadowBounded ... (r0 :: rest_tl)` with `e y a' = true`!
        intro y hy_sh hya'
        have hy_vp : ValidPenPair r bs y a' := of_decide_eq_true hya'
        -- Since `y ∈ InLeftShadowBounded` of `done = d_init ++ [p]`, `equalExtreme y p = true`!
        have hyp_eq : penPivots.equalExtreme y p = true := by
          have hdone_r : r0 :: rest_tl = d_init ++ [p] := by rw [hdone_eq, List.append_nil, hdone_snoc]
          cases d_init with
          | nil =>
            simp only [List.nil_append] at hdone_r
            rw [hdone_r] at hy_sh
            exact hy_sh.2.1
          | cons d0 ds =>
            simp only [List.cons_append] at hdone_r
            rw [hdone_r] at hy_sh
            simp only [InLeftShadowBounded] at hy_sh
            rw [reachShadow_append] at hy_sh
            exact hy_sh.2.1
        have hpa'_le : p.first ≤ a'.first := by have := hpa'.2.1; omega
        have hya_vp : ValidPenPair r bs y a :=
          validPenPair_bridge_left_or_better hnorm ha'_all ha_mem ((equalExtreme_iff_r2 a' a).mp ha'a_eq).1
            hpa'_le (le_of_lt ha'_lt) hy_vp hpa_vp (Or.inl hyp_eq)
        obtain ⟨uy, huy, huy_le, huy_a⟩ := hsh_ok y hy_sh (decide_eq_true hya_vp)
        have huy_all : uy.1 ∈ allP := (hst_inv prev (by simp) uy huy).1
        have hy_all : y ∈ allP := by
          have hdone_r : r0 :: rest_tl = d_init ++ [p] := by rw [hdone_eq, List.append_nil, hdone_snoc]
          cases d_init with
          | nil => simp only [List.nil_append] at hdone_r; rw [hdone_r] at hy_sh; exact hy_sh.1
          | cons d0 ds =>
            simp only [List.cons_append] at hdone_r; rw [hdone_r] at hy_sh
            simp only [InLeftShadowBounded] at hy_sh; rw [reachShadow_append] at hy_sh; exact hy_sh.1
        have huy_a' : ValidPenPair r bs uy.1 a' :=
          validPenPair_pullback_left hnorm huy_all hy_all ha_mem ha'_all huy_le
            (of_decide_eq_true huy_a) hya_vp hy_vp (Or.inl ha'a_eq)
        exact ⟨uy, huy, huy_le, decide_eq_true huy_a'⟩
    · simp [penPivots.penRepair] at hrep_a
  | cons c cs ih =>
    intro done out hdone_eq hpl_d hlast_d hrep_c
    simp only [List.cons_append] at hrep_c
    unfold penPivots.penRepair at hrep_c
    dsimp only at hrep_c
    have hc_mem : c ∈ allP := hrest_sub (by rw [hdone_eq]; simp)
    have hnext_head : ((cs ++ [a]).head (by simp)) = match cs with | [] => a | c' :: _ => c' := by
      cases cs <;> rfl
    have hc_next_vp : ValidPenPair r bs c ((cs ++ [a]).head (by simp)) := by
      have hch_d : ((done ++ c :: cs) ++ [a]).IsChain (EdgeRel e) := hdone_eq ▸ hrest_a_ch
      rw [List.append_assoc] at hch_d
      have hch_c : (c :: (cs ++ [a])).IsChain (EdgeRel e) := (List.isChain_append.mp hch_d).2.1
      cases hcs : cs with
      | nil =>
        rw [hcs] at hch_c; exact of_decide_eq_true (List.isChain_cons_cons.mp hch_c).1
      | cons c' cs' =>
        rw [hcs] at hch_c; exact of_decide_eq_true (List.isChain_cons_cons.mp hch_c).1
    split at hrep_c
    · -- `prepend` at `c`: only possible when `pref ++ done = []`, so `pref = []`, `done = []`, `c = r0`, `cs = rest_tl`, `lb = none`!
      rename_i _ _ q c' hprep
      cases Option.some.inj hrep_c
      have hpd_nil : pref ++ done = [] := by
        cases hpd : pref ++ done with
        | nil => rfl
        | cons z zs =>
          have hgl : (pref ++ done).getLast? = some ((z :: zs).getLast (by simp)) := by
            rw [hpd]; exact List.getLast?_eq_some_getLast (by simp)
          simp [hgl] at hprep
      have hpref_nil : pref = [] := (List.append_eq_nil_iff.mp hpd_nil).1
      have hdone_nil : done = [] := (List.append_eq_nil_iff.mp hpd_nil).2
      subst hpref_nil; subst hdone_nil
      have hcr0 : r0 = c := (List.cons.inj hdone_eq).1
      have hcsr : rest_tl = cs := (List.cons.inj hdone_eq).2
      subst c; subst cs
      have hlb_none : lb = none := by
        cases lb with
        | none => rfl
        | some b => exact absurd hlb_ok.1 (by simp)
      subst hlb_none
      simp only [List.nil_append, List.getLast?_nil, Option.isNone_none, ↓reduceIte] at hprep
      obtain ⟨x, hx_mem, hfx⟩ := list_findSome?_eq_some_mem_r2 hprep
      have hx_all : x ∈ allP := by rcases List.mem_cons.mp hx_mem with rfl | h <;> assumption
      split at hfx
      · rename_i hcond
        obtain ⟨hxr0, hx_nxt⟩ := Bool.and_eq_true _ _ |>.mp hcond
        simp only [Option.map_eq_some_iff] at hfx
        obtain ⟨_, _, hyx⟩ := hfx
        have hc'_eq : c' = x := congrArg Prod.snd hyx.symm
        subst c'
        refine ⟨⟨ma, hma, by rw [List.nil_append, List.nil_append, List.getLast?_cons_cons, ← List.cons_append, List.getLast?_append_of_ne_nil _ (by simp)]; simp [hma1]⟩,
          [q], x :: rest_tl, a, none, by simp, by simp, (fun h => by cases h), ?_⟩
        intro y hy_sh hya
        rw [inLeftShadowBounded_none_iff] at hy_sh
        cases rest_tl with
        | nil =>
          simp only [InLeftShadow, ReachShadow] at hy_sh
          obtain ⟨hy_all, hy_eq_x, _⟩ := hy_sh
          by_cases hyr0 : y.first ≤ r0.first
          · have hy_eq_r0 : penPivots.equalExtreme y r0 = true := by
              rw [equalExtreme_iff_r2] at hy_eq_x hxr0 ⊢; exact ⟨hy_eq_x.1.trans hxr0.1, hy_eq_x.2.trans hxr0.2⟩
            exact hsh_ok y (by rw [inLeftShadowBounded_none_iff]; exact ⟨hy_all, hy_eq_r0, hyr0⟩) hya
          · have hr0_sh : InLeftShadowBounded allP e none [r0] r0 :=
              ⟨hc_mem, by simp [penPivots.equalExtreme], le_rfl, rfl⟩
            obtain ⟨u, hu, hu_le, hua⟩ := hsh_ok r0 hr0_sh (decide_eq_true hc_next_vp)
            exact ⟨u, hu, le_trans hu_le (by omega), hua⟩
        | cons r1 rs =>
          have hhy : ReachShadow allP e (fun v => v ∈ allP ∧ penPivots.equalExtreme v r1 = true ∧ v.first ≤ r1.first ∧
              ∃ w, (w ∈ allP ∧ penPivots.equalExtreme w r0 = true ∧ w.first ≤ r0.first) ∧ e w v = true) rs y := by
            simp only [InLeftShadow, ReachShadow] at hy_sh
            apply reachShadow_mono _ rs y hy_sh
            intro v ⟨hv_all, hv_eq, hv_le, w, ⟨hw_all, hw_eq_x, _⟩, hwv⟩
            have hw_eq_r0 : penPivots.equalExtreme w r0 = true := by
              rw [equalExtreme_iff_r2] at hw_eq_x hxr0 ⊢; exact ⟨hw_eq_x.1.trans hxr0.1, hw_eq_x.2.trans hxr0.2⟩
            by_cases hwr0 : w.first ≤ r0.first
            · exact ⟨hv_all, hv_eq, hv_le, w, ⟨hw_all, hw_eq_r0, hwr0⟩, hwv⟩
            · obtain ⟨hwk, hwe⟩ := (equalExtreme_iff_r2 w r0).mp hw_eq_r0
              obtain ⟨hvk, hve⟩ := (equalExtreme_iff_r2 v r1).mp hv_eq
              have hr0v : ValidPenPair r bs r0 v :=
                validPenPair_left_crossing hnorm hc_mem hw_all hwk.symm hvk (by omega) hv_le hve hc_next_vp (of_decide_eq_true hwv)
              exact ⟨hv_all, hv_eq, hv_le, r0, ⟨hc_mem, by simp [penPivots.equalExtreme], le_rfl⟩, decide_eq_true hr0v⟩
          exact hsh_ok y (by rw [inLeftShadowBounded_none_iff]; exact hhy) hya
      · cases hfx
    · -- `append` impossible since `(cs ++ [a]).head?.isNone = false`
      rename_i _ _ _ _ happ _
      have hne : (cs ++ [a]) ≠ [] := by simp
      cases hcsa : cs ++ [a] with
      | nil => exact absurd hcsa hne
      | cons _ _ => rw [hcsa] at happ; simp at happ
    · rename_i hprep_none' happ_none'
      split at hrep_c
      · -- `replace` at `c` -> `x :: cs ++ [a]`!
        rename_i _ x hfind
        cases Option.some.inj hrep_c
        obtain ⟨hx_all, hcond⟩ := list_find?_eq_some_mem_r2 hfind
        obtain ⟨h1, hx_nxt⟩ := Bool.and_eq_true _ _ |>.mp hcond
        obtain ⟨hpref_x, hpr_x⟩ := Bool.and_eq_true _ _ |>.mp h1
        have hx_nxt_vp : ValidPenPair r bs x ((cs ++ [a]).head (by simp)) := by
          cases cs with
          | nil =>
            exact of_decide_eq_true (show e x a = true from by simpa only [List.nil_append, List.head?_cons, Option.all_some] using hx_nxt)
          | cons c' cs' =>
            exact of_decide_eq_true (show e x c' = true from by simpa only [List.cons_append, List.head?_cons, Option.all_some] using hx_nxt)
        -- Show `betterExtreme x c = false`!
        have hnbet_xc : penPivots.betterExtreme x c = false := by
          by_cases hxc_le : x.first ≤ c.first
          · cases hpd : (pref ++ done).getLast? with
            | some q =>
              have hqc : ValidPenPair r bs q c := (hlast_d q hpd).1
              have hqx : ValidPenPair r bs q x :=
                of_decide_eq_true (by rw [hpd] at hpr_x; simpa only [Option.all_some] using hpr_x)
              have hqx_le : q.first ≤ x.first := by have := hqx.2.1; omega
              exact validPenPair_not_better_right_between hqc hx_all hqx_le hxc_le
            | none =>
              have hpd_nil : pref ++ done = [] := List.getLast?_eq_none_iff.mp hpd
              have hpref_nil : pref = [] := (List.append_eq_nil_iff.mp hpd_nil).1
              have hdone_nil : done = [] := (List.append_eq_nil_iff.mp hpd_nil).2
              have hcr0 : r0 = c := by rw [hdone_nil] at hdone_eq; exact (List.cons.inj hdone_eq).1
              have hlb_none : lb = none := by
                cases lb with
                | none => rfl
                | some b => rw [hpref_nil] at hlb_ok; simp at hlb_ok
              rw [hlb_none] at hlb_ok
              exact hcr0 ▸ hlb_ok hpref_nil r0 rfl x hx_all (hcr0 ▸ hxc_le)
          · have hxn_le : x.first ≤ ((cs ++ [a]).head (by simp)).first := by have := hx_nxt_vp.2.1; omega
            exact validPenPair_not_better_left_between hc_next_vp hx_all (by omega) hxn_le
        have hxc_eq : penPivots.equalExtreme x c = true := by
          simp only [penPivots.preferPivot, hnbet_xc, ↓reduceIte, Bool.false_or, Bool.and_eq_true] at hpref_x
          exact hpref_x.1
        have hxc_lt : x.first < c.first := by
          simp only [penPivots.preferPivot, hnbet_xc, ↓reduceIte, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hpref_x
          exact hpref_x.2
        refine ⟨⟨ma, hma, by
            have hgl : (pref ++ done ++ x :: (cs ++ [a])).getLast? =
                ((pref ++ done ++ x :: cs) ++ [a]).getLast? := by
              simp only [List.append_assoc, List.cons_append]
            rw [hgl, List.getLast?_append_of_ne_nil _ (by simp)]
            simp [hma1]⟩,
          pref, done ++ x :: cs, a, lb, ?_, by simp, ?_, ?_⟩
        · simp [List.append_assoc]
        · cases lb with
          | none =>
            intro hpref_nil r0' hr0' x' hx' hx'_le
            cases done with
            | nil =>
              have hxr0' : x = r0' := by simpa using hr0'
              subst r0'
              have hcr0 : r0 = c := by simpa using (List.cons.inj hdone_eq).1
              have hnb := hlb_ok hpref_nil r0 rfl x' hx' (by rw [hcr0]; omega)
              rw [hcr0] at hnb
              by_contra hne
              have hb := Bool.eq_true_of_not_eq_false hne
              have hb' := betterExtreme_of_eq_right hb hxc_eq
              simp [hnb] at hb'
            | cons d0 ds =>
              have hd0r0 : r0 = d0 := by simpa using (List.cons.inj hdone_eq).1
              have hd0r0' : d0 = r0' := by simpa using hr0'
              subst r0'; rw [← hd0r0] at hx'_le ⊢; exact hlb_ok hpref_nil r0 rfl x' hx' hx'_le
          | some b =>
            refine ⟨hlb_ok.1, fun r0' hr0' => ?_⟩
            cases done with
            | nil =>
              have hxr0' : x = r0' := by simpa using hr0'
              subst r0'
              have hcr0 : r0 = c := by simpa using (List.cons.inj hdone_eq).1
              apply prefixLocked_shrink_right hnorm pref none hc_mem hx_all
                ((equalExtreme_iff_r2 x c).mp hxc_eq).1 (le_of_lt hxc_lt)
              · intro l hl
                have hl' : (pref ++ []).getLast? = some l := by simpa using hl
                have hlx_e : e l x = true := by rw [hl'] at hpr_x; simpa only [Option.all_some] using hpr_x
                exact ⟨of_decide_eq_true hlx_e, (hlast_d l hl').1⟩
              · exact hcr0 ▸ hlb_ok.2 r0 rfl
            | cons d0 ds =>
              have hd0r0 : r0 = d0 := by simpa using (List.cons.inj hdone_eq).1
              have hd0r0' : d0 = r0' := by simpa using hr0'
              subst r0'; rw [← hd0r0]; exact hlb_ok.2 r0 rfl
        · intro y hy_sh hya
          have hy_old : InLeftShadowBounded allP e lb (r0 :: rest_tl) y := by
            rw [hdone_eq]
            exact inLeftShadowBounded_replace_left done c x cs y hxc_eq (le_of_lt hxc_lt) hy_sh
          exact hsh_ok y hy_old hya
      · rename_i hfind_none
        split at hrep_c
        · -- `insertions` between `c` and `(cs ++ [a]).head` -> `c :: u :: v :: cs ++ [a]`!
          rename_i _ u v hins
          cases Option.some.inj hrep_c
          have hcsa_head : (cs ++ [a]).head? = some ((cs ++ [a]).head (by simp)) := by
            cases cs <;> rfl
          rw [hcsa_head, Option.bind_some] at hins
          obtain ⟨x, hx_int, hfx⟩ := list_findSome?_eq_some_mem_r2 hins
          obtain ⟨hx_all, hx_flt⟩ := List.mem_filter.mp hx_int
          obtain ⟨hcx, hxn⟩ := Bool.and_eq_true _ _ |>.mp hx_flt
          split at hfx
          · rename_i hecx
            simp only [Option.map_eq_some_iff] at hfx
            obtain ⟨y, hy_find, hxy⟩ := hfx
            obtain ⟨hy_int, hy_cond⟩ := list_find?_eq_some_mem_r2 hy_find
            obtain ⟨hy_all, hy_flt⟩ := List.mem_filter.mp hy_int
            obtain ⟨hcy, hyn⟩ := Bool.and_eq_true _ _ |>.mp hy_flt
            obtain ⟨hexy, heyn⟩ := Bool.and_eq_true _ _ |>.mp hy_cond
            have hu_eq : u = x := congrArg Prod.fst hxy.symm
            have hv_eq : v = y := congrArg Prod.snd hxy.symm
            subst u; subst v
            -- `pref ++ done ++ [c]` is now `PrefixLocked` with `x`!!
            have hno_c_next : NoPrependReplaceAt e allP (pref ++ done).getLast? c ((cs ++ [a]).head (by simp)) := by
              constructor
              · intro hpi
                have hprep0 : (if (pref ++ done).getLast?.isNone then (c :: allP).findSome? (fun x =>
                    if penPivots.equalExtreme x c && (cs ++ [a]).head?.all (e x ·) then
                      (allP.find? (e · x)).map (·, x) else none) else none) = none := by
                  cases hf : (if (pref ++ done).getLast?.isNone then (c :: allP).findSome? (fun x =>
                      if penPivots.equalExtreme x c && (cs ++ [a]).head?.all (e x ·) then
                        (allP.find? (e · x)).map (·, x) else none) else none) with
                  | none => rfl
                  | some xy => exact absurd hf (hprep_none' xy.1 xy.2)
                simpa only [hpi, Option.isNone_none, ↓reduceIte, hcsa_head, Option.all_some] using hprep0
              · simpa only [hcsa_head, Option.all_some] using hfind_none
            have hcx_vp : ValidPenPair r bs c x := of_decide_eq_true hecx
            have hxk_eq : x.kind = ((cs ++ [a]).head (by simp)).kind := by
              have h1 := hcx_vp.1; have h2 := hc_next_vp.1
              cases hc1 : c.kind <;> rw [hc1] at h1 h2 <;>
                cases hx1 : x.kind <;> rw [hx1] at h1 <;>
                cases hn1 : ((cs ++ [a]).head (by simp)).kind <;> rw [hn1] at h2 <;>
                first | exact absurd rfl h1 | exact absurd rfl h2
            have hnext_mem : ((cs ++ [a]).head (by simp)) ∈ allP := by
              cases cs with
              | nil => exact ha_mem
              | cons c' cs' => exact hrest_sub (by rw [hdone_eq]; simp)
            have hno_c_x : NoPrependReplaceAt e allP (pref ++ done).getLast? c x :=
              noPrependReplaceAt_shrink_right hnorm hnext_mem hx_all hxk_eq hcx_vp hc_next_vp
                (le_of_lt (of_decide_eq_true hxn)) hno_c_next
            have hpl_new : PrefixLocked e allP none (pref ++ done ++ [c]) x := by
              apply prefixLocked_append_one e allP (pref ++ done) none c x hpl_d
              · intro l_last hl_last; simpa using (hlast_d l_last hl_last).2
              · simpa using hno_c_x
            refine ⟨⟨ma, hma, by
                have hgl : (pref ++ done ++ c :: x :: y :: (cs ++ [a])).getLast? =
                    ((pref ++ done ++ c :: x :: y :: cs) ++ [a]).getLast? := by
                  simp only [List.append_assoc, List.cons_append]
                rw [hgl, List.getLast?_append_of_ne_nil _ (by simp)]
                simp [hma1]⟩,
              pref ++ done ++ [c], x :: y :: cs, a, some c, ?_, by simp, ?_, ?_⟩
            · simp [List.append_assoc]
            · refine ⟨by simp, fun r0' hr0' => ?_⟩
              have hxr0' : x = r0' := by simpa using hr0'
              subst r0'; exact hpl_new
            · intro z hz_sh hza
              cases cs with
              | nil =>
                -- Insertion right before `a` (`done ++ [c] = r0 :: rest_tl`): `c.first < z.first`!
                have hcz_lt : c.first < z.first := inLeftShadowBounded_gt_lb (by simp) z hz_sh
                have hc_sh : InLeftShadowBounded allP e lb (r0 :: rest_tl) c := by
                  apply inLeftShadowBounded_self allP e (r0 :: rest_tl) lb c hrest_sub hrest_ch
                  · rw [hdone_eq, List.getLast?_append_of_ne_nil _ (by simp)]; simp
                  · intro _
                    cases lb with
                    | none => rfl
                    | some b => exact decide_eq_true (hpref_last b hlb_ok.1).1
                obtain ⟨u_c, hu_c, huc_le, huca⟩ := hsh_ok c hc_sh (decide_eq_true hc_next_vp)
                exact ⟨u_c, hu_c, le_trans huc_le (le_of_lt hcz_lt), huca⟩
              | cons r1 rs =>
                -- Insertion inside `r0 :: rest_tl`: use `inLeftShadowBounded_of_insert`!
                have hc_in_done : InLeftShadowBounded allP e lb (done ++ [c]) c := by
                  apply inLeftShadowBounded_self allP e (done ++ [c]) lb c
                  · intro w hw
                    apply hrest_sub
                    rw [hdone_eq]
                    rcases List.mem_append.mp hw with hw1 | hw2
                    · exact List.mem_append_left _ hw1
                    · simp only [List.mem_singleton] at hw2; subst w; exact List.mem_append_right _ (by simp)
                  · have hch_d : (done ++ c :: r1 :: rs).IsChain (EdgeRel e) := by rw [← hdone_eq]; exact hrest_ch
                    have hsub_ch : ((done ++ [c]) ++ (r1 :: rs)).IsChain (EdgeRel e) := by
                      simpa only [List.append_assoc, List.singleton_append] using hch_d
                    exact (List.isChain_append.mp hsub_ch).1
                  · rw [List.getLast?_append_of_ne_nil _ (by simp)]; simp
                  · intro hne
                    cases lb with
                    | none => rfl
                    | some b =>
                      have hhd : (done ++ [c]).head hne = r0 := by
                        cases done with
                        | nil => exact (List.cons.inj hdone_eq).1.symm
                        | cons d0 ds => exact (List.cons.inj hdone_eq).1.symm
                      rw [hhd]; exact decide_eq_true (hpref_last b hlb_ok.1).1
                have hz_old : InLeftShadowBounded allP e lb (r0 :: rest_tl) z := by
                  rw [hdone_eq]
                  have hsplit : done ++ c :: r1 :: rs = (done ++ [c]) ++ (r1 :: rs) := by simp [List.append_assoc]
                  rw [hsplit]
                  cases hdc : done ++ [c] with
                  | nil => simp at hdc
                  | cons d0 ds =>
                    rw [hdc] at hc_in_done
                    simp only [List.cons_append, InLeftShadowBounded] at hc_in_done ⊢
                    rw [reachShadow_append]
                    exact inLeftShadowBounded_of_insert hnorm hc_mem hc_next_vp hc_in_done z hz_sh
                exact hsh_ok z hz_old hza
          · cases hfx
        · -- Recurse into `cs ++ [a]`! Push `c` onto `done`!
          rename_i hins_none
          simp only [Option.map_eq_some_iff] at hrep_c
          obtain ⟨out', hrep', rfl⟩ := hrep_c
          have hcsa_head : (cs ++ [a]).head? = some ((cs ++ [a]).head (by simp)) := by
            cases cs <;> rfl
          have hloc_c : NoLocalRepairAt e allP (pref ++ done).getLast? c ((cs ++ [a]).head (by simp)) := by
            refine ⟨⟨?_, by simpa only [hcsa_head, Option.all_some] using hfind_none⟩,
              by simpa only [hcsa_head, Option.bind_some] using hins_none⟩
            intro hpi
            have hprep0 : (if (pref ++ done).getLast?.isNone then (c :: allP).findSome? (fun x =>
                if penPivots.equalExtreme x c && (cs ++ [a]).head?.all (e x ·) then
                  (allP.find? (e · x)).map (·, x) else none) else none) = none := by
              cases hf : (if (pref ++ done).getLast?.isNone then (c :: allP).findSome? (fun x =>
                  if penPivots.equalExtreme x c && (cs ++ [a]).head?.all (e x ·) then
                    (allP.find? (e · x)).map (·, x) else none) else none) with
              | none => rfl
              | some xy => exact absurd hf (hprep_none' xy.1 xy.2)
            simpa only [hpi, Option.isNone_none, ↓reduceIte, hcsa_head, Option.all_some] using hprep0
          have hpl_next : PrefixLocked e allP none (pref ++ (done ++ [c])) ((cs ++ [a]).head (by simp)) := by
            rw [← List.append_assoc]
            apply prefixLocked_append_one e allP (pref ++ done) none c ((cs ++ [a]).head (by simp)) hpl_d
            · intro l_last hl_last; simpa using (hlast_d l_last hl_last).2
            · simpa using hloc_c.1
          have hlast_next : ∀ l_last, (pref ++ (done ++ [c])).getLast? = some l_last →
              ValidPenPair r bs l_last ((cs ++ [a]).head (by simp)) ∧
              NoLocalRepairAt e allP (pref ++ (done ++ [c])).dropLast.getLast? l_last ((cs ++ [a]).head (by simp)) := by
            intro l_last hl_last
            have hlc : c = l_last := by
              rw [← List.append_assoc, List.getLast?_append_of_ne_nil _ (by simp)] at hl_last
              simpa using hl_last
            subst l_last
            have hdl_eq : (pref ++ (done ++ [c])).dropLast = pref ++ done := by
              rw [← List.append_assoc, List.dropLast_concat]
            rw [hdl_eq]
            exact ⟨hc_next_vp, hloc_c⟩
          have hrep'_eq : penPivots.penRepair .preferEarlier e allP (pref ++ (done ++ [c])).getLast? (cs ++ [a]) = some out' := by
            rw [← List.append_assoc, List.getLast?_append_of_ne_nil _ (by simp)]
            simpa using hrep'
          have hres := ih (done ++ [c]) out' (by simp [hdone_eq, List.append_assoc]) hpl_next hlast_next hrep'_eq
          simpa [List.append_assoc] using hres

private theorem penRepair_preferEarlier_preserves_top_cluster {policy : InitIncludePolicy} {raw : List (Bar P)}
    {r : PenRule} {bs : List (MergedBar P)} (hnorm : klineNormalize policy raw = bs)
    {f0 : LocalFractal P} {fs : List (LocalFractal P)}
    (hscan : scanLocalFractals bs = f0 :: fs)
    {c_top : PenPivotCluster P} {below : List (PenPivotCluster P)}
    (hst : (scanLocalFractals bs).foldl (penPivots.stepPivots (fun x y => decide (ValidPenPair r bs x y))) [] = c_top :: below) :
    let allP := scanLocalFractals bs
    let e : LocalFractal P → LocalFractal P → Bool := fun x y => decide (ValidPenPair r bs x y)
    ∀ (xs ys : List (LocalFractal P)),
      xs ⊆ allP →
      xs.IsChain (EdgeRel e) →
      (c_top :: below).length ≤ xs.length →
      (∃ m ∈ c_top.first :: c_top.laterRev, xs.getLast? = some m.1) →
      (∀ prev below', below = prev :: below' →
        ∃ (pref rest : List (LocalFractal P)) (a : LocalFractal P) (lb : Option (LocalFractal P)),
          xs = pref ++ rest ++ [a] ∧
          rest ≠ [] ∧
          (match lb with
            | none => pref = [] → ∀ r0, rest.head? = some r0 → ∀ x ∈ allP, x.first ≤ r0.first → penPivots.betterExtreme x r0 = false
            | some b => pref.getLast? = some b ∧ ∀ r0, rest.head? = some r0 → PrefixLocked e allP none pref r0) ∧
          (∀ y, InLeftShadowBounded allP e lb rest y → e y a = true →
            ∃ u ∈ prev.first :: prev.laterRev, u.1.first ≤ y.first ∧ e u.1 a = true)) →
      penPivots.penRepair .preferEarlier e allP none xs = some ys →
      (∃ m ∈ c_top.first :: c_top.laterRev, ys.getLast? = some m.1) ∧
      (∀ prev below', below = prev :: below' →
        ∃ (pref rest : List (LocalFractal P)) (a : LocalFractal P) (lb : Option (LocalFractal P)),
          ys = pref ++ rest ++ [a] ∧
          rest ≠ [] ∧
          (match lb with
            | none => pref = [] → ∀ r0, rest.head? = some r0 → ∀ x ∈ allP, x.first ≤ r0.first → penPivots.betterExtreme x r0 = false
            | some b => pref.getLast? = some b ∧ ∀ r0, rest.head? = some r0 → PrefixLocked e allP none pref r0) ∧
          (∀ y, InLeftShadowBounded allP e lb rest y → e y a = true →
            ∃ u ∈ prev.first :: prev.laterRev, u.1.first ≤ y.first ∧ e u.1 a = true)) := by
  intro allP e
  have hbest := foldl_stepPivots_hasBest_k0 r bs hscan
  obtain ⟨hpm, hcc⟩ := foldl_stepPivots_clusterComplete r bs hscan
  have hpol_nb : ∀ z : LocalFractal P,
      Chan.Proofs.PenInvariantsPolarity.StackPolInv f0.kind (c_top :: below) ∧
      StackNoBypass e z allP (c_top :: below) := by
    intro z
    obtain ⟨hpol, _, hnb⟩ := foldl_stepPivots_noBypass r bs z hscan
    rw [hst] at hpol hnb
    exact ⟨hpol, hnb⟩
  have hpol : Chan.Proofs.PenInvariantsPolarity.StackPolInv f0.kind (c_top :: below) := (hpol_nb f0).1
  have hst_inv : StackInv allP e (c_top :: below) := by
    have hinv := (foldl_stepPivots_inv e allP (fun _ h => h) [] (by simp [StackInv])).1
    rw [hst] at hinv; exact hinv
  dsimp only at hbest hpm hcc
  rw [hst] at hbest hpm hcc
  have htop_no_out : ∀ m ∈ c_top.first :: c_top.laterRev, ∀ w ∈ allP, e m.1 w = false := by
    intro m hm w hw
    by_contra hne
    have hmw : e m.1 w = true := Bool.eq_true_of_not_eq_false hne
    obtain ⟨T, hT, _, _⟩ := (hpol_nb w).2 [] c_top below rfl ⟨m, hm, w, hw, by simp [penPivots.equalExtreme], hmw⟩
    simp at hT
  have hmem_top : ∀ x ∈ allP, penPivots.equalExtreme x c_top.first.1 = true →
      (below = [] ∨ ∃ prev below' u, below = prev :: below' ∧ u ∈ prev.first :: prev.laterRev ∧ e u.1 x = true) →
      ∃ m ∈ c_top.first :: c_top.laterRev, m.1 = x := by
    intro x hx hxeq hcond
    apply hcc.1 c_top below rfl x hx hxeq (Or.inl rfl)
    rcases hcond with rfl | ⟨prev, below', u, rfl, hu, hux⟩
    · trivial
    · exact ⟨u, hu, hux⟩
  have hbelow_nil_facts : below = [] →
      (∀ x ∈ allP, penPivots.equalExtreme x c_top.first.1 = true → ∃ m ∈ c_top.first :: c_top.laterRev, m.1 = x) ∧
      (∀ x ∈ allP, penPivots.betterExtreme x c_top.first.1 = false) := by
    intro hbn
    constructor
    · intro x hx hxeq; exact hmem_top x hx hxeq (Or.inl hbn)
    · intro x hx
      by_contra hne
      have hbet : penPivots.betterExtreme x c_top.first.1 = true := Bool.eq_true_of_not_eq_false hne
      have hbot : c_top.first.1.kind = f0.kind := by have := hpol.bottom_kind; simp [hbn] at this; exact this
      have hxk : x.kind = f0.kind := ((betterExtreme_iff_r2 x c_top.first.1).mp hbet).1.trans hbot
      obtain ⟨T, hT, _, hTnb⟩ := hbest x hx hxk
      rw [hbn] at hT
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      subst T; simp [hTnb] at hbet
  have hbelow_cons_no_bet : ∀ prev below' u x, below = prev :: below' →
      u ∈ prev.first :: prev.laterRev → x ∈ allP → e u.1 x = true →
      penPivots.betterExtreme x c_top.first.1 = false := by
    intro prev below' u x hbc hu hx hux
    obtain ⟨T, hT, _, hTnb⟩ := (hpol_nb x).2 [c_top] prev below' (by simp [hbc])
      ⟨u, hu, x, hx, by simp [penPivots.equalExtreme], hux⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    subst T; exact hTnb
  -- Step 1: Handle `below = []` directly (vacuous second part, same 30-line induction as preferLater)
  intro xs ys hsub hch hlen hlast hsh hrep
  cases hbc : below with
  | nil =>
    refine ⟨?_, fun _ _ hc => by cases hc⟩
    -- When `below = []`, for ANY `xs` ending in `c_top`, `penRepair .preferEarlier` keeps `ys.getLast? ∈ c_top`!
    suffices ∀ (l : List (LocalFractal P)) (prior : Option (LocalFractal P)) (out : List (LocalFractal P)),
        l ⊆ allP → (∃ m ∈ c_top.first :: c_top.laterRev, l.getLast? = some m.1) →
        penPivots.penRepair .preferEarlier e allP prior l = some out →
        ∃ m ∈ c_top.first :: c_top.laterRev, out.getLast? = some m.1 by
      exact this xs none ys hsub hlast hrep
    intro l
    induction l with
    | nil => intro _ _ _ h; simp at h
    | cons a rest ih =>
      intro prior out hl_sub hl_last hl_rep
      cases rest with
      | nil =>
        obtain ⟨ma, hma, hlm⟩ := hl_last
        have hma1 : ma.1 = a := by simpa using hlm.symm
        have ha_eq_top : penPivots.equalExtreme a c_top.first.1 = true := by
          rw [← hma1]; exact hpol.cluster_eq c_top (by simp) ma hma
        have happ_none : (if ([] : List (LocalFractal P)).head?.isNone then (a :: allP).findSome? (fun x =>
            if penPivots.equalExtreme x a && prior.all (e · x) then
              (allP.find? (e x ·)).map (x, ·)
            else none) else none) = none := by
          simp only [List.head?_nil, Option.isNone_none, ↓reduceIte]
          apply list_findSome?_eq_none_iff_r2.mpr
          intro x hx_mem
          have hx_all : x ∈ allP := by rcases List.mem_cons.mp hx_mem with rfl | h <;> [exact hl_sub (by simp); exact h]
          by_cases hcond : (penPivots.equalExtreme x a && prior.all (e · x)) = true
          · simp only [hcond, ↓reduceIte]
            obtain ⟨hxa, _⟩ := Bool.and_eq_true _ _ |>.mp hcond
            have hxeq_top : penPivots.equalExtreme x c_top.first.1 = true := by
              rw [equalExtreme_iff_r2] at hxa ha_eq_top ⊢; exact ⟨hxa.1.trans ha_eq_top.1, hxa.2.trans ha_eq_top.2⟩
            obtain ⟨mx, hmx, hmx1⟩ := (hbelow_nil_facts hbc).1 x hx_all hxeq_top
            have hfz : allP.find? (e x ·) = none :=
              list_find?_eq_none_iff_r2.mpr (fun w hw => hmx1 ▸ htop_no_out mx hmx w hw)
            rw [hfz]; rfl
          · simp [hcond]
        unfold penPivots.penRepair at hl_rep
        dsimp only at hl_rep
        rw [happ_none] at hl_rep
        split at hl_rep
        · rename_i _ _ u v hprep
          cases Option.some.inj hl_rep
          have hpi_none : prior = none := by cases hpi : prior <;> simp_all
          simp only [hpi_none, Option.isNone_none, ↓reduceIte] at hprep
          obtain ⟨x, hx_mem, hfx⟩ := list_findSome?_eq_some_mem_r2 hprep
          have hx_all : x ∈ allP := by rcases List.mem_cons.mp hx_mem with rfl | h <;> [exact hl_sub (by simp); exact h]
          split at hfx
          · rename_i hcond
            obtain ⟨hxa, _⟩ := Bool.and_eq_true _ _ |>.mp hcond
            simp only [Option.map_eq_some_iff] at hfx
            obtain ⟨_, _, hyx⟩ := hfx
            have hv_eq : v = x := congrArg Prod.snd hyx.symm
            subst v
            have hxeq_top : penPivots.equalExtreme x c_top.first.1 = true := by
              rw [equalExtreme_iff_r2] at hxa ha_eq_top ⊢; exact ⟨hxa.1.trans ha_eq_top.1, hxa.2.trans ha_eq_top.2⟩
            obtain ⟨mx, hmx, hmx1⟩ := (hbelow_nil_facts hbc).1 x hx_all hxeq_top
            exact ⟨mx, hmx, by simp [hmx1]⟩
          · cases hfx
        · rename_i _ _ _ _ hc _; cases hc
        · split at hl_rep
          · rename_i _ _ _ _ x hfind
            cases Option.some.inj hl_rep
            obtain ⟨hx_all, hcond⟩ := list_find?_eq_some_mem_r2 hfind
            obtain ⟨h1, _⟩ := Bool.and_eq_true _ _ |>.mp hcond
            obtain ⟨hpref, _⟩ := Bool.and_eq_true _ _ |>.mp h1
            have hnbet_top := (hbelow_nil_facts hbc).2 x hx_all
            have hxa : penPivots.equalExtreme x a = true := by
              simp only [penPivots.preferPivot, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at hpref
              rcases hpref with hbet | ⟨heq, _⟩
              · exfalso; have := betterExtreme_of_eq_right hbet ha_eq_top; simp [hnbet_top] at this
              · exact heq
            have hxeq_top : penPivots.equalExtreme x c_top.first.1 = true := by
              rw [equalExtreme_iff_r2] at hxa ha_eq_top ⊢; exact ⟨hxa.1.trans ha_eq_top.1, hxa.2.trans ha_eq_top.2⟩
            obtain ⟨mx, hmx, hmx1⟩ := (hbelow_nil_facts hbc).1 x hx_all hxeq_top
            exact ⟨mx, hmx, by simp [hmx1]⟩
          · simp [penPivots.penRepair] at hl_rep
      | cons nxt tail =>
        obtain ⟨m, hm, hlm⟩ := hl_last
        have hlm_rest : (nxt :: tail).getLast? = some m.1 := by simpa [List.getLast?_cons_cons] using hlm
        unfold penPivots.penRepair at hl_rep
        dsimp only at hl_rep
        split at hl_rep
        · cases Option.some.inj hl_rep; exact ⟨m, hm, by simpa [List.getLast?_cons_cons] using hlm_rest⟩
        · rename_i _ _ _ _ happ _; simp at happ
        · split at hl_rep
          · cases Option.some.inj hl_rep; exact ⟨m, hm, by simpa [List.getLast?_cons_cons] using hlm_rest⟩
          · split at hl_rep
            · cases Option.some.inj hl_rep; exact ⟨m, hm, by simpa [List.getLast?_cons_cons] using hlm_rest⟩
            · simp only [Option.map_eq_some_iff] at hl_rep
              obtain ⟨out', hrep', rfl⟩ := hl_rep
              have hout'_ne : out' ≠ [] := by
                have := penRepair_length_le .preferEarlier e allP (nxt :: tail) (some a) out' hrep'
                intro hnil; rw [hnil] at this; simp at this
              obtain ⟨m', hm', hlm'⟩ := ih (some a) out' (fun u hu => hl_sub (List.mem_cons_of_mem _ hu)) ⟨m, hm, hlm_rest⟩ hrep'
              cases hout'_eq : out' with
              | nil => exact absurd hout'_eq hout'_ne
              | cons y0 ys' =>
                rw [hout'_eq] at hlm'
                exact ⟨m', hm', by simpa [List.getLast?_cons_cons] using hlm'⟩
  | cons prev below' =>
    obtain ⟨pref, rest, a, lb, hxs_eq, hrest_ne, hlb_ok, hsh_ok⟩ := hsh prev below' hbc
    -- Extract `r0, rest_tl` from `rest ≠ []`
    cases hrest_eq : rest with
    | nil => exact absurd hrest_eq hrest_ne
    | cons r0 rest_tl =>
      rw [hrest_eq] at hxs_eq hlb_ok hsh_ok
      -- Extract `a ∈ c_top` and chain facts on `pref ++ (r0 :: rest_tl) ++ [a]`
      have ha_top : ∃ m ∈ c_top.first :: c_top.laterRev, m.1 = a := by
        obtain ⟨m, hm, hlm⟩ := hlast
        rw [hxs_eq, List.getLast?_append_of_ne_nil _ (by simp)] at hlm
        have hma : m.1 = a := by simpa using hlm.symm
        exact ⟨m, hm, hma⟩
      obtain ⟨ma, hma, hma1⟩ := ha_top
      have ha_eq_top : penPivots.equalExtreme a c_top.first.1 = true := by
        rw [← hma1]; exact hpol.cluster_eq c_top (by simp) ma hma
      have ha_mem : a ∈ allP := hsub (by rw [hxs_eq]; simp)
      have hrest_sub : r0 :: rest_tl ⊆ allP := fun u hu => hsub (by
        rw [hxs_eq]
        exact List.mem_append_left _ (List.mem_append_right _ hu))
      have hrest_a_ch : ((r0 :: rest_tl) ++ [a]).IsChain (EdgeRel e) := by
        rw [hxs_eq, List.append_assoc] at hch
        exact (List.isChain_append.mp hch).2.1
      have hrest_ch : (r0 :: rest_tl).IsChain (EdgeRel e) := (List.isChain_append.mp hrest_a_ch).1
      -- Helper: any step of `penRepair .preferEarlier e allP prior_r (r0 :: rest_tl ++ [a]) = some ys_r`
      -- where `prior_r` is `pref.getLast?` and `pref` is ALREADY `PrefixLocked` with `r0` (when `lb` is updated or `pref` skipped)
      have htail_step := penRepair_preferEarlier_tail_step hnorm
        (by rw [← hbc]; exact hst_inv)
        htop_no_out
        (fun x hx hxeq ⟨u, hu, hux⟩ => hmem_top x hx hxeq (Or.inr ⟨prev, below', u, hbc, hu, hux⟩))
        (fun u x hu hx hux => hbelow_cons_no_bet prev below' u x hbc hu hx hux)
        pref r0 rest_tl a lb ma hma hma1 ha_eq_top ha_mem hrest_sub hrest_a_ch hrest_ch hlb_ok hsh_ok
      -- Now dispatch on `lb`: `some b` (locked `pref`) vs `none` (free `pref`)!
      cases hlb_eq : lb with
      | some b =>
        rw [hlb_eq] at hlb_ok hsh_ok
        have hrep_xs : penPivots.penRepair .preferEarlier e allP none (pref ++ r0 :: (rest_tl ++ [a])) = some ys := by
          simpa [hxs_eq, List.append_assoc] using hrep
        rcases penRepair_on_prefixLocked e allP pref none r0 (rest_tl ++ [a]) ys (hlb_ok.2 r0 rfl) hrep_xs with
          ⟨l_last, p_init, v₁, v₂, hpref_snoc, hys_eq, hv1_all, _, _, hv1_lt, _, _, helv1, _, _⟩ |
          ⟨ys_r, hrep_r, hys_eq, hloc_p⟩
        · -- Insertion right between `b = l_last` and `r0`!
          have hbl : l_last = b := by
            have := hlb_ok.1; rw [hpref_snoc, List.getLast?_append_of_ne_nil _ (by simp)] at this
            simpa using this
          subst l_last
          have hb_mem : b ∈ allP := hsub (by rw [hxs_eq, hpref_snoc]; simp)
          have hbr0_vp : ValidPenPair r bs b r0 := by
            rw [hxs_eq, hpref_snoc, List.append_assoc, List.append_assoc] at hch
            have h1 := (List.isChain_append.mp hch).2.1
            exact of_decide_eq_true (List.isChain_cons_cons.mp h1).1
          have hbv1_vp : ValidPenPair r bs b v₁ := of_decide_eq_true helv1
          have hv1k : v₁.kind = r0.kind := by
            have h1 := hbv1_vp.1; have h2 := hbr0_vp.1
            cases hb1 : b.kind <;> rw [hb1] at h1 h2 <;>
              cases hv1' : v₁.kind <;> rw [hv1'] at h1 <;>
              cases hr1 : r0.kind <;> rw [hr1] at h2 <;>
              first | exact absurd rfl h1 | exact absurd rfl h2
          have hpl_v1 : PrefixLocked e allP none pref v₁ :=
            prefixLocked_shrink_right hnorm pref none (hrest_sub (by simp)) hv1_all hv1k (le_of_lt hv1_lt)
              (fun l hl => by rw [hlb_ok.1] at hl; cases Option.some.inj hl; exact ⟨hbv1_vp, hbr0_vp⟩)
              (hlb_ok.2 r0 rfl)
          refine ⟨⟨ma, hma, by
              rw [hys_eq, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons_cons,
                List.getLast?_cons_cons, ← List.cons_append, List.getLast?_append_of_ne_nil _ (by simp)]
              simp [hma1]⟩,
            fun prev' below'' hbc' => ?_⟩
          obtain ⟨rfl, rfl⟩ := List.cons.inj hbc'
          refine ⟨pref, v₁ :: v₂ :: r0 :: rest_tl, a, some b, by simp [hys_eq, List.append_assoc], by simp,
            ⟨hlb_ok.1, fun r0' hr0' => by cases Option.some.inj hr0'; exact hpl_v1⟩, ?_⟩
          intro y hy_sh hya
          -- Use `inLeftShadowBounded_of_insert`!
          have hy_old : InLeftShadowBounded allP e (some b) (r0 :: rest_tl) y := by
            have hsrc_ok := inLeftShadowBounded_of_insert hnorm hb_mem hbr0_vp (src := fun u => u = b) rfl y hy_sh
            simp only [InLeftShadowBounded, ReachShadow] at hsrc_ok ⊢
            apply reachShadow_mono _ rest_tl y hsrc_ok
            intro v ⟨hv1, hv2, hv3, u, hu_eq, huv⟩
            subst u
            exact ⟨hv1, hv2, hv3, huv⟩
          exact hsh_ok y hy_old hya
        · -- `penRepair` skipped `pref` and acted on `(r0 :: rest_tl) ++ [a]`!
          have hpref_last : ∀ l_last, pref.getLast? = some l_last →
              ValidPenPair r bs l_last r0 ∧ NoLocalRepairAt e allP pref.dropLast.getLast? l_last r0 := by
            intro l_last hl
            have hloc := hloc_p l_last hl
            have hne : pref ≠ [] := by intro h; rw [h] at hl; simp at hl
            have hsnoc := (List.dropLast_append_getLast hne).symm
            have hlg : pref.getLast hne = l_last := by
              have := List.getLast?_eq_some_getLast hne; rw [hl] at this; exact Option.some.inj this.symm
            have hch_l : ValidPenPair r bs l_last r0 := by
              rw [hxs_eq, List.append_assoc, hsnoc, hlg, List.append_assoc] at hch
              have h1 := (List.isChain_append.mp hch).2.1
              exact of_decide_eq_true (List.isChain_cons_cons.mp h1).1
            exact ⟨hch_l, by simpa using hloc⟩
          have hres := htail_step pref.getLast? ys_r rfl hpref_last (hlb_ok.2 r0 rfl)
            (by simpa only [Option.or_none, List.cons_append] using hrep_r)
          refine ⟨by rw [hys_eq]; exact hres.1, fun prev' below'' hbc' => ?_⟩
          obtain ⟨rfl, rfl⟩ := List.cons.inj hbc'
          rw [hys_eq]; exact hres.2
      | none =>
        rw [hlb_eq] at hlb_ok hsh_ok
        -- Free `pref`: walk down `pref`; either `penRepair` fires inside `pref` (leaving `r0 :: rest_tl ++ [a]` intact!)
        -- OR `penRepair` skips all of `pref` (proving `PrefixLocked` on `pref`!) and enters `htail_step`!
        suffices ∀ (p_rem p_done : List (LocalFractal P)) (hd : LocalFractal P) (out : List (LocalFractal P)),
            pref = p_done ++ p_rem →
            (p_rem ++ r0 :: rest_tl ++ [a]).head? = some hd →
            PrefixLocked e allP none p_done hd →
            (∀ l_last, p_done.getLast? = some l_last →
              ValidPenPair r bs l_last hd ∧
              NoLocalRepairAt e allP p_done.dropLast.getLast? l_last hd) →
            penPivots.penRepair .preferEarlier e allP p_done.getLast? (p_rem ++ r0 :: rest_tl ++ [a]) = some out →
            (∃ m ∈ c_top.first :: c_top.laterRev, (p_done ++ out).getLast? = some m.1) ∧
            (∃ (pref' rest' : List (LocalFractal P)) (a' : LocalFractal P) (lb' : Option (LocalFractal P)),
              p_done ++ out = pref' ++ rest' ++ [a'] ∧
              rest' ≠ [] ∧
              (match lb' with
                | none => pref' = [] → ∀ r0', rest'.head? = some r0' → ∀ x ∈ allP, x.first ≤ r0'.first → penPivots.betterExtreme x r0' = false
                | some b => pref'.getLast? = some b ∧ ∀ r0', rest'.head? = some r0' → PrefixLocked e allP none pref' r0') ∧
              (∀ y, InLeftShadowBounded allP e lb' rest' y → e y a' = true →
                ∃ u ∈ prev.first :: prev.laterRev, u.1.first ≤ y.first ∧ e u.1 a' = true)) by
          have hhd0 : ∃ hd, (pref ++ r0 :: rest_tl ++ [a]).head? = some hd := by
            cases pref with
            | nil => exact ⟨r0, rfl⟩
            | cons p0 _ => exact ⟨p0, rfl⟩
          obtain ⟨hd0, hhd0⟩ := hhd0
          have h := this pref [] hd0 ys (by simp only [List.nil_append]) hhd0 trivial
            (fun _ h => by simp at h) (by simpa only [List.nil_append, List.getLast?_nil, hxs_eq, List.append_assoc] using hrep)
          refine ⟨by simpa only [List.nil_append] using h.1, fun prev' below'' hbc' => ?_⟩
          obtain ⟨rfl, rfl⟩ := List.cons.inj hbc'
          simpa only [List.nil_append] using h.2
        intro p_rem
        induction p_rem with
        | nil =>
          intro p_done hd out hpd_eq hhd hpl_pd hlast_pd hrep_r
          have hpd : pref = p_done := by simpa only [List.append_nil] using hpd_eq
          subst hpd
          have hr0_hd : r0 = hd := by
            simp only [List.nil_append, List.cons_append, List.head?_cons, Option.some.injEq] at hhd
            exact hhd
          subst hd
          exact htail_step pref.getLast? out rfl hlast_pd hpl_pd
            (by simpa only [List.nil_append, List.cons_append] using hrep_r)
        | cons x xs_p ihp =>
          intro p_done hd out hpd_eq hhd hpl_pd hlast_pd hrep_x
          have hxhd : x = hd := by
            simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhd
            exact hhd
          subst hd
          simp only [List.cons_append] at hrep_x
          unfold penPivots.penRepair at hrep_x
          dsimp only at hrep_x
          have hnxt_ex : ∃ nxt_hd, (xs_p ++ r0 :: rest_tl ++ [a]).head? = some nxt_hd := by
            cases xs_p with
            | nil => exact ⟨r0, rfl⟩
            | cons x2 _ => exact ⟨x2, rfl⟩
          obtain ⟨nxt_hd, htail_head⟩ := hnxt_ex
          split at hrep_x
          · -- `prepend` inside `pref`: `rest` untouched!
            rename_i _ _ u v _
            cases Option.some.inj hrep_x
            refine ⟨⟨ma, hma, by
                have hgl : (p_done ++ u :: v :: (xs_p ++ r0 :: rest_tl ++ [a])).getLast? =
                    ((p_done ++ u :: v :: xs_p ++ r0 :: rest_tl) ++ [a]).getLast? := by
                  simp only [List.append_assoc, List.cons_append]
                rw [hgl, List.getLast?_append_of_ne_nil _ (by simp)]; simp [hma1]⟩,
              p_done ++ u :: v :: xs_p, r0 :: rest_tl, a, none, by simp [List.append_assoc], by simp,
              (fun h => by simp at h), hsh_ok⟩
          · -- `append` impossible
            rename_i _ _ _ _ happ _
            cases xs_p <;> simp at happ
          · rename_i hprep_none' happ_none'
            split at hrep_x
            · -- `replace` inside `pref`: `rest` untouched!
              rename_i _ x' _
              cases Option.some.inj hrep_x
              refine ⟨⟨ma, hma, by
                  have hgl : (p_done ++ x' :: (xs_p ++ r0 :: rest_tl ++ [a])).getLast? =
                      ((p_done ++ x' :: xs_p ++ r0 :: rest_tl) ++ [a]).getLast? := by
                    simp only [List.append_assoc, List.cons_append]
                  rw [hgl, List.getLast?_append_of_ne_nil _ (by simp)]; simp [hma1]⟩,
                p_done ++ x' :: xs_p, r0 :: rest_tl, a, none, by simp [List.append_assoc], by simp,
                (fun h => by simp at h), hsh_ok⟩
            · rename_i hfind_none
              split at hrep_x
              · -- `insertions` inside `pref` (or between `pref.last` and `r0`): `rest` untouched!
                rename_i _ u v _
                cases Option.some.inj hrep_x
                refine ⟨⟨ma, hma, by
                    have hgl : (p_done ++ x :: u :: v :: (xs_p ++ r0 :: rest_tl ++ [a])).getLast? =
                        ((p_done ++ x :: u :: v :: xs_p ++ r0 :: rest_tl) ++ [a]).getLast? := by
                      simp only [List.append_assoc, List.cons_append]
                    rw [hgl, List.getLast?_append_of_ne_nil _ (by simp)]; simp [hma1]⟩,
                  p_done ++ x :: u :: v :: xs_p, r0 :: rest_tl, a, none, by simp [List.append_assoc], by simp,
                  (fun h => by simp at h), hsh_ok⟩
              · -- Skipped `x`: push `x` onto `p_done` and recurse!
                rename_i hins_none
                simp only [Option.map_eq_some_iff] at hrep_x
                obtain ⟨out', hrep', rfl⟩ := hrep_x
                have hloc_x : NoLocalRepairAt e allP p_done.getLast? x nxt_hd := by
                  refine ⟨⟨?_, by simpa only [htail_head, Option.all_some] using hfind_none⟩,
                    by simpa only [htail_head, Option.bind_some] using hins_none⟩
                  intro hpi
                  have hprep0 : (if p_done.getLast?.isNone then (x :: allP).findSome? (fun y =>
                      if penPivots.equalExtreme y x && (xs_p ++ r0 :: rest_tl ++ [a]).head?.all (e y ·) then
                        (allP.find? (e · y)).map (·, y) else none) else none) = none := by
                    cases hf : (if p_done.getLast?.isNone then (x :: allP).findSome? (fun y =>
                        if penPivots.equalExtreme y x && (xs_p ++ r0 :: rest_tl ++ [a]).head?.all (e y ·) then
                          (allP.find? (e · y)).map (·, y) else none) else none) with
                    | none => rfl
                    | some xy => exact absurd hf (hprep_none' xy.1 xy.2)
                  simpa only [hpi, Option.isNone_none, ↓reduceIte, htail_head, Option.all_some] using hprep0
                have hx_next_vp : ValidPenPair r bs x nxt_hd := by
                  rw [hxs_eq, hpd_eq, List.append_assoc, List.append_assoc] at hch
                  have h1 := (List.isChain_append.mp hch).2.1
                  cases xs_p with
                  | nil =>
                    simp only [List.nil_append, List.cons_append, List.head?_cons, Option.some.injEq] at htail_head
                    subst nxt_hd
                    exact of_decide_eq_true (List.isChain_cons_cons.mp h1).1
                  | cons x2 xs2 =>
                    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at htail_head
                    subst nxt_hd
                    exact of_decide_eq_true (List.isChain_cons_cons.mp h1).1
                have hpl_next : PrefixLocked e allP none (p_done ++ [x]) nxt_hd := by
                  apply prefixLocked_append_one e allP p_done none x nxt_hd hpl_pd
                  · intro l_last hl_last
                    simpa only [Option.or_none] using (hlast_pd l_last hl_last).2
                  · simpa only [Option.or_none] using hloc_x.1
                have hlast_next : ∀ l_last, (p_done ++ [x]).getLast? = some l_last →
                    ValidPenPair r bs l_last nxt_hd ∧
                    NoLocalRepairAt e allP (p_done ++ [x]).dropLast.getLast? l_last nxt_hd := by
                  intro l_last hl_last
                  have hlx : x = l_last := by
                    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hl_last
                    exact Option.some.inj hl_last
                  subst l_last
                  have hdl_eq : (p_done ++ [x]).dropLast = p_done := by
                    rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton, List.append_nil]
                  exact ⟨hx_next_vp, hdl_eq.symm ▸ hloc_x⟩
                have hrep'_eq : penPivots.penRepair .preferEarlier e allP (p_done ++ [x]).getLast? (xs_p ++ r0 :: rest_tl ++ [a]) = some out' := by
                  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
                  exact hrep'
                have hres := ihp (p_done ++ [x]) nxt_hd out' (by simp only [hpd_eq, List.append_assoc, List.singleton_append])
                  htail_head hpl_next hlast_next hrep'_eq
                simpa only [List.append_assoc, List.singleton_append] using hres

/-- 栈底簇最优性：栈底簇成员之前出现的同性质已见分型不能严格胜过栈底簇。 -/
private def StackBottomBestBefore (seen : List (LocalFractal P)) (st : List (PenPivotCluster P)) : Prop :=
  ∀ cb, st.getLast? = some cb → ∀ m ∈ cb.first :: cb.laterRev, ∀ x ∈ seen,
    x.first ≤ m.1.first → penPivots.betterExtreme x cb.first.1 = false

private theorem foldl_stepPivots_bottomBestBefore_aux (r : PenRule) (bars : List (MergedBar P))
    (k0 : FractalKind) :
    ∀ (rest seen : List (LocalFractal P)) (st : List (PenPivotCluster P)),
      rest ⊆ scanLocalFractals bars →
      rest.Pairwise (fun a b => a.first < b.first) →
      (∀ u ∈ seen, ∀ v ∈ rest, u.first < v.first) →
      Chan.Proofs.PenInvariantsPolarity.StackPolInv k0 st →
      StackTimeOrdR2 st →
      (∀ c ∈ st, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ seen ∧ m.1 ∈ scanLocalFractals bars) →
      (∀ x ∈ seen, x.kind = k0 → HasPeakGe x st) →
      StackBottomBestBefore seen st →
      let st' := rest.foldl (penPivots.stepPivots (fun a b => decide (ValidPenPair r bars a b))) st
      StackBottomBestBefore (seen ++ rest) st' := by
  intro rest
  induction rest with
  | nil =>
    intro seen st _ _ _ _ _ _ _ hbb
    rw [List.append_nil]; exact hbb
  | cons w ws ih =>
    intro seen st hsub hpw hord hpol htime hmem hbest hbb
    obtain ⟨hw_scan, hws_sub⟩ := List.cons_subset.mp hsub
    obtain ⟨hw_lt, hws_pw⟩ := List.pairwise_cons.mp hpw
    set edge : LocalFractal P → LocalFractal P → Bool := fun a b => decide (ValidPenPair r bars a b)
    have hseen_lt : ∀ u ∈ seen, u.first < w.first := fun u hu => hord u hu w (by simp)
    have hmem_w : ∀ c ∈ st, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ scanLocalFractals bars ∧ m.1.first < w.first :=
      fun c hc m hm => ⟨(hmem c hc m hm).2, hseen_lt m.1 (hmem c hc m hm).1⟩
    obtain ⟨hpol', _⟩ := Chan.Proofs.PenInvariantsPolarity.inv_p2_stack_bottom_monotone_replace edge k0 st w hpol
    have htime' : StackTimeOrdR2 (penPivots.stepPivots edge st w) :=
      stepPivots_preserves_time_ord rfl hpol htime hmem_w hw_scan
    have hmem' : ∀ c ∈ penPivots.stepPivots edge st w, ∀ m ∈ c.first :: c.laterRev,
        m.1 ∈ seen ++ [w] ∧ m.1 ∈ scanLocalFractals bars :=
      fun c hc m hm =>
        ⟨stepPivots_preserves_mem (S := seen ++ [w]) edge st w (by simp)
          (fun c hc m hm => List.mem_append_left _ (hmem c hc m hm).1) c hc m hm,
         stepPivots_preserves_mem (S := scanLocalFractals bars) edge st w hw_scan
          (fun c hc m hm => (hmem c hc m hm).2) c hc m hm⟩
    have hbest' : ∀ x ∈ seen ++ [w], x.kind = k0 → HasPeakGe x (penPivots.stepPivots edge st w) := by
      intro x hx hxk
      rcases List.mem_append.mp hx with hx_s | hx_w
      · exact stepPivots_preserves_hasPeakGe_all r bars x w hw_scan hpol htime hmem_w hxk (hbest x hx_s hxk)
      · simp only [List.mem_singleton] at hx_w; cases hx_w
        have hpol_w : Chan.Proofs.PenInvariantsPolarity.StackPolInv w.kind st := hxk ▸ hpol
        exact stepPivots_hasPeakGe_self r bars w hw_scan hpol_w htime hmem_w
    have hbb' : StackBottomBestBefore (seen ++ [w]) (penPivots.stepPivots edge st w) := by
      intro cb hcb_last m hm x hx hxm
      -- Case 1: `stepPivots` produced a singleton `[cb]` -> `hbest'` proves NO `x ∈ seen ++ [w]` beats `cb`!
      cases hst' : penPivots.stepPivots edge st w with
      | nil => rw [hst'] at hcb_last; simp at hcb_last
      | cons hd tl =>
        cases tl with
        | nil =>
          rw [hst'] at hcb_last hpol' hbest'
          have hhd_cb : hd = cb := by simpa using hcb_last
          subst hd
          by_contra hne
          have hbet := Bool.eq_true_of_not_eq_false hne
          have hbot : cb.first.1.kind = k0 := by simpa using hpol'.bottom_kind
          have hxk : x.kind = k0 := ((betterExtreme_iff_r2 x cb.first.1).mp hbet).1.trans hbot
          obtain ⟨T, hT, _, hTnb⟩ := hbest' x hx hxk
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
          subst T; simp [hTnb] at hbet
        | cons hd2 tl2 =>
          -- `st'` has length ≥ 2, so `cb` was ALREADY the bottom cluster of `st` and unchanged!
          have hcb_old : st.getLast? = some cb := by
            have hst_ne : st ≠ [] := hpol.nonempty
            cases hst0 : st with
            | nil => exact absurd hst0 hst_ne
            | cons a rest0 =>
              rw [hst0] at hst' hcb_last
              simp only [penPivots.stepPivots] at hst' hcb_last
              rw [hst'] at hcb_last
              split at hst'
              · cases hlink : penPivots.linkPivot edge rest0.head? w with
                | none => rw [hlink] at hst'; rw [← hst'] at hcb_last; exact hcb_last
                | some mw =>
                  rw [hlink] at hst'
                  cases rest0 with
                  | nil => simp at hst'
                  | cons _ _ =>
                    rw [← hst'] at hcb_last
                    simpa [List.getLast?_cons_cons] using hcb_last
              · split at hst'
                · cases hrew : penPivots.rewindPivots edge w (a :: rest0) with
                  | none => rw [hrew, Option.getD_none] at hst'; rw [← hst'] at hcb_last; exact hcb_last
                  | some ys =>
                    rw [hrew, Option.getD_some] at hst'
                    rw [hst0] at hpol htime hmem_w
                    rename_i _ hwk_a
                    obtain ⟨popped, rest', mw, hpop, _, hys_m, _, _, _, _, _⟩ :=
                      rewindPivots_spec r bars w hw_scan (a :: rest0) k0 ys hpol htime hmem_w (fun _ => hwk_a.symm) hrew
                    rw [hys_m] at hst'
                    cases rest' with
                    | nil => simp at hst'
                    | cons r1 rs1 =>
                      rw [← hst'] at hcb_last
                      have hcb_r : (r1 :: rs1).getLast? = some cb := by simpa [List.getLast?_cons_cons] using hcb_last
                      rw [hpop, List.getLast?_append_of_ne_nil _ (by simp)]
                      exact hcb_r
                · cases hlink : penPivots.linkPivot edge (some a) w with
                  | some mw =>
                    rw [hlink] at hst'
                    rw [← hst'] at hcb_last
                    simpa [List.getLast?_cons_cons] using hcb_last
                  | none =>
                    rw [hlink] at hst'
                    cases hrew : penPivots.rewindPivots edge w rest0 with
                    | none => rw [hrew, Option.getD_none] at hst'; rw [← hst'] at hcb_last; exact hcb_last
                    | some ys =>
                      rw [hrew, Option.getD_some] at hst'
                      cases rest0 with
                      | nil => simp [penPivots.rewindPivots] at hrew
                      | cons d ds =>
                        rw [hst0] at hpol htime hmem_w
                        rename_i _ hwk_ne
                        have had : a.first.1.kind ≠ d.first.1.kind := (List.isChain_cons_cons.mp hpol.alt).1
                        have hdw : d.first.1.kind = w.kind := by
                          cases ha1 : a.first.1.kind <;> rw [ha1] at had hwk_ne <;>
                            cases hd1 : d.first.1.kind <;> rw [hd1] at had <;>
                            cases hw1 : w.kind <;> rw [hw1] at hwk_ne <;>
                            first | exact absurd rfl had | exact absurd rfl hwk_ne
                        have hpol_r : Chan.Proofs.PenInvariantsPolarity.StackPolInv k0 (d :: ds) := {
                          nonempty := by simp
                          cluster_eq := fun c hc => hpol.cluster_eq c (by simp [hc])
                          alt := (List.isChain_cons_cons.mp hpol.alt).2
                          bottom_kind := by simpa using hpol.bottom_kind
                        }
                        obtain ⟨popped, rest', mw, hpop, _, hys_m, _, _, _, _, _⟩ :=
                          rewindPivots_spec r bars w hw_scan (d :: ds) k0 ys hpol_r htime.2
                            (fun c hc => hmem_w c (by simp [hc])) (fun _ => hdw) hrew
                        rw [hys_m] at hst'
                        cases rest' with
                        | nil => simp at hst'
                        | cons r1 rs1 =>
                          rw [← hst'] at hcb_last
                          have hcb_r : (r1 :: rs1).getLast? = some cb := by simpa [List.getLast?_cons_cons] using hcb_last
                          rw [List.getLast?_cons_cons, hpop, List.getLast?_append_of_ne_nil _ (by simp)]
                          exact hcb_r
          have hcb_mem_old : cb ∈ st := List.mem_of_getLast? hcb_old
          have hm_lt : m.1.first < w.first := (hmem_w cb hcb_mem_old m hm).2
          rcases List.mem_append.mp hx with hx_s | hx_w
          · exact hbb cb hcb_old m hm x hx_s hxm
          · simp only [List.mem_singleton] at hx_w; subst x; omega
    have hord' : ∀ u ∈ seen ++ [w], ∀ v ∈ ws, u.first < v.first := by
      intro u hu v hv
      rcases List.mem_append.mp hu with hu_s | hu_w
      · exact hord u hu_s v (by simp [hv])
      · simp only [List.mem_singleton] at hu_w; subst hu_w; exact hw_lt v hv
    have hres := ih (seen ++ [w]) (penPivots.stepPivots edge st w) hws_sub hws_pw hord' hpol' htime' hmem' hbest' hbb'
    have happ : seen ++ [w] ++ ws = seen ++ w :: ws := by simp [List.append_assoc]
    rw [happ] at hres; exact hres

private theorem foldl_stepPivots_bottomBestBefore (r : PenRule) (bars : List (MergedBar P))
    {f0 : LocalFractal P} {fs : List (LocalFractal P)}
    (hscan : scanLocalFractals bars = f0 :: fs) :
    let edge : LocalFractal P → LocalFractal P → Bool := fun a b => decide (ValidPenPair r bars a b)
    let st := (scanLocalFractals bars).foldl (penPivots.stepPivots edge) []
    StackBottomBestBefore (scanLocalFractals bars) st := by
  intro edge st
  have hpw := scanLocalFractals_pairwise_first bars
  rw [hscan] at hpw
  obtain ⟨hf0_lt, hfs_pw⟩ := List.pairwise_cons.mp hpw
  have hpol0 : Chan.Proofs.PenInvariantsPolarity.StackPolInv f0.kind [⟨(f0, []), []⟩] := {
    nonempty := by simp
    cluster_eq := by
      intro c hc m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
      simp [penPivots.equalExtreme]
    alt := List.isChain_singleton _
    bottom_kind := by simp
  }
  have htime0 : StackTimeOrdR2 [⟨(f0, []), []⟩] := ⟨by simp, trivial⟩
  have hbest0 : ∀ x ∈ [f0], x.kind = f0.kind → HasPeakGe x [⟨(f0, []), []⟩] := by
    intro x hx _; simp only [List.mem_singleton] at hx; cases hx
    exact ⟨⟨(f0, []), []⟩, by simp, rfl, by simp [penPivots.betterExtreme]⟩
  have hbb0 : StackBottomBestBefore [f0] [⟨(f0, []), []⟩] := by
    intro cb hcb _ _ x hx _
    have hcb_eq : ⟨(f0, []), []⟩ = cb := by simpa using hcb
    subst cb
    simp only [List.mem_singleton] at hx; subst x
    simp [penPivots.betterExtreme]
  have hres := foldl_stepPivots_bottomBestBefore_aux r bars f0.kind fs [f0] [⟨(f0, []), []⟩]
    (fun u hu => by rw [hscan]; exact List.mem_cons_of_mem _ hu)
    hfs_pw
    (fun u hu v hv => by simp only [List.mem_singleton] at hu; subst hu; exact hf0_lt v hv)
    hpol0 htime0
    (by
      intro c hc m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
      exact ⟨by simp, by rw [hscan]; simp⟩)
    hbest0 hbb0
  have hst_eq : st = fs.foldl (penPivots.stepPivots edge) [⟨(f0, []), []⟩] := by
    simp [st, hscan, penPivots.stepPivots]
  rw [hst_eq, hscan]
  exact hres

/-- 在归一化 K 线列上，对 `tie = .preferEarlier`，`saturatePivots` 输出链的末端点必在折栈顶簇 `c_top` 中。 -/
private theorem saturatePivots_last_mem_top_cluster_preferEarlier {policy : InitIncludePolicy} {raw : List (Bar P)}
    {r : PenRule} {bs : List (MergedBar P)} (hnorm : klineNormalize policy raw = bs)
    {f0 : LocalFractal P} {fs : List (LocalFractal P)}
    (hscan : scanLocalFractals bs = f0 :: fs)
    {c_top : PenPivotCluster P} {below : List (PenPivotCluster P)}
    (hst : (scanLocalFractals bs).foldl (penPivots.stepPivots (fun x y => decide (ValidPenPair r bs x y))) [] = c_top :: below)
    (fuel : Nat) :
    let allP := scanLocalFractals bs
    let e : LocalFractal P → LocalFractal P → Bool := fun x y => decide (ValidPenPair r bs x y)
    let anc := (c_top.first.1 :: c_top.first.2).reverse
    ∃ m ∈ c_top.first :: c_top.laterRev,
      (penPivots.saturatePivots .preferEarlier e allP fuel anc).getLast? = some m.1 := by
  intro allP e anc
  have hst_inv : StackInv allP e (c_top :: below) := by
    have hinv := (foldl_stepPivots_inv e allP (fun _ h => h) [] (by simp [StackInv])).1
    rw [hst] at hinv; exact hinv
  have hbb := foldl_stepPivots_bottomBestBefore r bs hscan
  obtain ⟨hpm, hcc⟩ := foldl_stepPivots_clusterComplete r bs hscan
  obtain ⟨hpol, _, _⟩ := foldl_stepPivots_noBypass r bs f0 hscan
  dsimp only at hbb hpm hcc hpol
  rw [hst] at hbb hpm hcc hpol
  obtain ⟨hf_mem, hf_sub, hf_ch⟩ := hst_inv c_top (by simp) c_top.first (by simp)
  have hanc_sub : anc ⊆ allP := by
    intro u hu
    simp only [anc, List.mem_reverse, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · exact hf_mem
    · exact hf_sub hu'
  have hanc_len : (c_top :: below).length ≤ anc.length := by
    have hp_len := pathInClusters_length c_top.first.2 below (hpm.1 c_top.first (by simp))
    simp [anc, hp_len]
  have hanc_last : ∃ m ∈ c_top.first :: c_top.laterRev, anc.getLast? = some m.1 :=
    ⟨c_top.first, by simp, by simp [anc]⟩
  have hanc_sh : ∀ prev below', below = prev :: below' →
      ∃ (pref rest : List (LocalFractal P)) (a : LocalFractal P) (lb : Option (LocalFractal P)),
        anc = pref ++ rest ++ [a] ∧
        rest ≠ [] ∧
        (match lb with
          | none => pref = [] → ∀ r0, rest.head? = some r0 → ∀ x ∈ allP, x.first ≤ r0.first → penPivots.betterExtreme x r0 = false
          | some b => pref.getLast? = some b ∧ ∀ r0, rest.head? = some r0 → PrefixLocked e allP none pref r0) ∧
        (∀ y, InLeftShadowBounded allP e lb rest y → e y a = true →
          ∃ u ∈ prev.first :: prev.laterRev, u.1.first ≤ y.first ∧ e u.1 a = true) := by
    intro prev below' hbc
    have hpath := hpm.1 c_top.first (by simp)
    rw [hbc] at hpath
    cases hc2 : c_top.first.2 with
    | nil => rw [hc2] at hpath; cases hpath
    | cons p0 ps =>
      rw [hc2] at hpath
      obtain ⟨hp0_prev, hpath_ps⟩ := hpath
      refine ⟨[], (p0 :: ps).reverse, c_top.first.1, none, by simp [anc, hc2], by simp, ?_, ?_⟩
      · intro _ r0 hr0 x hx hx_le
        have hr0_bot : ∃ cb, (c_top :: below).getLast? = some cb ∧ ∃ m ∈ cb.first :: cb.laterRev, m.1 = r0 := by
          have haux : ∀ (ql : List (LocalFractal P)) (cl : List (PenPivotCluster P)),
              ql ≠ [] → PathInClusters ql cl →
              ∀ q0, ql.reverse.head? = some q0 →
              ∃ cb, cl.getLast? = some cb ∧ ∃ m ∈ cb.first :: cb.laterRev, m.1 = q0 := by
            intro ql
            induction ql with
            | nil => intro _ h; exact absurd rfl h
            | cons q qs ihq =>
              intro cl _ hpath_q q0 hq0
              cases cl with
              | nil => cases hpath_q
              | cons d ds =>
                cases qs with
                | nil =>
                  cases ds with
                  | nil =>
                    have hqq0 : q = q0 := by simpa using hq0
                    subst q0
                    exact ⟨d, by simp, hpath_q.1⟩
                  | cons _ _ => cases hpath_q.2
                | cons q' qs' =>
                  have hds_ne : ds ≠ [] := by cases ds with | nil => cases hpath_q.2 | cons _ _ => simp
                  have hq0' : (q' :: qs').reverse.head? = some q0 := by
                    rw [List.reverse_cons, List.head?_append_of_ne_nil _ (by simp)] at hq0
                    exact hq0
                  obtain ⟨cb, hcb_last, hm_cb⟩ := ihq ds (by simp) hpath_q.2 q0 hq0'
                  cases hds : ds with
                  | nil => exact absurd hds hds_ne
                  | cons d' ds' =>
                    rw [hds] at hcb_last
                    exact ⟨cb, by simpa [List.getLast?_cons_cons] using hcb_last, hm_cb⟩
          obtain ⟨cb, hcb, hm⟩ := haux (p0 :: ps) (prev :: below') (by simp) ⟨hp0_prev, hpath_ps⟩ r0 hr0
          exact ⟨cb, by rw [hbc]; simpa [List.getLast?_cons_cons] using hcb, hm⟩
        obtain ⟨cb, hcb_last, m_cb, hm_cb, hm_cb1⟩ := hr0_bot
        have hcb_mem : cb ∈ c_top :: below := List.mem_of_getLast? hcb_last
        have hr0_eq_cb : penPivots.equalExtreme r0 cb.first.1 = true := by
          rw [← hm_cb1]; exact hpol.cluster_eq cb hcb_mem m_cb hm_cb
        have hnb_cb := hbb cb hcb_last m_cb hm_cb x hx (hm_cb1.symm ▸ hx_le)
        by_contra hne
        have hbet_x := Bool.eq_true_of_not_eq_false hne
        have hbet_cb := betterExtreme_of_eq_right hbet_x hr0_eq_cb
        simp [hnb_cb] at hbet_cb
      · intro y hy_sh hya
        rw [inLeftShadowBounded_none_iff] at hy_sh
        have hy_sh' : InLeftShadow allP e (ps.reverse ++ [p0]) y := by simpa [List.reverse_cons] using hy_sh
        obtain ⟨m', hm', hm'1⟩ := inLeftShadow_reverse_mem_cluster hpol.cluster_eq hcc [c_top] prev below'
          (by simp [hbc]) p0 ps hp0_prev hpath_ps y hy_sh'
        exact ⟨m', hm', by rw [hm'1], hm'1.symm ▸ hya⟩
  suffices ∀ (k : Nat) (xs : List (LocalFractal P)),
      xs ⊆ allP → xs.IsChain (EdgeRel e) → (c_top :: below).length ≤ xs.length →
      (∃ m ∈ c_top.first :: c_top.laterRev, xs.getLast? = some m.1) →
      (∀ prev below', below = prev :: below' →
        ∃ (pref rest : List (LocalFractal P)) (a : LocalFractal P) (lb : Option (LocalFractal P)),
          xs = pref ++ rest ++ [a] ∧
          rest ≠ [] ∧
          (match lb with
            | none => pref = [] → ∀ r0, rest.head? = some r0 → ∀ x ∈ allP, x.first ≤ r0.first → penPivots.betterExtreme x r0 = false
            | some b => pref.getLast? = some b ∧ ∀ r0, rest.head? = some r0 → PrefixLocked e allP none pref r0) ∧
          (∀ y, InLeftShadowBounded allP e lb rest y → e y a = true →
            ∃ u ∈ prev.first :: prev.laterRev, u.1.first ≤ y.first ∧ e u.1 a = true)) →
      ∃ m ∈ c_top.first :: c_top.laterRev,
        (penPivots.saturatePivots .preferEarlier e allP k xs).getLast? = some m.1 by
    exact this fuel anc hanc_sub hf_ch hanc_len hanc_last hanc_sh
  intro k
  induction k with
  | zero => intro xs _ _ _ hlast _; exact hlast
  | succ k ih =>
    intro xs hsub hch hlen hlast hsh
    unfold penPivots.saturatePivots
    cases hrep : penPivots.penRepair .preferEarlier e allP none xs with
    | none => exact hlast
    | some ys =>
      obtain ⟨hys_sub, hys_ch, _⟩ := penRepair_preserves_sub_chain .preferEarlier e allP xs none ys hsub hch (by simp) hrep
      have hys_len : (c_top :: below).length ≤ ys.length :=
        le_trans hlen (penRepair_length_le .preferEarlier e allP xs none ys hrep)
      obtain ⟨hys_last, hys_sh⟩ :=
        penRepair_preferEarlier_preserves_top_cluster hnorm hscan hst xs ys hsub hch hlen hlast hsh hrep
      exact ih ys hys_sub hys_ch hys_len hys_last hys_sh

/-! ## 第八层：顶簇保持合流与规范化尾部局部性（私有） -/

/-- 在归一化 K 线列上，任意破平策略下 `saturatePivots` 输出链的末端点落入折栈顶簇 `c_top`。 -/
private theorem saturatePivots_last_mem_top_cluster {policy : InitIncludePolicy} {raw : List (Bar P)}
    {r : PenRule} {tie : PenTiePolicy} {bs : List (MergedBar P)} (hnorm : klineNormalize policy raw = bs)
    {f0 : LocalFractal P} {fs : List (LocalFractal P)}
    (hscan : scanLocalFractals bs = f0 :: fs)
    {c_top : PenPivotCluster P} {below : List (PenPivotCluster P)}
    (hst : (scanLocalFractals bs).foldl (penPivots.stepPivots (fun x y => decide (ValidPenPair r bs x y))) [] = c_top :: below)
    (fuel : Nat) :
    let allP := scanLocalFractals bs
    let e : LocalFractal P → LocalFractal P → Bool := fun x y => decide (ValidPenPair r bs x y)
    let anc := (c_top.first.1 :: c_top.first.2).reverse
    ∃ m ∈ c_top.first :: c_top.laterRev,
      (penPivots.saturatePivots tie e allP fuel anc).getLast? = some m.1 := by
  cases tie with
  | preferEarlier => exact saturatePivots_last_mem_top_cluster_preferEarlier hnorm hscan hst fuel
  | preferLater => exact saturatePivots_last_mem_top_cluster_preferLater hnorm hscan hst fuel

private theorem equalExtreme_symm_r2 {x y : LocalFractal P}
    (h : penPivots.equalExtreme x y = true) : penPivots.equalExtreme y x = true := by
  rw [equalExtreme_iff_r2] at h ⊢
  exact ⟨h.1.symm, h.2.symm⟩

private theorem equalExtreme_trans_r2 {x y z : LocalFractal P}
    (h1 : penPivots.equalExtreme x y = true) (h2 : penPivots.equalExtreme y z = true) :
    penPivots.equalExtreme x z = true := by
  rw [equalExtreme_iff_r2] at h1 h2 ⊢
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

private theorem saturatePivots_one (tie : PenTiePolicy)
    (e : LocalFractal P → LocalFractal P → Bool) (S : List (LocalFractal P))
    (xs : List (LocalFractal P)) :
    penPivots.saturatePivots tie e S 1 xs = (penPivots.penRepair tie e S none xs).getD xs := by
  simp only [penPivots.saturatePivots]
  cases penPivots.penRepair tie e S none xs <;> rfl

private theorem saturatePivots_of_repair_none (tie : PenTiePolicy)
    (e : LocalFractal P → LocalFractal P → Bool) (S : List (LocalFractal P))
    (xs : List (LocalFractal P)) (hnone : penPivots.penRepair tie e S none xs = none) :
    ∀ k, penPivots.saturatePivots tie e S k xs = xs := by
  intro k
  cases k with
  | zero => rfl
  | succ k' => simp [penPivots.saturatePivots, hnone]

private theorem saturatePivots_add (tie : PenTiePolicy)
    (e : LocalFractal P → LocalFractal P → Bool) (S : List (LocalFractal P))
    (m n : Nat) (xs : List (LocalFractal P)) :
    penPivots.saturatePivots tie e S (m + n) xs =
      penPivots.saturatePivots tie e S n (penPivots.saturatePivots tie e S m xs) := by
  induction m generalizing xs with
  | zero => simp [penPivots.saturatePivots]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [penPivots.saturatePivots]
    cases hrep : penPivots.penRepair tie e S none xs with
    | none => exact (saturatePivots_of_repair_none tie e S xs hrep n).symm
    | some ys => exact ih ys

private theorem saturatePivots_preserves_sub_chain_len (tie : PenTiePolicy)
    (e : LocalFractal P → LocalFractal P → Bool) (S : List (LocalFractal P))
    (k : Nat) (xs : List (LocalFractal P))
    (hsub : xs ⊆ S) (hch : xs.IsChain (EdgeRel e)) :
    penPivots.saturatePivots tie e S k xs ⊆ S ∧
    (penPivots.saturatePivots tie e S k xs).IsChain (EdgeRel e) ∧
    xs.length ≤ (penPivots.saturatePivots tie e S k xs).length := by
  induction k generalizing xs with
  | zero => exact ⟨hsub, hch, le_refl _⟩
  | succ k ih =>
    simp only [penPivots.saturatePivots]
    cases hrep : penPivots.penRepair tie e S none xs with
    | none => exact ⟨hsub, hch, le_refl _⟩
    | some ys =>
      obtain ⟨hys_sub, hys_ch, _⟩ := penRepair_preserves_sub_chain tie e S xs none ys hsub hch (by simp) hrep
      have hlen := penRepair_length_le tie e S xs none ys hrep
      obtain ⟨h1, h2, h3⟩ := ih ys hys_sub hys_ch
      exact ⟨h1, h2, le_trans hlen h3⟩

private theorem rewindPivots_some_head_fst (e : LocalFractal P → LocalFractal P → Bool)
    (x : LocalFractal P) :
    ∀ (st st' : List (PenPivotCluster P)),
      penPivots.rewindPivots e x st = some st' →
      ∃ m rest', st' = ⟨m, []⟩ :: rest' ∧ m.1 = x
  | [], _, h => by simp [penPivots.rewindPivots] at h
  | p :: rest, st', h => by
    unfold penPivots.rewindPivots at h
    split at h
    · cases hlk : penPivots.linkPivot e rest.head? x with
      | some m =>
        rw [hlk] at h
        cases Option.some.inj h
        exact ⟨m, rest, rfl, (linkPivot_some_info hlk).1⟩
      | none =>
        rw [hlk] at h
        cases rest with
        | nil => cases h
        | cons _ earlier => exact rewindPivots_some_head_fst e x earlier st' h
    · cases h
termination_by st => st.length

private theorem stepPivots_ne_nil (e : LocalFractal P → LocalFractal P → Bool)
    (st : List (PenPivotCluster P)) (x : LocalFractal P) (hne : st ≠ []) :
    penPivots.stepPivots e st x ≠ [] := by
  cases st with
  | nil => exact absurd rfl hne
  | cons a rest =>
    unfold penPivots.stepPivots
    dsimp only
    split
    · cases penPivots.linkPivot e rest.head? x <;> simp
    · split
      · cases hrw : penPivots.rewindPivots e x (a :: rest) with
        | none => simp
        | some st' =>
          obtain ⟨m, rest', rfl, _⟩ := rewindPivots_some_head_fst e x _ _ hrw
          simp
      · cases penPivots.linkPivot e (some a) x with
        | some m => simp
        | none =>
          cases hrw : penPivots.rewindPivots e x rest with
          | none => simp
          | some st' =>
            obtain ⟨m, rest', rfl, _⟩ := rewindPivots_some_head_fst e x _ _ hrw
            simp

private theorem foldl_stepPivots_ne_nil_of_cons (e : LocalFractal P → LocalFractal P → Bool)
    (f0 : LocalFractal P) (fs : List (LocalFractal P)) :
    (f0 :: fs).foldl (penPivots.stepPivots e) [] ≠ [] := by
  have haux : ∀ (l : List (LocalFractal P)) (acc : List (PenPivotCluster P)),
      acc ≠ [] → l.foldl (penPivots.stepPivots e) acc ≠ [] := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons x xs ih =>
      intro acc h
      exact ih (penPivots.stepPivots e acc x) (stepPivots_ne_nil e acc x h)
  exact haux fs [⟨(f0, []), []⟩] (by simp)

private theorem stepPivots_append_z_cases (e : LocalFractal P → LocalFractal P → Bool)
    (c0 : PenPivotCluster P) (below0 : List (PenPivotCluster P)) (z : LocalFractal P) :
    let st1 := penPivots.stepPivots e (c0 :: below0) z
    st1 = c0 :: below0 ∨
    (∃ m rest', st1 = ⟨m, []⟩ :: rest' ∧ m.1 = z) ∨
    (∃ m, penPivots.equalExtreme z c0.first.1 = true ∧ m.1 = z ∧
      st1 = { c0 with laterRev := m :: c0.laterRev } :: below0) := by
  intro st1
  dsimp only [st1]
  unfold penPivots.stepPivots
  dsimp only
  split
  · rename_i heq
    cases hlk : penPivots.linkPivot e below0.head? z with
    | none => left; rfl
    | some m =>
      right; right
      exact ⟨m, heq, (linkPivot_some_info hlk).1, rfl⟩
  · split
    · cases hrw : penPivots.rewindPivots e z (c0 :: below0) with
      | none => left; rfl
      | some st' =>
        right; left
        exact rewindPivots_some_head_fst e z _ _ hrw
    · cases hlk : penPivots.linkPivot e (some c0) z with
      | some m =>
        right; left
        exact ⟨m, c0 :: below0, rfl, (linkPivot_some_info hlk).1⟩
      | none =>
        cases hrw : penPivots.rewindPivots e z below0 with
        | none => left; rfl
        | some st' =>
          right; left
          exact rewindPivots_some_head_fst e z _ _ hrw

private theorem penRepair_preferLater_stay_z (e : LocalFractal P → LocalFractal P → Bool)
    (A : List (LocalFractal P)) (z : LocalFractal P)
    (he_opp : ∀ x y, e x y = true → x.kind ≠ y.kind)
    (hz_max : ∀ u ∈ A ++ [z], u.first ≤ z.first) :
    ∀ (p : List (LocalFractal P)) (prior : Option (LocalFractal P)) (v : List (LocalFractal P))
      (a' : LocalFractal P),
      penPivots.penRepair .preferLater e (A ++ [z]) prior (p ++ [z]) = some v →
      v.getLast? = some a' →
      penPivots.equalExtreme a' z = true →
      (p = [] → prior = none → ∀ x ∈ A ++ [z], penPivots.equalExtreme x z = true →
        ∀ w ∈ A ++ [z], e w x = false) →
      v.getLast? = some z := by
  intro p
  induction p with
  | nil =>
    intro prior v a' hrep hv_last ha'_eq hno_prep
    simp only [List.nil_append] at hrep
    unfold penPivots.penRepair at hrep
    dsimp only at hrep
    have hprep_none : (if prior.isNone then (z :: (A ++ [z])).findSome? (fun x =>
        if penPivots.equalExtreme x z && ([] : List (LocalFractal P)).head?.all (e x ·) then
          ((A ++ [z]).find? (e · x)).map (·, x)
        else none) else none) = none := by
      cases prior with
      | some _ => simp
      | none =>
        simp only [Option.isNone_none, ↓reduceIte, List.head?_nil, Option.all_none, Bool.and_true]
        rw [list_findSome?_eq_none_iff_r2]
        intro x hx
        have hx_mem : x ∈ A ++ [z] := by
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact List.mem_append_right _ (by simp)
          · exact hx'
        split
        · rename_i hxe
          have hf_none : (A ++ [z]).find? (e · x) = none := by
            rw [list_find?_eq_none_iff_r2]
            exact hno_prep rfl rfl x hx_mem hxe
          simp [hf_none]
        · rfl
    rw [hprep_none] at hrep
    cases happ : (if ([] : List (LocalFractal P)).head?.isNone then
        (z :: (A ++ [z])).findSome? (fun x =>
          if penPivots.equalExtreme x z && prior.all (e · x) then
            ((A ++ [z]).find? (e x ·)).map (x, ·)
          else none) else none) with
    | some pair =>
      rcases pair with ⟨x, w⟩
      rw [happ] at hrep
      cases Option.some.inj hrep
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hv_last
      subst a'
      simp only [List.head?_nil, Option.isNone_none, ↓reduceIte] at happ
      obtain ⟨x0, _, h_body⟩ := list_findSome?_eq_some_mem_r2 happ
      split at h_body
      · rename_i hcond
        have hxe : penPivots.equalExtreme x0 z = true := (Bool.and_eq_true _ _).mp hcond |>.1
        obtain ⟨w', hw'_find, hw'_eq⟩ := Option.map_eq_some_iff.mp h_body
        have hxx0 : x0 = x := (Prod.mk.inj hw'_eq).1
        have hww' : w' = w := (Prod.mk.inj hw'_eq).2
        subst x0; subst w'
        have hexw : e x w = true := (list_find?_eq_some_mem_r2 hw'_find).2
        have hk_opp : x.kind ≠ w.kind := he_opp x w hexw
        have hkx : x.kind = z.kind := (equalExtreme_iff_r2 x z).mp hxe |>.1
        have hkw : w.kind = z.kind := (equalExtreme_iff_r2 w z).mp ha'_eq |>.1
        exact absurd (hkx.trans hkw.symm) hk_opp
      · cases h_body
    | none =>
      rw [happ] at hrep
      dsimp only at hrep
      split at hrep
      · rename_i x hrepl
        cases Option.some.inj hrep
        simp only [List.getLast?_singleton, Option.some.injEq] at hv_last
        subst a'
        obtain ⟨hx_mem, hx_cond⟩ := list_find?_eq_some_mem_r2 hrepl
        have hpref : penPivots.preferPivot .preferLater x z = true :=
          (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hx_cond).1 |>.1
        have hnbet : penPivots.betterExtreme x z = false := not_betterExtreme_of_eq (equalExtreme_symm_r2 ha'_eq)
        simp only [penPivots.preferPivot, hnbet, Bool.false_or, ha'_eq, Bool.true_and,
          reduceCtorEq, ↓reduceIte, decide_eq_true_eq] at hpref
        have hle := hz_max x hx_mem
        omega
      · simp [penPivots.penRepair] at hrep
  | cons b0 p_rest ih =>
    intro prior v a' hrep hv_last ha'_eq _
    simp only [List.cons_append] at hrep
    unfold penPivots.penRepair at hrep
    dsimp only at hrep
    have happ_none : (if (p_rest ++ [z]).head?.isNone then
        (b0 :: (A ++ [z])).findSome? (fun x =>
          if penPivots.equalExtreme x b0 && prior.all (e · x) then
            ((A ++ [z]).find? (e x ·)).map (x, ·)
          else none) else none) = none := by
      cases p_rest <;> simp
    rw [happ_none] at hrep
    cases hprep : (if prior.isNone then
        (b0 :: (A ++ [z])).findSome? (fun x =>
          if penPivots.equalExtreme x b0 && (p_rest ++ [z]).head?.all (e x ·) then
            ((A ++ [z]).find? (e · x)).map (·, x)
          else none) else none) with
    | some pair =>
      rcases pair with ⟨u, w⟩
      rw [hprep] at hrep
      dsimp only at hrep
      cases Option.some.inj hrep
      rw [show u :: w :: (p_rest ++ [z]) = (u :: w :: p_rest) ++ [z] by rfl,
        List.getLast?_append_of_ne_nil _ (by simp)]
      rfl
    | none =>
      rw [hprep] at hrep
      dsimp only at hrep
      split at hrep
      · rename_i x _
        cases Option.some.inj hrep
        rw [show x :: (p_rest ++ [z]) = (x :: p_rest) ++ [z] by rfl,
          List.getLast?_append_of_ne_nil _ (by simp)]
        rfl
      · split at hrep
        · rename_i x y _
          cases Option.some.inj hrep
          rw [show b0 :: x :: y :: (p_rest ++ [z]) = (b0 :: x :: y :: p_rest) ++ [z] by rfl,
            List.getLast?_append_of_ne_nil _ (by simp)]
          rfl
        · cases hrec : penPivots.penRepair .preferLater e (A ++ [z]) (some b0) (p_rest ++ [z]) with
          | none => rw [hrec] at hrep; cases hrep
          | some v_tail =>
            rw [hrec] at hrep
            cases Option.some.inj hrep
            have hvt_ne : v_tail ≠ [] := by
              have hlen := penRepair_length_le .preferLater e (A ++ [z]) (p_rest ++ [z]) (some b0) v_tail hrec
              intro h; rw [h] at hlen; simp at hlen
            have hgl : (b0 :: v_tail).getLast? = v_tail.getLast? := by
              cases v_tail with
              | nil => exact absurd rfl hvt_ne
              | cons _ _ => exact List.getLast?_cons_cons
            rw [hgl] at hv_last ⊢
            exact ih (some b0) v_tail a' hrec hv_last ha'_eq (fun _ h => by cases h)

private theorem penRepair_preferEarlier_first_hit_z (e : LocalFractal P → LocalFractal P → Bool)
    (A : List (LocalFractal P)) (z : LocalFractal P)
    (he_opp : ∀ x y, e x y = true → x.kind ≠ y.kind)
    (hz_gt : ∀ u ∈ A, u.first < z.first) :
    ∀ (p : List (LocalFractal P)) (a : LocalFractal P) (prior : Option (LocalFractal P))
      (ys : List (LocalFractal P)),
      a ∈ A →
      penPivots.equalExtreme a z = true →
      penPivots.penRepair .preferEarlier e (A ++ [z]) prior (p ++ [a]) = some ys →
      ys.getLast? = some z →
      p = [] ∧ prior = none ∧ 2 ≤ ys.length ∧
        ∀ x ∈ A, penPivots.equalExtreme x a = true → ∀ w ∈ A ++ [z], e w x = false := by
  intro p
  induction p with
  | nil =>
    intro a prior ys ha_mem ha_eq hrep hys_last
    simp only [List.nil_append] at hrep
    unfold penPivots.penRepair at hrep
    dsimp only at hrep
    cases hprep : (if prior.isNone then
        (a :: (A ++ [z])).findSome? (fun x =>
          if penPivots.equalExtreme x a && ([] : List (LocalFractal P)).head?.all (e x ·) then
            ((A ++ [z]).find? (e · x)).map (·, x)
          else none) else none) with
    | some pair =>
      rcases pair with ⟨w, x⟩
      rw [hprep] at hrep
      cases Option.some.inj hrep
      have hxz : x = z := by simpa using hys_last
      subst x
      cases prior with
      | some _ => simp at hprep
      | none =>
        simp only [Option.isNone_none, ↓reduceIte, List.head?_nil, Option.all_none, Bool.and_true] at hprep
        have hsplit : a :: (A ++ [z]) = (a :: A) ++ [z] := rfl
        rw [hsplit, list_findSome?_append_singleton] at hprep
        have hpref_none : (a :: A).findSome? (fun x =>
            if penPivots.equalExtreme x a = true then ((A ++ [z]).find? (e · x)).map (·, x) else none) = none := by
          cases hleft : (a :: A).findSome? (fun x =>
              if penPivots.equalExtreme x a = true then ((A ++ [z]).find? (e · x)).map (·, x) else none) with
          | none => rfl
          | some pr =>
            rw [hleft] at hprep
            have hprz : pr = (w, z) := by simpa using hprep
            subst pr
            obtain ⟨x0, hx0_mem, hx0_body⟩ := list_findSome?_eq_some_mem_r2 hleft
            split at hx0_body
            · obtain ⟨w', _, hw'_eq⟩ := Option.map_eq_some_iff.mp hx0_body
              have hx0z : x0 = z := (Prod.mk.inj hw'_eq).2
              subst x0
              have hz_in_A : z ∈ A := by
                simp only [List.mem_cons] at hx0_mem
                rcases hx0_mem with rfl | h'
                · exact ha_mem
                · exact h'
              have := hz_gt z hz_in_A
              omega
            · cases hx0_body
        refine ⟨rfl, rfl, by simp, ?_⟩
        intro x hx_mem hxe w' hw'_mem
        have hnone_all := (list_findSome?_eq_none_iff_r2.mp hpref_none) x (List.mem_cons_of_mem _ hx_mem)
        simp only [hxe, ↓reduceIte, Option.map_eq_none_iff] at hnone_all
        exact (list_find?_eq_none_iff_r2.mp hnone_all) w' hw'_mem
    | none =>
      rw [hprep] at hrep
      cases happ : (if ([] : List (LocalFractal P)).head?.isNone then
          (a :: (A ++ [z])).findSome? (fun x =>
            if penPivots.equalExtreme x a && prior.all (e · x) then
              ((A ++ [z]).find? (e x ·)).map (x, ·)
            else none) else none) with
      | some pair =>
        rcases pair with ⟨x, w⟩
        rw [happ] at hrep
        cases Option.some.inj hrep
        have hwz : w = z := by simpa using hys_last
        subst w
        simp only [List.head?_nil, Option.isNone_none, ↓reduceIte] at happ
        obtain ⟨x0, _, h_body⟩ := list_findSome?_eq_some_mem_r2 happ
        split at h_body
        · rename_i hcond
          have hxe : penPivots.equalExtreme x0 a = true := (Bool.and_eq_true _ _).mp hcond |>.1
          obtain ⟨w', hw'_find, hw'_eq⟩ := Option.map_eq_some_iff.mp h_body
          have hxx0 : x0 = x := (Prod.mk.inj hw'_eq).1
          have hww' : w' = z := (Prod.mk.inj hw'_eq).2
          subst x0; subst w'
          have hexz : e x z = true := (list_find?_eq_some_mem_r2 hw'_find).2
          have hkx : x.kind = a.kind := (equalExtreme_iff_r2 x a).mp hxe |>.1
          have hka : a.kind = z.kind := (equalExtreme_iff_r2 a z).mp ha_eq |>.1
          exact absurd (hkx.trans hka) (he_opp x z hexz)
        · cases h_body
      | none =>
        rw [happ] at hrep
        dsimp only at hrep
        split at hrep
        · rename_i x hrepl
          cases Option.some.inj hrep
          have hxz : x = z := by simpa using hys_last
          subst x
          obtain ⟨_, hx_cond⟩ := list_find?_eq_some_mem_r2 hrepl
          have hpref : penPivots.preferPivot .preferEarlier z a = true :=
            (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hx_cond).1 |>.1
          have hza_eq : penPivots.equalExtreme z a = true := equalExtreme_symm_r2 ha_eq
          have hnbet : penPivots.betterExtreme z a = false := not_betterExtreme_of_eq ha_eq
          simp only [penPivots.preferPivot, hnbet, Bool.false_or, hza_eq, Bool.true_and,
            ↓reduceIte, decide_eq_true_eq] at hpref
          have := hz_gt a ha_mem
          omega
        · simp [penPivots.penRepair] at hrep
  | cons b0 p_rest ih =>
    intro a prior ys ha_mem ha_eq hrep hys_last
    simp only [List.cons_append] at hrep
    unfold penPivots.penRepair at hrep
    dsimp only at hrep
    have haz_ne : a ≠ z := by intro h; subst h; have := hz_gt a ha_mem; omega
    have happ_none : (if (p_rest ++ [a]).head?.isNone then
        (b0 :: (A ++ [z])).findSome? (fun x =>
          if penPivots.equalExtreme x b0 && prior.all (e · x) then
            ((A ++ [z]).find? (e x ·)).map (x, ·)
          else none) else none) = none := by
      cases p_rest <;> simp
    rw [happ_none] at hrep
    cases hprep : (if prior.isNone then
        (b0 :: (A ++ [z])).findSome? (fun x =>
          if penPivots.equalExtreme x b0 && (p_rest ++ [a]).head?.all (e x ·) then
            ((A ++ [z]).find? (e · x)).map (·, x)
          else none) else none) with
    | some pair =>
      rcases pair with ⟨u, w⟩
      rw [hprep] at hrep
      dsimp only at hrep
      cases Option.some.inj hrep
      rw [show u :: w :: (p_rest ++ [a]) = (u :: w :: p_rest) ++ [a] by rfl,
        List.getLast?_append_of_ne_nil _ (by simp)] at hys_last
      exact absurd (Option.some.inj hys_last) haz_ne
    | none =>
      rw [hprep] at hrep
      dsimp only at hrep
      split at hrep
      · rename_i x _
        cases Option.some.inj hrep
        rw [show x :: (p_rest ++ [a]) = (x :: p_rest) ++ [a] by rfl,
          List.getLast?_append_of_ne_nil _ (by simp)] at hys_last
        exact absurd (Option.some.inj hys_last) haz_ne
      · split at hrep
        · rename_i x y _
          cases Option.some.inj hrep
          rw [show b0 :: x :: y :: (p_rest ++ [a]) = (b0 :: x :: y :: p_rest) ++ [a] by rfl,
            List.getLast?_append_of_ne_nil _ (by simp)] at hys_last
          exact absurd (Option.some.inj hys_last) haz_ne
        · cases hrec : penPivots.penRepair .preferEarlier e (A ++ [z]) (some b0) (p_rest ++ [a]) with
          | none => rw [hrec] at hrep; cases hrep
          | some ys_tail =>
            rw [hrec] at hrep
            cases Option.some.inj hrep
            have hyt_ne : ys_tail ≠ [] := by
              have hlen := penRepair_length_le .preferEarlier e (A ++ [z]) (p_rest ++ [a]) (some b0) ys_tail hrec
              intro h; rw [h] at hlen; simp at hlen
            have hgl : (b0 :: ys_tail).getLast? = ys_tail.getLast? := by
              cases ys_tail with
              | nil => exact absurd rfl hyt_ne
              | cons _ _ => exact List.getLast?_cons_cons
            rw [hgl] at hys_last
            have hres := ih a (some b0) ys_tail ha_mem ha_eq hrec hys_last
            cases hres.2.1

/-- 若 `bars ++ [b]` 是某条原始 K 线列经 `klineNormalize` 的输出，且追加前后 `penPivots` 都有末分型，
则追加后的末分型要么等于追加前的末分型，要么中心落在 `bars` 的末根位置。 -/
private theorem tail_locality_normalized {policy : InitIncludePolicy} {raw : List (Bar P)}
    {r : PenRule} {tie : PenTiePolicy} {bars : List (MergedBar P)} {b : MergedBar P}
    (hnorm : klineNormalize policy raw = bars ++ [b])
    {f g : LocalFractal P}
    (hf : (penPivots r bars tie).getLast? = some f)
    (hg : (penPivots r (bars ++ [b]) tie).getLast? = some g) :
    g = f ∨ g.center + 1 = bars.length := by
  rcases scanLocalFractals_append_cases bars b with hscan_eq | ⟨z, hscan1, hz_center⟩
  · left
    rw [penPivots_eq_of_scan_eq r tie bars b hscan_eq] at hg
    rw [hf] at hg
    exact (Option.some.inj hg).symm
  · set A := scanLocalFractals bars
    have hA_ne : A ≠ [] := by
      intro hnil
      have hpp : penPivots r bars tie = [] := by
        simp [penPivots, show scanLocalFractals bars = [] from hnil, penPivots.saturatePivots, penPivots.penRepair]
      rw [hpp] at hf
      simp at hf
    cases hA_eq : A with
    | nil => exact absurd hA_eq hA_ne
    | cons f0 fs =>
      have hscan0 : scanLocalFractals bars = f0 :: fs := hA_eq
      have hscan1_cons : scanLocalFractals (bars ++ [b]) = f0 :: (fs ++ [z]) := by
        rw [hscan1, hA_eq, List.cons_append]
      set e0 : LocalFractal P → LocalFractal P → Bool := fun x y => decide (ValidPenPair r bars x y)
      set e1 : LocalFractal P → LocalFractal P → Bool := fun x y => decide (ValidPenPair r (bars ++ [b]) x y)
      have he : ∀ x ∈ A, ∀ y ∈ A, e1 x y = e0 x y := by
        intro x hx y hy
        simp only [e0, e1, decide_eq_decide]
        exact validPenPair_append_iff r bars b hx hy
      have he1_opp : ∀ x y, e1 x y = true → x.kind ≠ y.kind :=
        fun x y h => (of_decide_eq_true h).1
      have hpw1 := scanLocalFractals_pairwise_first (bars ++ [b])
      rw [hscan1] at hpw1
      have hz_gt : ∀ u ∈ A, u.first < z.first := by
        intro u hu
        exact (List.pairwise_append.mp hpw1).2.2 u hu z (by simp)
      have hz_max : ∀ u ∈ A ++ [z], u.first ≤ z.first := by
        intro u hu
        simp only [List.mem_append, List.mem_singleton] at hu
        rcases hu with huA | rfl
        · exact le_of_lt (hz_gt u huA)
        · exact le_refl _
      set st0 := A.foldl (penPivots.stepPivots e0) []
      have hst0_ne : st0 ≠ [] := by
        show (scanLocalFractals bars).foldl (penPivots.stepPivots e0) [] ≠ []
        rw [hscan0]
        exact foldl_stepPivots_ne_nil_of_cons e0 f0 fs
      cases hst0_eq : st0 with
      | nil => exact absurd hst0_eq hst0_ne
      | cons c0 below0 =>
        have hst0_inv : StackInv A e0 (c0 :: below0) := by
          have h := (foldl_stepPivots_inv e0 A (fun _ h => h) [] (by simp [StackInv])).1
          simpa only [st0, hst0_eq] using h
        have hfold_congr : A.foldl (penPivots.stepPivots e1) [] = c0 :: below0 := by
          rw [foldl_stepPivots_congr he A (fun _ h => h) [] (by simp [StackInv])]
          exact hst0_eq
        set st1 := (scanLocalFractals (bars ++ [b])).foldl (penPivots.stepPivots e1) []
        have hst1_step : st1 = penPivots.stepPivots e1 (c0 :: below0) z := by
          dsimp only [st1]
          rw [hscan1, List.foldl_append, List.foldl_cons, List.foldl_nil, hfold_congr]
        set anc0 := (c0.first.1 :: c0.first.2).reverse
        have hanc0_sub : anc0 ⊆ A := by
          obtain ⟨hm1, hm2, _⟩ := hst0_inv c0 (by simp) c0.first (by simp)
          intro u hu
          simp only [anc0, List.mem_reverse, List.mem_cons] at hu
          rcases hu with rfl | hu'
          · exact hm1
          · exact hm2 hu'
        have hanc0_ch0 : anc0.IsChain (EdgeRel e0) :=
          (hst0_inv c0 (by simp) c0.first (by simp)).2.2
        have hpp0_eq : penPivots r bars tie =
            penPivots.saturatePivots tie e0 A (2 * A.length ^ 2 + 1) anc0 := by
          unfold penPivots
          dsimp only
          change penPivots.saturatePivots tie e0 A (2 * A.length ^ 2 + 1)
              ((st0.head?.map (fun c => (c.first.1 :: c.first.2).reverse)).getD []) = _
          rw [hst0_eq]; rfl
        have hfix0 : penPivots.penRepair tie e0 A none
            (penPivots.saturatePivots tie e0 A (2 * A.length ^ 2 + 1) anc0) = none := by
          have h := Chan.Proofs.PenInvariantsBudget.r5_saturatePivots_reaches_fixpoint r bars tie
          dsimp only at h
          change penPivots.penRepair tie e0 A none
              (penPivots.saturatePivots tie e0 A (2 * A.length ^ 2 + 1)
                ((st0.head?.map (fun c => (c.first.1 :: c.first.2).reverse)).getD [])) = none at h
          rw [hst0_eq] at h
          exact h
        have hsat0_extra : ∀ N, 2 * A.length ^ 2 + 1 ≤ N →
            penPivots.saturatePivots tie e0 A N anc0 = penPivots r bars tie := by
          intro N hle
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
          rw [saturatePivots_add, saturatePivots_of_repair_none tie e0 A _ hfix0 d, ← hpp0_eq]
        set N1 := 2 * (A ++ [z]).length ^ 2 + 1
        have hN1_ge : 2 * A.length ^ 2 + 1 ≤ N1 := by
          dsimp only [N1]
          rw [List.length_append, List.length_singleton]
          have hsq : A.length ^ 2 ≤ (A.length + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ _) 2
          omega
        rcases stepPivots_append_z_cases e1 c0 below0 z with hsame | ⟨m_z, rest', hnew, hm_z1⟩ | ⟨m_z, hz_eq_c0, hm_z1, hjoin⟩
        · -- 情况 1：折栈未变（`st1 = c0 :: below0`）
          have hst1_eq : st1 = c0 :: below0 := by rw [hst1_step]; exact hsame
          have hpp1_eq : penPivots r (bars ++ [b]) tie =
              penPivots.saturatePivots tie e1 (A ++ [z]) N1 anc0 := by
            unfold penPivots
            dsimp only
            have hfold1 : (scanLocalFractals (bars ++ [b])).foldl (penPivots.stepPivots e1) [] = c0 :: below0 := hst1_eq
            change penPivots.saturatePivots tie e1 (scanLocalFractals (bars ++ [b]))
                (2 * (scanLocalFractals (bars ++ [b])).length ^ 2 + 1)
                ((((scanLocalFractals (bars ++ [b])).foldl (penPivots.stepPivots e1) []).head?.map
                  (fun c => (c.first.1 :: c.first.2).reverse)).getD []) = _
            rw [hfold1, hscan1]; rfl
          have hstep_all : ∀ k,
              penPivots.saturatePivots tie e1 (A ++ [z]) k anc0 =
                penPivots.saturatePivots tie e0 A k anc0 := by
            intro k
            induction k with
            | zero => rfl
            | succ k ih =>
              rw [saturatePivots_add tie e1 (A ++ [z]) k 1 anc0,
                saturatePivots_add tie e0 A k 1 anc0, ih,
                saturatePivots_one, saturatePivots_one]
              set xs := penPivots.saturatePivots tie e0 A k anc0
              have hxs_sub : xs ⊆ A :=
                (saturatePivots_preserves_sub_chain_len tie e0 A k anc0 hanc0_sub hanc0_ch0).1
              rcases penRepair_on_append_z_cases tie r bars b hscan1 xs none hxs_sub (by simp) with hrep_eq | ⟨ys, hrep1, hys_last⟩
              · rw [hrep_eq]
              · exfalso
                have htop := saturatePivots_last_mem_top_cluster (tie := tie) hnorm hscan1_cons hst1_eq (k + 1)
                dsimp only at htop
                rw [hscan1] at htop
                obtain ⟨m, hm_c0, hm_last⟩ := htop
                have hgl_z : (penPivots.saturatePivots tie e1 (A ++ [z]) (k + 1) anc0).getLast? = some z := by
                  rw [saturatePivots_add tie e1 (A ++ [z]) k 1 anc0, ih, saturatePivots_one, hrep1]
                  exact hys_last
                rw [hgl_z] at hm_last
                have hmz : m.1 = z := (Option.some.inj hm_last).symm
                have hm_in_A : m.1 ∈ A := (hst0_inv c0 (by simp) m hm_c0).1
                rw [hmz] at hm_in_A
                have := hz_gt z hm_in_A
                omega
          left
          have hpp_same : penPivots r (bars ++ [b]) tie = penPivots r bars tie := by
            rw [hpp1_eq, hstep_all N1, hsat0_extra N1 hN1_ge]
          rw [hpp_same, hf] at hg
          exact (Option.some.inj hg).symm
        · -- 情况 2：折栈顶簇为新单点簇 `{z}`
          have hst1_eq : st1 = ⟨m_z, []⟩ :: rest' := by rw [hst1_step]; exact hnew
          have hpp1_eq : penPivots r (bars ++ [b]) tie =
              penPivots.saturatePivots tie e1 (A ++ [z]) N1 (m_z.1 :: m_z.2).reverse := by
            unfold penPivots
            dsimp only
            have hfold1 : (scanLocalFractals (bars ++ [b])).foldl (penPivots.stepPivots e1) [] = ⟨m_z, []⟩ :: rest' := hst1_eq
            change penPivots.saturatePivots tie e1 (scanLocalFractals (bars ++ [b]))
                (2 * (scanLocalFractals (bars ++ [b])).length ^ 2 + 1)
                ((((scanLocalFractals (bars ++ [b])).foldl (penPivots.stepPivots e1) []).head?.map
                  (fun c => (c.first.1 :: c.first.2).reverse)).getD []) = _
            rw [hfold1, hscan1]; rfl
          have htop := saturatePivots_last_mem_top_cluster (tie := tie) hnorm hscan1_cons hst1_eq N1
          dsimp only at htop
          rw [hscan1] at htop
          obtain ⟨m, hm_mem, hm_last⟩ := htop
          have hm_eq : m = m_z := by simpa using hm_mem
          subst hm_eq
          rw [← hpp1_eq, hg] at hm_last
          have hgz : g = z := by rw [← hm_z1]; exact Option.some.inj hm_last
          right
          rw [hgz]; exact hz_center
        · -- 情况 3：`z` 并入顶簇 `c0`，形成 `c1 = { c0 with laterRev := m_z :: c0.laterRev }`
          set c1 : PenPivotCluster P := { c0 with laterRev := m_z :: c0.laterRev }
          have hst1_eq : st1 = c1 :: below0 := by rw [hst1_step]; exact hjoin
          have hpp1_eq : penPivots r (bars ++ [b]) tie =
              penPivots.saturatePivots tie e1 (A ++ [z]) N1 anc0 := by
            unfold penPivots
            dsimp only
            have hfold1 : (scanLocalFractals (bars ++ [b])).foldl (penPivots.stepPivots e1) [] = c1 :: below0 := hst1_eq
            change penPivots.saturatePivots tie e1 (scanLocalFractals (bars ++ [b]))
                (2 * (scanLocalFractals (bars ++ [b])).length ^ 2 + 1)
                ((((scanLocalFractals (bars ++ [b])).foldl (penPivots.stepPivots e1) []).head?.map
                  (fun c => (c.first.1 :: c.first.2).reverse)).getD []) = _
            rw [hfold1, hscan1]; rfl
          have hc1_eq_z : ∀ m ∈ c1.first :: c1.laterRev, penPivots.equalExtreme m.1 z = true := by
            obtain ⟨hpol1, _, _⟩ := foldl_stepPivots_noBypass r (bars ++ [b]) f0 hscan1_cons
            have hst1_raw : (scanLocalFractals (bars ++ [b])).foldl
                (penPivots.stepPivots (fun a b_1 => decide (ValidPenPair r (bars ++ [b]) a b_1))) [] = c1 :: below0 := hst1_eq
            rw [hst1_raw] at hpol1
            intro m hm
            have hm_eq_c0 : penPivots.equalExtreme m.1 c0.first.1 = true :=
              hpol1.cluster_eq c1 (by simp) m hm
            exact equalExtreme_trans_r2 hm_eq_c0 (equalExtreme_symm_r2 hz_eq_c0)
          have htop_eq_z : ∀ k, ∃ a',
              (penPivots.saturatePivots tie e1 (A ++ [z]) k anc0).getLast? = some a' ∧
              penPivots.equalExtreme a' z = true := by
            intro k
            have htop := saturatePivots_last_mem_top_cluster (tie := tie) hnorm hscan1_cons hst1_eq k
            dsimp only at htop
            rw [hscan1] at htop
            obtain ⟨m, hm, hml⟩ := htop
            exact ⟨m.1, hml, hc1_eq_z m hm⟩
          have hdiv : ∀ k,
              penPivots.saturatePivots tie e1 (A ++ [z]) k anc0 =
                penPivots.saturatePivots tie e0 A k anc0 ∨
              ∃ j < k,
                penPivots.saturatePivots tie e1 (A ++ [z]) j anc0 =
                  penPivots.saturatePivots tie e0 A j anc0 ∧
                ∃ ys,
                  penPivots.penRepair tie e1 (A ++ [z]) none
                    (penPivots.saturatePivots tie e0 A j anc0) = some ys ∧
                  ys.getLast? = some z ∧
                  penPivots.saturatePivots tie e1 (A ++ [z]) (j + 1) anc0 = ys := by
            intro k
            induction k with
            | zero => left; rfl
            | succ k ih =>
              rcases ih with heq_k | ⟨j, hj, hdiv_j⟩
              · set xs := penPivots.saturatePivots tie e0 A k anc0
                have hxs_sub : xs ⊆ A :=
                  (saturatePivots_preserves_sub_chain_len tie e0 A k anc0 hanc0_sub hanc0_ch0).1
                rcases penRepair_on_append_z_cases tie r bars b hscan1 xs none hxs_sub (by simp) with hrep_eq | ⟨ys, hrep1, hys_last⟩
                · left
                  rw [saturatePivots_add tie e1 (A ++ [z]) k 1 anc0,
                    saturatePivots_add tie e0 A k 1 anc0, heq_k,
                    saturatePivots_one, saturatePivots_one, hrep_eq]
                · right
                  refine ⟨k, Nat.lt_succ_self k, heq_k, ys, hrep1, hys_last, ?_⟩
                  rw [saturatePivots_add tie e1 (A ++ [z]) k 1 anc0, heq_k, saturatePivots_one, hrep1]
                  rfl
              · right
                exact ⟨j, Nat.lt_succ_of_lt hj, hdiv_j⟩
          rcases hdiv N1 with hall_eq | ⟨j, hj_lt, heq_j, ys, hrep1, hys_last, hstep_ys⟩
          · left
            have hpp_same : penPivots r (bars ++ [b]) tie = penPivots r bars tie := by
              rw [hpp1_eq, hall_eq, hsat0_extra N1 hN1_ge]
            rw [hpp_same, hf] at hg
            exact (Option.some.inj hg).symm
          · right
            set xs := penPivots.saturatePivots tie e0 A j anc0
            have hxs_sub : xs ⊆ A :=
              (saturatePivots_preserves_sub_chain_len tie e0 A j anc0 hanc0_sub hanc0_ch0).1
            obtain ⟨a, hxs_last, ha_eq_z⟩ := htop_eq_z j
            rw [heq_j] at hxs_last
            have ha_mem : a ∈ A := hxs_sub (List.mem_of_getLast? hxs_last)
            have hxs_snoc : xs = xs.dropLast ++ [a] := by
              have hne : xs ≠ [] := by intro h; rw [h] at hxs_last; simp at hxs_last
              have hlg : xs.getLast hne = a := by
                have := List.getLast?_eq_some_getLast hne
                rw [hxs_last] at this
                exact Option.some.inj this.symm
              rw [← hlg]
              exact (List.dropLast_append_getLast hne).symm
            have hN1_split : N1 = (j + 1) + (N1 - (j + 1)) := by omega
            have hpp1_from_ys : penPivots r (bars ++ [b]) tie =
                penPivots.saturatePivots tie e1 (A ++ [z]) (N1 - (j + 1)) ys := by
              rw [hpp1_eq]
              conv_lhs => rw [hN1_split]
              rw [saturatePivots_add, hstep_ys]
            have hgz : g = z := by
              cases tie with
              | preferLater =>
                have hinv_ys : ys.length = 1 → ∀ x ∈ A ++ [z], penPivots.equalExtreme x z = true →
                    ∀ w ∈ A ++ [z], e1 w x = false := by
                  intro hlen1
                  have hxs_len1 : xs.length = 1 := by
                    have hle := penRepair_length_le .preferLater e1 (A ++ [z]) xs none ys hrep1
                    have hne : xs ≠ [] := by intro h; rw [h] at hxs_last; simp at hxs_last
                    have hpos : 0 < xs.length := List.length_pos_of_ne_nil hne
                    omega
                  have hxs_sing : xs = [a] := by
                    cases hxq : xs with
                    | nil => simp [hxq] at hxs_len1
                    | cons x0 xt =>
                      cases xt with
                      | nil =>
                        rw [hxq] at hxs_last
                        have hxa0 : x0 = a := by simpa using hxs_last
                        rw [hxa0]
                      | cons _ _ => simp [hxq] at hxs_len1
                  rw [hxs_sing] at hrep1
                  unfold penPivots.penRepair at hrep1
                  dsimp only at hrep1
                  have hprep_none' : (a :: (A ++ [z])).findSome? (fun x =>
                      if penPivots.equalExtreme x a = true then
                        ((A ++ [z]).find? (e1 · x)).map (·, x)
                      else none) = none := by
                    cases hpr : (a :: (A ++ [z])).findSome? (fun x =>
                        if penPivots.equalExtreme x a = true then
                          ((A ++ [z]).find? (e1 · x)).map (·, x)
                        else none) with
                    | none => rfl
                    | some pair =>
                      rcases pair with ⟨u, v⟩
                      simp only [Option.isNone_none, ↓reduceIte, List.head?_nil,
                        Option.all_none, Bool.and_true, hpr] at hrep1
                      cases Option.some.inj hrep1
                      simp at hlen1
                  intro x hx_mem hxz w hw_mem
                  have hxa : penPivots.equalExtreme x a = true :=
                    equalExtreme_trans_r2 hxz (equalExtreme_symm_r2 ha_eq_z)
                  have hnx := (list_findSome?_eq_none_iff_r2.mp hprep_none') x (List.mem_cons_of_mem _ hx_mem)
                  simp only [hxa, ↓reduceIte, Option.map_eq_none_iff] at hnx
                  exact (list_find?_eq_none_iff_r2.mp hnx) w hw_mem
                have hstay : ∀ m,
                    (penPivots.saturatePivots .preferLater e1 (A ++ [z]) m ys).getLast? = some z ∧
                    ((penPivots.saturatePivots .preferLater e1 (A ++ [z]) m ys).length = 1 →
                      ∀ x ∈ A ++ [z], penPivots.equalExtreme x z = true →
                        ∀ w ∈ A ++ [z], e1 w x = false) := by
                  intro m
                  induction m with
                  | zero => exact ⟨hys_last, hinv_ys⟩
                  | succ m ihm =>
                    set u := penPivots.saturatePivots .preferLater e1 (A ++ [z]) m ys
                    have hu_step : penPivots.saturatePivots .preferLater e1 (A ++ [z]) (m + 1) ys =
                        (penPivots.penRepair .preferLater e1 (A ++ [z]) none u).getD u := by
                      rw [saturatePivots_add .preferLater e1 (A ++ [z]) m 1 ys, saturatePivots_one]
                    rw [hu_step]
                    cases hrep_u : penPivots.penRepair .preferLater e1 (A ++ [z]) none u with
                    | none => exact ihm
                    | some v =>
                      simp only [Option.getD_some]
                      have hv_eq_anc : penPivots.saturatePivots .preferLater e1 (A ++ [z]) ((j + 1) + (m + 1)) anc0 = v := by
                        rw [saturatePivots_add, hstep_ys, hu_step, hrep_u]; rfl
                      obtain ⟨a', hv_last, ha'_eq⟩ := htop_eq_z ((j + 1) + (m + 1))
                      rw [hv_eq_anc] at hv_last
                      have hu_ne : u ≠ [] := by intro h; rw [h] at ihm; simp at ihm
                      have hu_snoc : u = u.dropLast ++ [z] := by
                        have hlg : u.getLast hu_ne = z := by
                          have := List.getLast?_eq_some_getLast hu_ne
                          rw [ihm.1] at this
                          exact Option.some.inj this.symm
                        rw [← hlg]
                        exact (List.dropLast_append_getLast hu_ne).symm
                      have hrep_u' : penPivots.penRepair .preferLater e1 (A ++ [z]) none (u.dropLast ++ [z]) = some v := by
                        rw [← hu_snoc]; exact hrep_u
                      have hv_z : v.getLast? = some z :=
                        penRepair_preferLater_stay_z e1 A z he1_opp hz_max u.dropLast none v a' hrep_u' hv_last ha'_eq
                          (fun hdl_nil _ => ihm.2 (by rw [hu_snoc, hdl_nil]; rfl))
                      refine ⟨hv_z, fun hv_len1 => ?_⟩
                      have hu_len1 : u.length = 1 := by
                        have hle := penRepair_length_le .preferLater e1 (A ++ [z]) u none v hrep_u
                        have hpos : 0 < u.length := List.length_pos_of_ne_nil hu_ne
                        omega
                      exact ihm.2 hu_len1
                have hres := (hstay (N1 - (j + 1))).1
                rw [← hpp1_from_ys, hg] at hres
                exact Option.some.inj hres
              | preferEarlier =>
                have hrep1' : penPivots.penRepair .preferEarlier e1 (A ++ [z]) none (xs.dropLast ++ [a]) = some ys := by
                  rw [← hxs_snoc]; exact hrep1
                obtain ⟨_, _, hys_len2, hno_in_A⟩ :=
                  penRepair_preferEarlier_first_hit_z e1 A z he1_opp hz_gt xs.dropLast a none ys ha_mem ha_eq_z hrep1' hys_last
                have hanc0_sub1 : anc0 ⊆ A ++ [z] := fun u hu => List.mem_append_left _ (hanc0_sub hu)
                have hanc0_ch1 : anc0.IsChain (EdgeRel e1) := by
                  have haux : ∀ (l : List (LocalFractal P)), l ⊆ A → l.IsChain (EdgeRel e0) → l.IsChain (EdgeRel e1) := by
                    intro l
                    induction l with
                    | nil => intro _ _; exact .nil
                    | cons x xt ih =>
                      intro hl hch
                      cases xt with
                      | nil => exact List.isChain_singleton x
                      | cons y yt =>
                        obtain ⟨hxy, htail⟩ := List.isChain_cons_cons.mp hch
                        refine List.isChain_cons_cons.mpr ⟨?_, ih (fun u hu => hl (List.mem_cons_of_mem _ hu)) htail⟩
                        simp only [EdgeRel] at hxy ⊢
                        rw [he x (hl (by simp)) y (hl (by simp))]
                        exact hxy
                  exact haux anc0 hanc0_sub hanc0_ch0
                obtain ⟨hys_sub, hys_ch, _⟩ :=
                  saturatePivots_preserves_sub_chain_len .preferEarlier e1 (A ++ [z]) (j + 1) anc0 hanc0_sub1 hanc0_ch1
                rw [hstep_ys] at hys_sub hys_ch
                obtain ⟨hu_sub, hu_ch, hu_len⟩ :=
                  saturatePivots_preserves_sub_chain_len .preferEarlier e1 (A ++ [z]) (N1 - (j + 1)) ys hys_sub hys_ch
                set u := penPivots.saturatePivots .preferEarlier e1 (A ++ [z]) (N1 - (j + 1)) ys
                have hu_len2 : 2 ≤ u.length := le_trans hys_len2 hu_len
                have hu_last : u.getLast? = some g := by rw [← hpp1_from_ys]; exact hg
                obtain ⟨a', ha'_last, ha'_eq⟩ := htop_eq_z N1
                rw [← hpp1_eq, hg] at ha'_last
                have hga' : g = a' := Option.some.inj ha'_last
                subst hga'
                have hg_eq_a : penPivots.equalExtreme g a = true :=
                  equalExtreme_trans_r2 ha'_eq (equalExtreme_symm_r2 ha_eq_z)
                have hg_mem : g ∈ A ++ [z] := hu_sub (List.mem_of_getLast? hu_last)
                have hpred : ∃ w' ∈ A ++ [z], e1 w' g = true := by
                  have hu_ne : u ≠ [] := by intro h; rw [h] at hu_len2; simp at hu_len2
                  have hlg : u.getLast hu_ne = g := by
                    have := List.getLast?_eq_some_getLast hu_ne
                    rw [hu_last] at this
                    exact Option.some.inj this.symm
                  have hu_snoc : u = u.dropLast ++ [g] := by
                    rw [← hlg]; exact (List.dropLast_append_getLast hu_ne).symm
                  have hdl_ne : u.dropLast ≠ [] := by
                    have hdl_len : u.dropLast.length = u.length - 1 := List.length_dropLast
                    intro h; rw [h] at hdl_len; simp at hdl_len; omega
                  set w' := u.dropLast.getLast hdl_ne
                  have hdl_snoc : u.dropLast = u.dropLast.dropLast ++ [w'] :=
                    (List.dropLast_append_getLast hdl_ne).symm
                  have hw'_mem : w' ∈ A ++ [z] := hu_sub (by
                    rw [hu_snoc]
                    exact List.mem_append_left _ (List.getLast_mem hdl_ne))
                  have hch_wg : e1 w' g = true := by
                    rw [hu_snoc, hdl_snoc, List.append_assoc] at hu_ch
                    have h2 := (List.isChain_append.mp hu_ch).2.1
                    exact (List.isChain_cons_cons.mp h2).1
                  exact ⟨w', hw'_mem, hch_wg⟩
                obtain ⟨w', hw'_mem, hw'_g⟩ := hpred
                simp only [List.mem_append, List.mem_singleton] at hg_mem
                rcases hg_mem with hg_A | rfl
                · exfalso
                  have hfalse := hno_in_A g hg_A hg_eq_a w' hw'_mem
                  rw [hw'_g] at hfalse
                  cases hfalse
                · rfl
            rw [hgz]
            exact hz_center

/-! ## 输入来自包含规范化时的四条转移（第二轮草稿）

第一轮冻结的四个全称命题各有反例：反例整列的极值下标与来源跨度不可能来自任何原始 K 线列的规范化输出。这里加上「整列是某条原始 K 线列的
规范化输出」这一前提。 -/

theorem transition_from_up_forming_normalized (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.up, .forming⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.down, .forming⟩ := by
  obtain ⟨policy, raw, hnorm⟩ := hnorm
  cases hf : (penPivots r bars tie).getLast? with
  | none => simp [penOnlineState, hf] at hs
  | some f =>
    cases hg : (penPivots r (bars ++ [b]) tie).getLast? with
    | none => simp [penOnlineState, hg] at ht
    | some g =>
      intro hteq
      subst hteq
      have hloc := tail_locality_normalized hnorm hf hg
      have hdir := local_no_flip_to_forming r tie bars b f g hf hg hloc hs ht rfl
      cases hdir

theorem transition_from_down_forming_normalized (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.down, .forming⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.up, .forming⟩ := by
  obtain ⟨policy, raw, hnorm⟩ := hnorm
  cases hf : (penPivots r bars tie).getLast? with
  | none => simp [penOnlineState, hf] at hs
  | some f =>
    cases hg : (penPivots r (bars ++ [b]) tie).getLast? with
    | none => simp [penOnlineState, hg] at ht
    | some g =>
      intro hteq
      subst hteq
      have hloc := tail_locality_normalized hnorm hf hg
      have hdir := local_no_flip_to_forming r tie bars b f g hf hg hloc hs ht rfl
      cases hdir

theorem transition_from_up_extending_not_down_forming_normalized (r : PenRule)
    (tie : PenTiePolicy) (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.up, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.down, .forming⟩ := by
  obtain ⟨policy, raw, hnorm⟩ := hnorm
  cases hf : (penPivots r bars tie).getLast? with
  | none => simp [penOnlineState, hf] at hs
  | some f =>
    cases hg : (penPivots r (bars ++ [b]) tie).getLast? with
    | none => simp [penOnlineState, hg] at ht
    | some g =>
      intro hteq
      subst hteq
      have hloc := tail_locality_normalized hnorm hf hg
      have hdir := local_no_flip_to_forming r tie bars b f g hf hg hloc hs ht rfl
      cases hdir

theorem transition_from_down_extending_not_up_forming_normalized (r : PenRule)
    (tie : PenTiePolicy) (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.down, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.up, .forming⟩ := by
  obtain ⟨policy, raw, hnorm⟩ := hnorm
  cases hf : (penPivots r bars tie).getLast? with
  | none => simp [penOnlineState, hf] at hs
  | some f =>
    cases hg : (penPivots r (bars ++ [b]) tie).getLast? with
    | none => simp [penOnlineState, hg] at ht
    | some g =>
      intro hteq
      subst hteq
      have hloc := tail_locality_normalized hnorm hf hg
      have hdir := local_no_flip_to_forming r tie bars b f g hf hg hloc hs ht rfl
      cases hdir

end Chan.Proofs.PenStateMachine

end
