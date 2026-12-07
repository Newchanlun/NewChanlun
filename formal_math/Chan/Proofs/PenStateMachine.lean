module

public import Chan.Defs.Base.Pen
public import Chan.Proofs.PenInvariantsBase
public import Chan.Proofs.PenInvariantsState
public import Chan.Proofs.PenSublist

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
构造阶段：尾端分型的中心不变，或者新尾端分型的中心恰是追加前的末根。 -/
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

/-- 有状态之后再追加一根，状态不会消失。 -/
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

/-- 带 `oneEvent091` 前提时，`(1,1)` 之后方向仍向上。 -/
theorem transition_from_up_extending (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P) (hfree : IsInclusionFree (bars ++ [b]))
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.up, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t)
    (hstep : oneEvent091 r tie bars b ⟨.up, .extending⟩ = true) : t.dir = .up := by
  have hall := transition_allowed091 r tie bars b hfree hs ht hstep
  rcases t with ⟨td, tp⟩
  cases td <;> cases tp <;> simp [allowed091] at hall ⊢

/-- 带 `oneEvent091` 前提时，`(-1,1)` 之后方向仍向下。 -/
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

end Chan.Proofs.PenStateMachine

end
