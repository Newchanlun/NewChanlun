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

end Chan.Proofs.PenStateMachine

end
