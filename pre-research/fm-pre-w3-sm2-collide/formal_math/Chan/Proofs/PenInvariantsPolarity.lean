module

public import Chan.Proofs.PenInvariantsBase

/-!
# 笔解析器栈底极性与全局最优极值不变式（#2560 第 4 项，INV-P1 至 INV-P3）

本模块形式化证明 #2560 第 4 项（INV-P1、INV-P2、INV-P3），仅依赖 `Chan.Proofs.PenInvariantsBase`，
不依赖第 1 项预算证明：
- `inv_p1_stack_bottom_kind`（INV-P1）：扫描非空时，在线折栈非空且栈底帧首代表与第一个局部分型同性质；
- `inv_p2_stack_bottom_monotone_replace`（INV-P2）：单步折栈保持栈极性不变式，栈底帧首代表仅被
  同性质且严格更优的新分型替换；
- `inv_p3_penPivots_has_global_best` 与 `inv_p3_penPivots_has_global_extreme`（INV-P3）：
  扫描非空时，最终输出链含首极性的全历史最优极值（允许等值）。
-/

@[expose] public section

namespace Chan.Proofs.PenInvariantsPolarity

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base
open Chan.Proofs.PenInvariantsBase


universe u
variable {P : Type u} [LinearOrder P]

/-! ## 第一部分：栈底极性与单调替换（INV-P1、INV-P2） -/

/-- 栈的极性结构不变式：描述 `Chan.Defs.Base.PenPivotCluster` 栈非空、帧内成员与首代表满足
`Chan.Defs.Base.penPivots.equalExtreme`、相邻帧性质交替、且栈底性质等于 `k0`。 -/
structure StackPolInv (k0 : FractalKind) (st : List (PenPivotCluster P)) : Prop where
  nonempty : st ≠ []
  cluster_eq : ∀ c ∈ st, ∀ m ∈ c.first :: c.laterRev,
    penPivots.equalExtreme m.1 c.first.1 = true
  alt : st.IsChain (fun c1 c2 => c1.first.1.kind ≠ c2.first.1.kind)
  bottom_kind : (st.getLast nonempty).first.1.kind = k0

private theorem fractalKind_ne_symm_eq {a b c : FractalKind} (hab : a ≠ b) (hbc : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem fractalKind_eq_of_ne_ne {a b c : FractalKind} (hab : a ≠ b) (hac : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- 为 #2560 第 2 项与第 4 项提供极值比较展开引理：无额外前提，主干
`Chan.Defs.Base.penPivots.betterExtreme` 为真当且仅当同性质且顶取更高、底取更低。 -/
theorem betterExtreme_eq_true_iff (x a : LocalFractal P) :
    penPivots.betterExtreme x a = true ↔
      x.kind = a.kind ∧ (if a.kind = .top then a.extreme < x.extreme else x.extreme < a.extreme) := by
  unfold penPivots.betterExtreme
  cases a.kind <;> simp

private theorem equalExtreme_eq_true_iff (x a : LocalFractal P) :
    penPivots.equalExtreme x a = true ↔ x.kind = a.kind ∧ x.extreme = a.extreme := by
  unfold penPivots.equalExtreme
  simp

private theorem equalExtreme_refl (a : LocalFractal P) :
    penPivots.equalExtreme a a = true := by
  simp [penPivots.equalExtreme]

private theorem betterExtreme_irrefl (a : LocalFractal P) :
    penPivots.betterExtreme a a = false := by
  unfold penPivots.betterExtreme
  cases a.kind <;> simp

private theorem betterExtreme_trans {x y z : LocalFractal P}
    (hxy : penPivots.betterExtreme x y = true) (hyz : penPivots.betterExtreme y z = true) :
    penPivots.betterExtreme x z = true := by
  rw [betterExtreme_eq_true_iff] at hxy hyz ⊢
  obtain ⟨h1, h2⟩ := hxy
  obtain ⟨h3, h4⟩ := hyz
  refine ⟨h1.trans h3, ?_⟩
  cases hz : z.kind
  · simp_all only [↓reduceIte]
    exact lt_trans h4 h2
  · simp_all only [reduceCtorEq, ↓reduceIte]
    exact lt_trans h2 h4

/-- 若 `x` 优于 `a` 且 `b` 与 `a` 等值，则 `x` 优于 `b`。 -/
private theorem betterExtreme_of_equal_right {x a b : LocalFractal P}
    (hxa : penPivots.betterExtreme x a = true) (hab : penPivots.equalExtreme a b = true) :
    penPivots.betterExtreme x b = true := by
  rw [betterExtreme_eq_true_iff] at hxa ⊢
  rw [equalExtreme_eq_true_iff] at hab
  obtain ⟨hk, he⟩ := hab
  rw [← hk, ← he]
  exact hxa

/-- 若 `a` 不劣于 `b` 且 `x` 严格优于 `a`，则 `x` 严格优于 `b`。 -/
private theorem betterExtreme_of_not_better {x a b : LocalFractal P}
    (hkb : b.kind = a.kind)
    (hnb : penPivots.betterExtreme b a = false)
    (hxa : penPivots.betterExtreme x a = true) :
    penPivots.betterExtreme x b = true := by
  rw [betterExtreme_eq_true_iff] at hxa ⊢
  have hnb' : ¬ (if a.kind = .top then a.extreme < b.extreme else b.extreme < a.extreme) := by
    intro hc
    have : penPivots.betterExtreme b a = true :=
      (betterExtreme_eq_true_iff b a).mpr ⟨hkb, hc⟩
    simp [hnb] at this
  refine ⟨hxa.1.trans hkb.symm, ?_⟩
  cases ha : a.kind <;> rw [ha] at hkb hnb' hxa
  · simp only [↓reduceIte, not_lt] at hnb' hxa
    rw [hkb]
    simp only [↓reduceIte]
    exact lt_of_le_of_lt hnb' hxa.2
  · simp only [reduceCtorEq, ↓reduceIte, not_lt] at hnb' hxa
    rw [hkb]
    simp only [reduceCtorEq, ↓reduceIte]
    exact lt_of_lt_of_le hxa.2 hnb'

/-- `penPivots.rewindPivots` 保持栈极性不变式，且栈底要么不变、要么被 `x`（同性且严格更优）替换。 -/
private theorem rewindPivots_pol_inv (edge : LocalFractal P → LocalFractal P → Bool)
    (x : LocalFractal P) (k0 : FractalKind)
    (st ys : List (PenPivotCluster P)) (hst : StackPolInv k0 st)
    (hhead : ∀ h : st ≠ [], (st.head h).first.1.kind = x.kind)
    (hrew : penPivots.rewindPivots edge x st = some ys) :
    ∃ hys : StackPolInv k0 ys,
      (ys.getLast hys.nonempty = st.getLast hst.nonempty) ∨
      ((ys.getLast hys.nonempty).first.1 = x ∧
       penPivots.betterExtreme x (st.getLast hst.nonempty).first.1 = true) := by
  match st with
  | [] => exact absurd rfl hst.nonempty
  | p :: rest =>
    rw [penPivots.rewindPivots.eq_def] at hrew
    by_cases hbet : penPivots.betterExtreme x p.first.1 = true
    · simp only [hbet, ↓reduceIte] at hrew
      cases hlink : penPivots.linkPivot edge rest.head? x with
      | some m =>
        simp only [hlink, Option.some.injEq] at hrew
        subst ys
        have hm1 : m.1 = x := by
          cases hrh : rest.head? with
          | none =>
            rw [hrh] at hlink
            simp only [penPivots.linkPivot, Option.some.injEq] at hlink
            rw [← hlink]
          | some c =>
            rw [hrh] at hlink
            simp only [penPivots.linkPivot, Option.map_eq_some_iff] at hlink
            obtain ⟨⟨_, _⟩, _, hm⟩ := hlink
            rw [← hm]
        have hxkind : x.kind = p.first.1.kind := (betterExtreme_eq_true_iff x p.first.1).mp hbet |>.1
        cases rest with
        | nil =>
          have hinv : StackPolInv k0 [⟨m, []⟩] := {
            nonempty := by simp
            cluster_eq := by
              intro c hc u hu
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
              subst hc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              subst hu; exact equalExtreme_refl _
            alt := List.isChain_singleton _
            bottom_kind := by
              have hb := hst.bottom_kind
              simp only [List.getLast_singleton] at hb ⊢
              rw [hm1, hxkind, hb]
          }
          exact ⟨hinv, Or.inr ⟨by simp [hm1], by simpa using hbet⟩⟩
        | cons q qs =>
          have hq_ne : p.first.1.kind ≠ q.first.1.kind := (List.isChain_cons_cons.mp hst.alt).1
          have hrest_alt : (q :: qs).IsChain (fun c1 c2 => c1.first.1.kind ≠ c2.first.1.kind) :=
            (List.isChain_cons_cons.mp hst.alt).2
          have hinv : StackPolInv k0 (⟨m, []⟩ :: q :: qs) := {
            nonempty := by simp
            cluster_eq := by
              intro c hc u hu
              rcases List.mem_cons.mp hc with rfl | hc'
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                subst hu; exact equalExtreme_refl _
              · exact hst.cluster_eq c (List.mem_cons_of_mem _ hc') u hu
            alt := List.isChain_cons_cons.mpr ⟨by rw [hm1, hxkind]; exact hq_ne, hrest_alt⟩
            bottom_kind := by
              have hb := hst.bottom_kind
              simpa using hb
          }
          exact ⟨hinv, Or.inl (by simp)⟩
      | none =>
        simp only [hlink] at hrew
        cases rest with
        | nil => contradiction
        | cons q earlier =>
          cases earlier with
          | nil =>
            dsimp only at hrew
            rw [penPivots.rewindPivots.eq_def] at hrew
            simp at hrew
          | cons e es =>
            have hpq : p.first.1.kind ≠ q.first.1.kind := (List.isChain_cons_cons.mp hst.alt).1
            have hqe : q.first.1.kind ≠ e.first.1.kind :=
              (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hst.alt).2).1
            have he_alt : (e :: es).IsChain (fun c1 c2 => c1.first.1.kind ≠ c2.first.1.kind) :=
              (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hst.alt).2).2
            have hinv_e : StackPolInv k0 (e :: es) := {
              nonempty := by simp
              cluster_eq := fun c hc => hst.cluster_eq c (by simp [hc])
              alt := he_alt
              bottom_kind := by simpa using hst.bottom_kind
            }
            have hhead_e : ∀ h : e :: es ≠ [], ((e :: es).head h).first.1.kind = x.kind := by
              intro _
              have hp_eq : p.first.1.kind = x.kind := hhead (by simp)
              have hpe : p.first.1.kind = e.first.1.kind := fractalKind_ne_symm_eq hpq hqe
              exact hpe.symm.trans hp_eq
            obtain ⟨hys, hbot⟩ := rewindPivots_pol_inv edge x k0 (e :: es) ys hinv_e hhead_e hrew
            refine ⟨hys, ?_⟩
            rcases hbot with hsame | hrep
            · left; simpa using hsame
            · right; simpa using hrep
    · simp [hbet] at hrew
termination_by st.length

/-- `penPivots.stepPivots` 保持栈极性不变式（INV-P1），且栈底要么不变、要么被同性质严格更优者替换（INV-P2）。 -/
private theorem stepPivots_pol_inv (edge : LocalFractal P → LocalFractal P → Bool)
    (k0 : FractalKind) (st : List (PenPivotCluster P)) (x : LocalFractal P)
    (hst : StackPolInv k0 st) :
    let st' := penPivots.stepPivots edge st x
    ∃ hst' : StackPolInv k0 st',
      (st'.getLast hst'.nonempty).first.1 = (st.getLast hst.nonempty).first.1 ∨
      ((st'.getLast hst'.nonempty).first.1 = x ∧
       penPivots.betterExtreme x (st.getLast hst.nonempty).first.1 = true) := by
  cases st with
  | nil => exact absurd rfl hst.nonempty
  | cons a rest =>
    dsimp only [penPivots.stepPivots]
    by_cases heq : penPivots.equalExtreme x a.first.1 = true
    · simp only [heq, ↓reduceIte]
      cases hlink : penPivots.linkPivot edge rest.head? x with
      | none => exact ⟨hst, Or.inl rfl⟩
      | some m =>
        have hm1 : m.1 = x := by
          cases hrh : rest.head? with
          | none =>
            rw [hrh] at hlink
            simp only [penPivots.linkPivot, Option.some.injEq] at hlink
            rw [← hlink]
          | some c =>
            rw [hrh] at hlink
            simp only [penPivots.linkPivot, Option.map_eq_some_iff] at hlink
            obtain ⟨⟨_, _⟩, _, hm⟩ := hlink
            rw [← hm]
        have hinv : StackPolInv k0 ({ a with laterRev := m :: a.laterRev } :: rest) := {
          nonempty := by simp
          cluster_eq := by
            intro c hc u hu
            rcases List.mem_cons.mp hc with rfl | hc'
            · simp only [List.mem_cons] at hu
              rcases hu with rfl | rfl | hu'
              · exact equalExtreme_refl _
              · rw [hm1]; exact heq
              · exact hst.cluster_eq a (by simp) u (by simp [hu'])
            · exact hst.cluster_eq c (List.mem_cons_of_mem _ hc') u hu
          alt := by
            cases rest with
            | nil => exact List.isChain_singleton _
            | cons b bs =>
              obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hst.alt
              exact List.isChain_cons_cons.mpr ⟨hab, htail⟩
          bottom_kind := by
            cases rest with
            | nil => simpa using hst.bottom_kind
            | cons b bs => simpa using hst.bottom_kind
        }
        refine ⟨hinv, Or.inl ?_⟩
        cases rest <;> simp
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      by_cases hkind : x.kind = a.first.1.kind
      · simp only [hkind, ↓reduceIte]
        cases hrew : penPivots.rewindPivots edge x (a :: rest) with
        | none => exact ⟨hst, Or.inl rfl⟩
        | some ys =>
          obtain ⟨hys, hbot⟩ := rewindPivots_pol_inv edge x k0 (a :: rest) ys hst
            (by intro _; exact hkind.symm) hrew
          refine ⟨hys, ?_⟩
          rcases hbot with hsame | hrep
          · left; simpa [Option.getD] using congrArg (fun c : PenPivotCluster P => c.first.1) hsame
          · right; simpa [Option.getD] using hrep
      · simp only [hkind, ↓reduceIte]
        cases hlink : penPivots.linkPivot edge (some a) x with
        | some m =>
          have hm1 : m.1 = x := by
            simp only [penPivots.linkPivot, Option.map_eq_some_iff] at hlink
            obtain ⟨⟨_, _⟩, _, hm⟩ := hlink
            rw [← hm]
          have hinv : StackPolInv k0 (⟨m, []⟩ :: a :: rest) := {
            nonempty := by simp
            cluster_eq := by
              intro c hc u hu
              rcases List.mem_cons.mp hc with rfl | hc'
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                subst hu; exact equalExtreme_refl _
              · exact hst.cluster_eq c hc' u hu
            alt := List.isChain_cons_cons.mpr ⟨by rw [hm1]; exact hkind, hst.alt⟩
            bottom_kind := by simpa using hst.bottom_kind
          }
          exact ⟨hinv, Or.inl (by simp)⟩
        | none =>
          cases hrew : penPivots.rewindPivots edge x rest with
          | none => exact ⟨hst, Or.inl rfl⟩
          | some ys =>
            cases rest with
            | nil =>
              rw [penPivots.rewindPivots.eq_def] at hrew
              simp at hrew
            | cons b bs =>
              have hab : a.first.1.kind ≠ b.first.1.kind := (List.isChain_cons_cons.mp hst.alt).1
              have hinv_b : StackPolInv k0 (b :: bs) := {
                nonempty := by simp
                cluster_eq := fun c hc => hst.cluster_eq c (List.mem_cons_of_mem _ hc)
                alt := (List.isChain_cons_cons.mp hst.alt).2
                bottom_kind := by simpa using hst.bottom_kind
              }
              have hxb : b.first.1.kind = x.kind :=
                fractalKind_eq_of_ne_ne hab (Ne.symm hkind)
              obtain ⟨hys, hbot⟩ := rewindPivots_pol_inv edge x k0 (b :: bs) ys hinv_b
                (by intro _; exact hxb) hrew
              refine ⟨hys, ?_⟩
              rcases hbot with hsame | hrep
              · left; simpa [Option.getD] using congrArg (fun c : PenPivotCluster P => c.first.1) hsame
              · right; simpa [Option.getD] using hrep

/-- `List.foldl (penPivots.stepPivots edge)` 保持栈极性不变式（INV-P1）。 -/
private theorem foldl_stepPivots_pol_inv (edge : LocalFractal P → LocalFractal P → Bool)
    (k0 : FractalKind) (xs : List (LocalFractal P)) (st : List (PenPivotCluster P))
    (hst : StackPolInv k0 st) :
    StackPolInv k0 (xs.foldl (penPivots.stepPivots edge) st) := by
  induction xs generalizing st with
  | nil => exact hst
  | cons a as ih =>
    obtain ⟨hst', _⟩ := stepPivots_pol_inv edge k0 st a hst
    exact ih (penPivots.stepPivots edge st a) hst'

/-- 回答 #2560 第 4 项（INV-P1，不依赖第 1 项 R-5）：
前提为 `Chan.Defs.Base.scanLocalFractals bars = f0 :: fs`（无包含前提不需要）；
结论是在线折栈 `Chan.Defs.Base.penPivots.stepPivots` 的结果栈非空，且栈底帧首代表的性质恒等于
第一个局部分型 `f0` 的性质。
引用主干声明 `Chan.Defs.Base.scanLocalFractals`、`Chan.Defs.Base.ValidPenPair` 与
`Chan.Defs.Base.penPivots.stepPivots`。 -/
theorem inv_p1_stack_bottom_kind (r : PenRule) (bars : List (MergedBar P))
    {f0 : LocalFractal P} {fs : List (LocalFractal P)}
    (hscan : scanLocalFractals bars = f0 :: fs) :
    let edge : LocalFractal P → LocalFractal P → Bool := fun a b => decide (ValidPenPair r bars a b)
    let st := (scanLocalFractals bars).foldl (penPivots.stepPivots edge) []
    ∃ hne : st ≠ [], (st.getLast hne).first.1.kind = f0.kind := by
  intro edge st
  have h0 : StackPolInv f0.kind [⟨(f0, []), []⟩] := {
    nonempty := by simp
    cluster_eq := by
      intro c hc m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm
      exact equalExtreme_refl _
    alt := List.isChain_singleton _
    bottom_kind := by simp
  }
  have hst : st = fs.foldl (penPivots.stepPivots edge) [⟨(f0, []), []⟩] := by
    simp [st, hscan, penPivots.stepPivots]
  rw [hst]
  have hfin := foldl_stepPivots_pol_inv edge f0.kind fs [⟨(f0, []), []⟩] h0
  exact ⟨hfin.nonempty, hfin.bottom_kind⟩

/-- 回答 #2560 第 4 项（INV-P2，不依赖第 1 项 R-5）：
前提为当前栈满足极性不变式 `StackPolInv k0 st`；结论是经单步
`Chan.Defs.Base.penPivots.stepPivots` 后仍满足 `StackPolInv k0`，且栈底帧首代表要么保持不变，
要么恰被本次输入 `x` 替换，并满足同性质且 `Chan.Defs.Base.penPivots.betterExtreme` 为真
（允许等值成员加入帧而不改变帧首代表）。
引用主干声明 `Chan.Defs.Base.penPivots.stepPivots` 与 `Chan.Defs.Base.penPivots.betterExtreme`。 -/
theorem inv_p2_stack_bottom_monotone_replace (edge : LocalFractal P → LocalFractal P → Bool)
    (k0 : FractalKind) (st : List (PenPivotCluster P)) (x : LocalFractal P)
    (hst : StackPolInv k0 st) :
    let st' := penPivots.stepPivots edge st x
    ∃ hst' : StackPolInv k0 st',
      (st'.getLast hst'.nonempty).first.1 = (st.getLast hst.nonempty).first.1 ∨
      ((st'.getLast hst'.nonempty).first.1 = x ∧
       x.kind = k0 ∧
       penPivots.betterExtreme x (st.getLast hst.nonempty).first.1 = true) := by
  obtain ⟨hst', hbot⟩ := stepPivots_pol_inv edge k0 st x hst
  refine ⟨hst', ?_⟩
  rcases hbot with hsame | ⟨hxeq, hbet⟩
  · exact Or.inl hsame
  · have hxk : x.kind = k0 := by
      have := (betterExtreme_eq_true_iff x _).mp hbet |>.1
      rw [hst.bottom_kind] at this
      exact this
    exact Or.inr ⟨hxeq, hxk, hbet⟩

/-! ## 第二部分：INV-P3（输出链含首极性的全历史最优极值） -/

/-- 栈中每帧与链前缀的匹配关系：每帧成员 `m` 的反向前缀 `m.2` 由紧邻下方帧成员延展而来。 -/
private def ClusterMatchesTail : List (PenPivotCluster P) → Prop
  | [] => True
  | [c] => ∀ m ∈ c.first :: c.laterRev, m.2 = []
  | c :: d :: rest =>
    (∀ m ∈ c.first :: c.laterRev, ∃ dm ∈ d.first :: d.laterRev, m.2 = dm.1 :: dm.2) ∧
    ClusterMatchesTail (d :: rest)

/-- 栈帧时间严格递减（栈顶较晚，栈底较早）：上方任意成员的 `LocalFractal.first` 严格大于下方任意成员的 `LocalFractal.first`。 -/
private def StackTimeOrd : List (PenPivotCluster P) → Prop
  | [] => True
  | c :: rest =>
    (∀ d ∈ rest, ∀ m ∈ c.first :: c.laterRev, ∀ dm ∈ d.first :: d.laterRev, dm.1.first < m.1.first) ∧
    StackTimeOrd rest

private theorem clusterMatchesTail_covers_all :
    ∀ (st : List (PenPivotCluster P)), ClusterMatchesTail st →
      ∀ (c : PenPivotCluster P), c ∈ st →
      ∀ (top : PenPivotCluster P), st.head? = some top →
      ∀ m ∈ top.first :: top.laterRev,
        ∃ u ∈ m.1 :: m.2, ∃ cm ∈ c.first :: c.laterRev, u = cm.1 := by
  intro st
  induction st with
  | nil => intro _ _ hc; simp at hc
  | cons a rest ih =>
    intro hmatch c hc top htop m hm
    simp only [List.head?_cons, Option.some.injEq] at htop
    subst htop
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact ⟨m.1, by simp, m, hm, rfl⟩
    · cases rest with
      | nil => simp at hc'
      | cons d ds =>
        obtain ⟨hstep, htail⟩ := hmatch
        obtain ⟨dm, hdm, hpref⟩ := hstep m hm
        obtain ⟨u, hu, cm, hcm, heq⟩ := ih htail c hc' d rfl dm hdm
        refine ⟨u, ?_, cm, hcm, heq⟩
        rw [hpref]
        exact List.mem_cons_of_mem _ hu

/-- 栈中所有成员均来自 `seen`，且栈中存在一帧达到 `seen` 内 `k0` 性质的最优极值。 -/
private structure StackBestInv (bars : List (MergedBar P)) (k0 : FractalKind)
    (seen : List (LocalFractal P)) (st : List (PenPivotCluster P)) : Prop where
  pol : StackPolInv k0 st
  mem_seen : ∀ c ∈ st, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ seen
  matches_tail : ClusterMatchesTail st
  time_ord : StackTimeOrd st
  has_best : ∃ c ∈ st, c.first.1.kind = k0 ∧
    ∀ y ∈ seen, y.kind = k0 → penPivots.betterExtreme y c.first.1 = false

/-- 设栈满足 `StackPolInv x.kind st`，栈顶首代表与 `x` 同性，且 `x` 严格优于栈内每个同性帧的首代表。
则 `penPivots.rewindPivots edge x st` 成功，结果栈顶是只含 `x` 的簇。 -/
private theorem rewindPivots_succeeds_of_beats_all
    (edge : LocalFractal P → LocalFractal P → Bool) (x : LocalFractal P)
    (st : List (PenPivotCluster P)) (hst : StackPolInv x.kind st)
    (hhead : ∀ h : st ≠ [], (st.head h).first.1.kind = x.kind)
    (hbeats : ∀ c ∈ st, c.first.1.kind = x.kind → penPivots.betterExtreme x c.first.1 = true) :
    ∃ ys, penPivots.rewindPivots edge x st = some ys ∧
      ∃ m, ys.head? = some ⟨m, []⟩ ∧ m.1 = x := by
  match st with
  | [] => exact absurd rfl hst.nonempty
  | p :: rest =>
    have hp_kind : p.first.1.kind = x.kind := hhead (by simp)
    have hbet : penPivots.betterExtreme x p.first.1 = true := hbeats p (by simp) hp_kind
    rw [penPivots.rewindPivots.eq_def]
    simp only [hbet, ↓reduceIte]
    cases hlink : penPivots.linkPivot edge rest.head? x with
    | some m =>
      have hm1 : m.1 = x := by
        cases hrh : rest.head? with
        | none =>
          rw [hrh] at hlink
          simp only [penPivots.linkPivot, Option.some.injEq] at hlink
          rw [← hlink]
        | some c =>
          rw [hrh] at hlink
          simp only [penPivots.linkPivot, Option.map_eq_some_iff] at hlink
          obtain ⟨⟨_, _⟩, _, hm⟩ := hlink
          rw [← hm]
      exact ⟨⟨m, []⟩ :: rest, rfl, m, rfl, hm1⟩
    | none =>
      cases rest with
      | nil =>
        simp [penPivots.linkPivot] at hlink
      | cons q earlier =>
        cases earlier with
        | nil =>
          have hq_ne : p.first.1.kind ≠ q.first.1.kind := (List.isChain_cons_cons.mp hst.alt).1
          have hqb : q.first.1.kind = x.kind := by simpa using hst.bottom_kind
          exact absurd (hp_kind.trans hqb.symm) hq_ne
        | cons e es =>
          have hpq : p.first.1.kind ≠ q.first.1.kind := (List.isChain_cons_cons.mp hst.alt).1
          have hqe : q.first.1.kind ≠ e.first.1.kind :=
            (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hst.alt).2).1
          have he_inv : StackPolInv x.kind (e :: es) := {
            nonempty := by simp
            cluster_eq := fun c hc => hst.cluster_eq c (by simp [hc])
            alt := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hst.alt).2).2
            bottom_kind := by simpa using hst.bottom_kind
          }
          have he_head : ∀ h : e :: es ≠ [], ((e :: es).head h).first.1.kind = x.kind := by
            intro _
            exact (fractalKind_ne_symm_eq hpq hqe).symm.trans hp_kind
          have he_beats : ∀ c ∈ e :: es, c.first.1.kind = x.kind →
              penPivots.betterExtreme x c.first.1 = true :=
            fun c hc => hbeats c (by simp [hc])
          exact rewindPivots_succeeds_of_beats_all edge x (e :: es) he_inv he_head he_beats
termination_by st.length

/-- `ValidPenPair` 包络推论：若 `v`、`x` 在 `bars` 上成笔，`v.first < c.first < x.first`，
`c` 与 `v` 同性，且 `bars[c.center]? = some c.middle`，则 `c` 不严格优于 `v`。 -/
private theorem not_better_of_validPenPair_between (r : PenRule) (bars : List (MergedBar P))
    {v c x : LocalFractal P}
    (hc_bar : bars[c.center]? = some c.middle)
    (hvc : v.first < c.first) (hcx : c.first < x.first)
    (hvkind : c.kind = v.kind)
    (hvp : ValidPenPair r bars v x) :
    penPivots.betterExtreme c v = false := by
  have hmid_strict := hvp.2.2.2.2.1
  have henv := hvp.2.2.2.2.2.2
  have hvc_c : v.center ≤ c.center := by simp only [LocalFractal.center]; omega
  have hcx_c : c.center ≤ x.center := by simp only [LocalFractal.center]; omega
  have hcmem : c.middle ∈ (bars.drop v.center).take (x.center - v.center + 1) := by
    have hidx : c.center - v.center < x.center - v.center + 1 := by omega
    have hget : ((bars.drop v.center).take (x.center - v.center + 1))[c.center - v.center]? = some c.middle := by
      rw [List.getElem?_take_of_lt hidx, List.getElem?_drop]
      have hadd : v.center + (c.center - v.center) = c.center := by omega
      rw [hadd]
      exact hc_bar
    exact List.mem_of_getElem? hget
  have hbound := List.all_eq_true.mp henv c.middle hcmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbound
  obtain ⟨hlo_le, hhi_le⟩ := hbound
  cases hv : v.kind with
  | top =>
    have hxk : x.kind = .bottom := by
      cases hx : x.kind
      · exact absurd (hv.trans hx.symm) hvp.1
      · rfl
    simp only [hv, reduceCtorEq, ↓reduceIte, Bar.strictUp] at hmid_strict
    have hlt : x.extreme < v.extreme := by
      simp only [LocalFractal.extreme, hv, hxk]
      exact lt_of_lt_of_le hmid_strict.1 v.middle.range.ordered
    have hmax : max v.extreme x.extreme = v.extreme := max_eq_left (le_of_lt hlt)
    rw [hmax] at hhi_le
    have hnot : ¬ (v.extreme < c.extreme) := by
      have hc_ext : c.extreme = c.middle.range.hi := by simp [LocalFractal.extreme, hvkind, hv]
      rw [hc_ext]
      exact not_lt.mpr hhi_le
    unfold penPivots.betterExtreme
    simp [hv, hnot]
  | bottom =>
    have hxk : x.kind = .top := by
      cases hx : x.kind
      · rfl
      · exact absurd (hv.trans hx.symm) hvp.1
    simp only [hv, ↓reduceIte, Bar.strictUp] at hmid_strict
    have hlt : v.extreme < x.extreme := by
      simp only [LocalFractal.extreme, hv, hxk]
      exact lt_of_lt_of_le hmid_strict.1 x.middle.range.ordered
    have hmin : min v.extreme x.extreme = v.extreme := min_eq_left (le_of_lt hlt)
    rw [hmin] at hlo_le
    have hnot : ¬ (c.extreme < v.extreme) := by
      have hc_ext : c.extreme = c.middle.range.lo := by simp [LocalFractal.extreme, hvkind, hv]
      rw [hc_ext]
      exact not_lt.mpr hlo_le
    unfold penPivots.betterExtreme
    simp [hv, hnot]

/-- 若 `x.kind ≠ k0` 且 `penPivots.rewindPivots` 在满足 `StackPolInv k0` 的栈上成功，
则必定链接到栈内某个性质为 `k0` 的帧 `b` 上，且 `b` 留在结果栈 `ys` 中。 -/
private theorem rewindPivots_extract_link (edge : LocalFractal P → LocalFractal P → Bool)
    (k0 : FractalKind) (x : LocalFractal P) (hxk : x.kind ≠ k0)
    (st ys : List (PenPivotCluster P)) (hst : StackPolInv k0 st)
    (hhead : ∀ h : st ≠ [], (st.head h).first.1.kind = x.kind)
    (hrew : penPivots.rewindPivots edge x st = some ys) :
    ∃ b ∈ ys, b ∈ st ∧ b.first.1.kind = k0 ∧
      ∃ dm ∈ b.first :: b.laterRev, edge dm.1 x = true := by
  match st with
  | [] => exact absurd rfl hst.nonempty
  | p :: rest =>
    rw [penPivots.rewindPivots.eq_def] at hrew
    by_cases hbet : penPivots.betterExtreme x p.first.1 = true
    · simp only [hbet, ↓reduceIte] at hrew
      cases hlink : penPivots.linkPivot edge rest.head? x with
      | some m =>
        simp only [hlink, Option.some.injEq] at hrew
        subst ys
        cases rest with
        | nil =>
          have hpk : p.first.1.kind = k0 := by simpa using hst.bottom_kind
          have hpx : p.first.1.kind = x.kind := hhead (by simp)
          exact absurd (hpx.symm.trans hpk) hxk
        | cons b bs =>
          simp only [List.head?_cons, penPivots.linkPivot, Option.map_eq_some_iff] at hlink
          obtain ⟨⟨v, pref⟩, hhead_f, _⟩ := hlink
          have hfilt := List.mem_filter.mp (List.mem_of_head? hhead_f)
          have hpb : p.first.1.kind ≠ b.first.1.kind := (List.isChain_cons_cons.mp hst.alt).1
          have hpx : p.first.1.kind = x.kind := hhead (by simp)
          have hbk : b.first.1.kind = k0 :=
            fractalKind_eq_of_ne_ne (hpx ▸ hpb) hxk
          exact ⟨b, by simp, by simp, hbk, (v, pref), hfilt.1, hfilt.2⟩
      | none =>
        simp only [hlink] at hrew
        cases rest with
        | nil => contradiction
        | cons q earlier =>
          cases earlier with
          | nil =>
            dsimp only at hrew
            rw [penPivots.rewindPivots.eq_def] at hrew
            simp at hrew
          | cons e es =>
            have hpq : p.first.1.kind ≠ q.first.1.kind := (List.isChain_cons_cons.mp hst.alt).1
            have hqe : q.first.1.kind ≠ e.first.1.kind :=
              (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hst.alt).2).1
            have hinv_e : StackPolInv k0 (e :: es) := {
              nonempty := by simp
              cluster_eq := fun c hc => hst.cluster_eq c (by simp [hc])
              alt := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hst.alt).2).2
              bottom_kind := by simpa using hst.bottom_kind
            }
            have hhead_e : ∀ h : e :: es ≠ [], ((e :: es).head h).first.1.kind = x.kind := by
              intro _
              exact (fractalKind_ne_symm_eq hpq hqe).symm.trans (hhead (by simp))
            obtain ⟨b, hbys, hbe, hbk, dm, hdm, hedge⟩ :=
              rewindPivots_extract_link edge k0 x hxk (e :: es) ys hinv_e hhead_e hrew
            exact ⟨b, hbys, by simp [hbe], hbk, dm, hdm, hedge⟩
    · simp [hbet] at hrew
termination_by st.length

/-- 若 `a` 与 `b` 同性、`a` 不严格优于 `b`，且 `y` 不严格优于 `a`，则 `y` 不严格优于 `b`。 -/
private theorem not_better_of_not_better_trans {y a b : LocalFractal P}
    (hkab : a.kind = b.kind)
    (hba : penPivots.betterExtreme a b = false)
    (hya : penPivots.betterExtreme y a = false) :
    penPivots.betterExtreme y b = false := by
  cases h : penPivots.betterExtreme y b with
  | false => rfl
  | true =>
    exfalso
    have h1 := (betterExtreme_eq_true_iff y b).mp h
    have hnb : ¬ (if b.kind = .top then b.extreme < a.extreme else a.extreme < b.extreme) := by
      intro hc
      have : penPivots.betterExtreme a b = true := (betterExtreme_eq_true_iff a b).mpr ⟨hkab, hc⟩
      simp [hba] at this
    have hyb_lt : if a.kind = .top then a.extreme < y.extreme else y.extreme < a.extreme := by
      cases hb : b.kind <;> rw [hb] at hkab h1 hnb <;> rw [hkab]
      · simp only [↓reduceIte, not_lt] at h1 hnb ⊢
        exact lt_of_le_of_lt hnb h1.2
      · simp only [reduceCtorEq, ↓reduceIte, not_lt] at h1 hnb ⊢
        exact lt_of_lt_of_le h1.2 hnb
    have : penPivots.betterExtreme y a = true :=
      (betterExtreme_eq_true_iff y a).mpr ⟨h1.1.trans hkab.symm, hyb_lt⟩
    simp [hya] at this

/-- `penPivots.rewindPivots` 保持结构性质（成员、链匹配、时间序），且当 `x` 不严格优于全历史最优 `k0` 时，
新栈仍含全历史最优 `k0` 帧。 -/
private theorem rewindPivots_preserves_best (r : PenRule) (bars : List (MergedBar P))
    (k0 : FractalKind) (seen : List (LocalFractal P)) (x : LocalFractal P)
    (hseen_bars : ∀ f ∈ seen, bars[f.center]? = some f.middle)
    (hx_gt : ∀ f ∈ seen, f.first < x.first)
    (st ys : List (PenPivotCluster P)) (hst : StackPolInv k0 st)
    (hmem : ∀ c ∈ st, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ seen)
    (hmatch : ClusterMatchesTail st)
    (htime : StackTimeOrd st)
    (hhead : ∀ h : st ≠ [], (st.head h).first.1.kind = x.kind)
    (hrew : penPivots.rewindPivots (fun a b => decide (ValidPenPair r bars a b)) x st = some ys) :
    (∀ c ∈ ys, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ seen ++ [x]) ∧
    ClusterMatchesTail ys ∧
    StackTimeOrd ys ∧
    (∀ cStar ∈ st, cStar.first.1.kind = k0 →
      (∀ y ∈ seen, y.kind = k0 → penPivots.betterExtreme y cStar.first.1 = false) →
      (x.kind = k0 → penPivots.betterExtreme x cStar.first.1 = false) →
      ∃ c' ∈ ys, c'.first.1.kind = k0 ∧
        ∀ y ∈ seen ++ [x], y.kind = k0 → penPivots.betterExtreme y c'.first.1 = false) := by
  let edge : LocalFractal P → LocalFractal P → Bool := fun a b => decide (ValidPenPair r bars a b)
  match st with
  | [] => exact absurd rfl hst.nonempty
  | p :: rest =>
    change penPivots.rewindPivots edge x (p :: rest) = some ys at hrew
    rw [penPivots.rewindPivots.eq_def] at hrew
    by_cases hbet : penPivots.betterExtreme x p.first.1 = true
    · simp only [hbet, ↓reduceIte] at hrew
      cases hlink : penPivots.linkPivot edge rest.head? x with
      | some m =>
        simp only [hlink, Option.some.injEq] at hrew
        subst ys
        have hm_info : m.1 = x ∧ (∀ d, rest.head? = some d →
            ∃ dm ∈ d.first :: d.laterRev, m.2 = dm.1 :: dm.2 ∧ ValidPenPair r bars dm.1 x) ∧
            (rest = [] → m.2 = []) := by
          cases hrh : rest with
          | nil =>
            rw [hrh] at hlink
            simp only [List.head?_nil, penPivots.linkPivot, Option.some.injEq] at hlink
            rw [← hlink]
            exact ⟨rfl, by simp, fun _ => rfl⟩
          | cons d ds =>
            rw [hrh] at hlink
            simp only [List.head?_cons, penPivots.linkPivot, Option.map_eq_some_iff] at hlink
            obtain ⟨⟨v, pref⟩, hhead_f, hm_eq⟩ := hlink
            rw [← hm_eq]
            have hfilt := List.mem_filter.mp (List.mem_of_head? hhead_f)
            refine ⟨rfl, ?_, by simp⟩
            intro d' hd'
            simp only [List.head?_cons, Option.some.injEq] at hd'
            subst hd'
            exact ⟨(v, pref), hfilt.1, rfl, of_decide_eq_true hfilt.2⟩
        obtain ⟨hm1, hm_step, hm_nil⟩ := hm_info
        have hmem_ys : ∀ c ∈ (⟨m, []⟩ :: rest), ∀ u ∈ c.first :: c.laterRev, u.1 ∈ seen ++ [x] := by
          intro c hc u hu
          rcases List.mem_cons.mp hc with rfl | hc'
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            subst hu; simp [hm1]
          · exact List.mem_append_left _ (hmem c (List.mem_cons_of_mem _ hc') u hu)
        have hmatch_ys : ClusterMatchesTail (⟨m, []⟩ :: rest) := by
          cases hrest : rest with
          | nil =>
            intro u hu
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            subst hu
            exact hm_nil hrest
          | cons d ds =>
            refine ⟨?_, ?_⟩
            · intro u hu
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              subst hu
              obtain ⟨dm, hdm, hpref, _⟩ := hm_step d (by simp [hrest])
              exact ⟨dm, hdm, hpref⟩
            · rw [hrest] at hmatch
              exact hmatch.2
        have htime_ys : StackTimeOrd (⟨m, []⟩ :: rest) := by
          refine ⟨?_, htime.2⟩
          intro d hd u hu dm hdm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          subst hu
          rw [hm1]
          exact hx_gt dm.1 (hmem d (List.mem_cons_of_mem _ hd) dm hdm)
        refine ⟨hmem_ys, hmatch_ys, htime_ys, ?_⟩
        intro cStar hcStar hcStar_k hbest_seen hbest_x
        rcases List.mem_cons.mp hcStar with rfl | hcStar_rest
        · have hxk : x.kind = k0 := ((betterExtreme_eq_true_iff x cStar.first.1).mp hbet).1.trans hcStar_k
          have hf := hbest_x hxk
          simp [hbet] at hf
        · refine ⟨cStar, List.mem_cons_of_mem _ hcStar_rest, hcStar_k, ?_⟩
          intro y hy hyk
          rcases List.mem_append.mp hy with hy_s | hy_x
          · exact hbest_seen y hy_s hyk
          · simp only [List.mem_singleton] at hy_x
            subst hy_x
            exact hbest_x hyk
      | none =>
        simp only [hlink] at hrew
        cases rest with
        | nil => contradiction
        | cons q earlier =>
          cases earlier with
          | nil =>
            dsimp only at hrew
            rw [penPivots.rewindPivots.eq_def] at hrew
            simp at hrew
          | cons e es =>
            have hpq : p.first.1.kind ≠ q.first.1.kind := (List.isChain_cons_cons.mp hst.alt).1
            have hqe : q.first.1.kind ≠ e.first.1.kind :=
              (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hst.alt).2).1
            have hinv_e : StackPolInv k0 (e :: es) := {
              nonempty := by simp
              cluster_eq := fun c hc => hst.cluster_eq c (by simp [hc])
              alt := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hst.alt).2).2
              bottom_kind := by simpa using hst.bottom_kind
            }
            have hhead_e : ∀ h : e :: es ≠ [], ((e :: es).head h).first.1.kind = x.kind := by
              intro _
              exact (fractalKind_ne_symm_eq hpq hqe).symm.trans (hhead (by simp))
            have hmatch_e : ClusterMatchesTail (e :: es) := hmatch.2.2
            have htime_e : StackTimeOrd (e :: es) := htime.2.2
            obtain ⟨hmem_ys, hmatch_ys, htime_ys, hbest_ys⟩ :=
              rewindPivots_preserves_best r bars k0 seen x hseen_bars hx_gt (e :: es) ys hinv_e
                (fun c hc => hmem c (by simp [hc])) hmatch_e htime_e hhead_e hrew
            refine ⟨hmem_ys, hmatch_ys, htime_ys, ?_⟩
            intro cStar hcStar hcStar_k hbest_seen hbest_x
            simp only [List.mem_cons] at hcStar
            rcases hcStar with rfl | rfl | hcStar_e
            · have hxk : x.kind = k0 := ((betterExtreme_eq_true_iff x cStar.first.1).mp hbet).1.trans hcStar_k
              have hf := hbest_x hxk
              simp [hbet] at hf
            · have hxk_ne : x.kind ≠ k0 := by
                have hpx : p.first.1.kind = x.kind := hhead (by simp)
                rw [← hpx, ← hcStar_k]
                exact hpq
              obtain ⟨b, hbys, hbe, hbk, dm, hdm, hedge⟩ :=
                rewindPivots_extract_link edge k0 x hxk_ne (e :: es) ys hinv_e hhead_e hrew
              have hq_seen : cStar.first.1 ∈ seen := hmem cStar (by simp) cStar.first (by simp)
              have hq_bar : bars[cStar.first.1.center]? = some cStar.first.1.middle :=
                hseen_bars cStar.first.1 hq_seen
              have hdm_lt_q : dm.1.first < cStar.first.1.first :=
                htime.2.1 b hbe cStar.first (by simp) dm hdm
              have hq_lt_x : cStar.first.1.first < x.first := hx_gt cStar.first.1 hq_seen
              have hdm_eq : penPivots.equalExtreme dm.1 b.first.1 = true :=
                hinv_e.cluster_eq b hbe dm hdm
              have hdm_k : dm.1.kind = k0 := ((equalExtreme_eq_true_iff dm.1 b.first.1).mp hdm_eq).1.trans hbk
              have hq_not_bet_dm : penPivots.betterExtreme cStar.first.1 dm.1 = false :=
                not_better_of_validPenPair_between r bars hq_bar hdm_lt_q hq_lt_x
                  (hcStar_k.trans hdm_k.symm) (of_decide_eq_true hedge)
              have hq_not_bet_b : penPivots.betterExtreme cStar.first.1 b.first.1 = false := by
                cases h : penPivots.betterExtreme cStar.first.1 b.first.1 with
                | false => rfl
                | true =>
                  exfalso
                  have hsym : penPivots.equalExtreme b.first.1 dm.1 = true := by
                    rw [equalExtreme_eq_true_iff] at hdm_eq ⊢
                    exact ⟨hdm_eq.1.symm, hdm_eq.2.symm⟩
                  have hc := betterExtreme_of_equal_right h hsym
                  simp [hq_not_bet_dm] at hc
              refine ⟨b, hbys, hbk, ?_⟩
              intro y hy hyk
              have hy_not_q : penPivots.betterExtreme y cStar.first.1 = false := by
                rcases List.mem_append.mp hy with hy_s | hy_x
                · exact hbest_seen y hy_s hyk
                · simp only [List.mem_singleton] at hy_x
                  subst hy_x
                  exact hbest_x hyk
              exact not_better_of_not_better_trans (hcStar_k.trans hbk.symm) hq_not_bet_b hy_not_q
            · exact hbest_ys cStar (List.mem_cons.mpr hcStar_e) hcStar_k hbest_seen hbest_x
    · simp [hbet] at hrew
termination_by st.length

/-- `penPivots.stepPivots` 保持完整的 `StackBestInv`。 -/
private theorem stepPivots_best_inv (r : PenRule) (bars : List (MergedBar P))
    (k0 : FractalKind) (seen : List (LocalFractal P)) (x : LocalFractal P)
    (st : List (PenPivotCluster P))
    (hseen_bars : ∀ f ∈ seen, bars[f.center]? = some f.middle)
    (hx_gt : ∀ f ∈ seen, f.first < x.first)
    (hinv : StackBestInv bars k0 seen st) :
    StackBestInv bars k0 (seen ++ [x])
      (penPivots.stepPivots (fun a b => decide (ValidPenPair r bars a b)) st x) := by
  let edge : LocalFractal P → LocalFractal P → Bool := fun a b => decide (ValidPenPair r bars a b)
  obtain ⟨hst_pol', _⟩ := stepPivots_pol_inv edge k0 st x hinv.pol
  obtain ⟨cStar, hcStar_mem, hcStar_k, hcStar_best⟩ := hinv.has_best
  cases hst_eq : st with
  | nil => exact absurd hst_eq hinv.pol.nonempty
  | cons a rest =>
    rw [hst_eq] at hinv hst_pol' hcStar_mem
    have hkeep_seen : ∀ c ∈ a :: rest, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ seen ++ [x] :=
      fun c hc m hm => List.mem_append_left _ (hinv.mem_seen c hc m hm)
    have hkeep_best : (x.kind = k0 → penPivots.betterExtreme x cStar.first.1 = false) →
        ∃ c ∈ a :: rest, c.first.1.kind = k0 ∧
          ∀ y ∈ seen ++ [x], y.kind = k0 → penPivots.betterExtreme y c.first.1 = false := by
      intro hbx
      refine ⟨cStar, hcStar_mem, hcStar_k, ?_⟩
      intro y hy hyk
      rcases List.mem_append.mp hy with hy_s | hy_x
      · exact hcStar_best y hy_s hyk
      · simp only [List.mem_singleton] at hy_x; subst hy_x; exact hbx hyk
    have hx_beats_all : x.kind = k0 → penPivots.betterExtreme x cStar.first.1 = true →
        ∀ c ∈ a :: rest, c.first.1.kind = k0 → penPivots.betterExtreme x c.first.1 = true := by
      intro hxk hbx c hc hck
      have hc_seen : c.first.1 ∈ seen := hinv.mem_seen c hc c.first (by simp)
      exact betterExtreme_of_not_better (hck.trans hcStar_k.symm)
        (hcStar_best c.first.1 hc_seen hck) hbx
    have hx_is_best : x.kind = k0 → penPivots.betterExtreme x cStar.first.1 = true →
        ∀ y ∈ seen ++ [x], y.kind = k0 → penPivots.betterExtreme y x = false := by
      intro hxk hbx y hy hyk
      rcases List.mem_append.mp hy with hy_s | hy_x
      · cases h : penPivots.betterExtreme y x with
        | false => rfl
        | true =>
          exfalso
          have hcontra := betterExtreme_trans h hbx
          have hnb := hcStar_best y hy_s hyk
          simp [hcontra] at hnb
      · simp only [List.mem_singleton] at hy_x; subst hy_x
        exact betterExtreme_irrefl y
    dsimp only [penPivots.stepPivots] at hst_pol' ⊢
    by_cases heq : penPivots.equalExtreme x a.first.1 = true
    · simp only [heq, ↓reduceIte] at hst_pol' ⊢
      have hnb_x : x.kind = k0 → penPivots.betterExtreme x cStar.first.1 = false := by
        intro hxk
        have hak : a.first.1.kind = k0 := ((equalExtreme_eq_true_iff x a.first.1).mp heq).1.symm.trans hxk
        have ha_nb := hcStar_best a.first.1 (hinv.mem_seen a (by simp) a.first (by simp)) hak
        cases h : penPivots.betterExtreme x cStar.first.1 with
        | false => rfl
        | true =>
          exfalso
          have h1 := (betterExtreme_eq_true_iff x cStar.first.1).mp h
          have h2 := (equalExtreme_eq_true_iff x a.first.1).mp heq
          have ha_bet : penPivots.betterExtreme a.first.1 cStar.first.1 = true := by
            rw [betterExtreme_eq_true_iff]
            rw [← h2.1, ← h2.2]
            exact h1
          simp [ha_bet] at ha_nb
      cases hlink : penPivots.linkPivot edge rest.head? x with
      | none =>
        exact {
          pol := by simpa [hlink] using hst_pol'
          mem_seen := hkeep_seen
          matches_tail := hinv.matches_tail
          time_ord := hinv.time_ord
          has_best := hkeep_best hnb_x
        }
      | some m =>
        have hm_info : m.1 = x ∧ (∀ d, rest.head? = some d →
            ∃ dm ∈ d.first :: d.laterRev, m.2 = dm.1 :: dm.2) ∧ (rest = [] → m.2 = []) := by
          cases hrh : rest with
          | nil =>
            rw [hrh] at hlink
            simp only [List.head?_nil, penPivots.linkPivot, Option.some.injEq] at hlink
            rw [← hlink]; exact ⟨rfl, by simp, fun _ => rfl⟩
          | cons d ds =>
            rw [hrh] at hlink
            simp only [List.head?_cons, penPivots.linkPivot, Option.map_eq_some_iff] at hlink
            obtain ⟨⟨v, pref⟩, hhead_f, hm_eq⟩ := hlink
            rw [← hm_eq]
            have hfilt := List.mem_filter.mp (List.mem_of_head? hhead_f)
            refine ⟨rfl, ?_, by simp⟩
            intro d' hd'; simp only [List.head?_cons, Option.some.injEq] at hd'; subst hd'
            exact ⟨(v, pref), hfilt.1, rfl⟩
        obtain ⟨hm1, hm_step, hm_nil⟩ := hm_info
        refine {
          pol := by simpa [hlink] using hst_pol'
          mem_seen := by
            intro c hc u hu
            rcases List.mem_cons.mp hc with rfl | hc'
            · simp only [List.mem_cons] at hu
              rcases hu with rfl | rfl | hu'
              · exact hkeep_seen a (by simp) a.first (by simp)
              · simp [hm1]
              · exact hkeep_seen a (by simp) u (by simp [hu'])
            · exact hkeep_seen c (List.mem_cons_of_mem _ hc') u hu
          matches_tail := by
            cases hrest : rest with
            | nil =>
              rw [hrest] at hinv
              intro u hu
              simp only [List.mem_cons] at hu
              rcases hu with rfl | rfl | hu'
              · exact hinv.matches_tail a.first (by simp)
              · exact hm_nil hrest
              · exact hinv.matches_tail u (by simp [hu'])
            | cons d ds =>
              rw [hrest] at hinv
              refine ⟨?_, hinv.matches_tail.2⟩
              intro u hu
              simp only [List.mem_cons] at hu
              rcases hu with rfl | rfl | hu'
              · exact hinv.matches_tail.1 a.first (by simp)
              · exact hm_step d (by simp [hrest])
              · exact hinv.matches_tail.1 u (by simp [hu'])
          time_ord := by
            refine ⟨?_, hinv.time_ord.2⟩
            intro d hd u hu dm hdm
            simp only [List.mem_cons] at hu
            rcases hu with rfl | rfl | hu'
            · exact hinv.time_ord.1 d hd a.first (by simp) dm hdm
            · rw [hm1]; exact hx_gt dm.1 (hinv.mem_seen d (List.mem_cons_of_mem _ hd) dm hdm)
            · exact hinv.time_ord.1 d hd u (by simp [hu']) dm hdm
          has_best := by
            obtain ⟨c, hc, hck, hcb⟩ := hkeep_best hnb_x
            rcases List.mem_cons.mp hc with hca | hc'
            · subst hca
              exact ⟨{ c with laterRev := m :: c.laterRev }, by simp, hck, hcb⟩
            · exact ⟨c, List.mem_cons_of_mem _ hc', hck, hcb⟩
        }
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hst_pol' ⊢
      by_cases hkind : x.kind = a.first.1.kind
      · simp only [hkind, ↓reduceIte] at hst_pol' ⊢
        by_cases hbx : x.kind = k0 ∧ penPivots.betterExtreme x cStar.first.1 = true
        · obtain ⟨hxk, hbet_star⟩ := hbx
          have hpol_x : StackPolInv x.kind (a :: rest) := hxk ▸ hinv.pol
          obtain ⟨ys, hrew, m, hys_head, hm1⟩ := rewindPivots_succeeds_of_beats_all edge x (a :: rest)
            hpol_x (by intro _; exact hkind.symm)
            (fun c hc hck => hx_beats_all hxk hbet_star c hc (hck.trans hxk))
          rw [hrew] at hst_pol' ⊢
          obtain ⟨hmem_ys, hmatch_ys, htime_ys, _⟩ :=
            rewindPivots_preserves_best r bars k0 seen x hseen_bars hx_gt (a :: rest) ys hinv.pol
              hinv.mem_seen hinv.matches_tail hinv.time_ord (by intro _; exact hkind.symm) hrew
          exact {
            pol := by simpa using hst_pol'
            mem_seen := hmem_ys
            matches_tail := hmatch_ys
            time_ord := htime_ys
            has_best := ⟨⟨m, []⟩, List.mem_of_head? hys_head, by simpa [hm1] using hxk,
              by simpa [hm1] using hx_is_best hxk hbet_star⟩
          }
        · have hnb_x : x.kind = k0 → penPivots.betterExtreme x cStar.first.1 = false := by
            intro hxk
            cases h : penPivots.betterExtreme x cStar.first.1 with
            | false => rfl
            | true => exact absurd ⟨hxk, h⟩ hbx
          cases hrew : penPivots.rewindPivots edge x (a :: rest) with
          | none =>
            exact {
              pol := by simpa [hrew] using hst_pol'
              mem_seen := hkeep_seen
              matches_tail := hinv.matches_tail
              time_ord := hinv.time_ord
              has_best := hkeep_best hnb_x
            }
          | some ys =>
            obtain ⟨hmem_ys, hmatch_ys, htime_ys, hbest_ys⟩ :=
              rewindPivots_preserves_best r bars k0 seen x hseen_bars hx_gt (a :: rest) ys hinv.pol
                hinv.mem_seen hinv.matches_tail hinv.time_ord (by intro _; exact hkind.symm) hrew
            exact {
              pol := by simpa [hrew] using hst_pol'
              mem_seen := hmem_ys
              matches_tail := hmatch_ys
              time_ord := htime_ys
              has_best := hbest_ys cStar hcStar_mem hcStar_k hcStar_best hnb_x
            }
      · simp only [hkind, ↓reduceIte] at hst_pol' ⊢
        cases hlink : penPivots.linkPivot edge (some a) x with
        | some m =>
          simp only [penPivots.linkPivot, Option.map_eq_some_iff] at hlink
          obtain ⟨⟨v, pref⟩, hhead_f, hm_eq⟩ := hlink
          have hfilt := List.mem_filter.mp (List.mem_of_head? hhead_f)
          have hm1 : m.1 = x := by rw [← hm_eq]
          have hm2 : m.2 = v :: pref := by rw [← hm_eq]
          refine {
            pol := by simpa [penPivots.linkPivot, hhead_f, hm_eq] using hst_pol'
            mem_seen := by
              intro c hc u hu
              rcases List.mem_cons.mp hc with rfl | hc'
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                subst hu; simp [hm1]
              · exact hkeep_seen c hc' u hu
            matches_tail := by
              refine ⟨?_, hinv.matches_tail⟩
              intro u hu
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              subst hu
              exact ⟨(v, pref), hfilt.1, hm2⟩
            time_ord := by
              refine ⟨?_, hinv.time_ord⟩
              intro d hd u hu dm hdm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              subst hu; rw [hm1]
              exact hx_gt dm.1 (hinv.mem_seen d hd dm hdm)
            has_best := by
              by_cases hbx : x.kind = k0 ∧ penPivots.betterExtreme x cStar.first.1 = true
              · exact ⟨⟨m, []⟩, by simp, by simpa [hm1] using hbx.1,
                  by simpa [hm1] using hx_is_best hbx.1 hbx.2⟩
              · have hnb_x : x.kind = k0 → penPivots.betterExtreme x cStar.first.1 = false := by
                  intro hxk
                  cases h : penPivots.betterExtreme x cStar.first.1 with
                  | false => rfl
                  | true => exact absurd ⟨hxk, h⟩ hbx
                obtain ⟨c, hc, hck, hcb⟩ := hkeep_best hnb_x
                exact ⟨c, List.mem_cons_of_mem _ hc, hck, hcb⟩
          }
        | none =>
          rw [hlink] at hst_pol'
          by_cases hbx : x.kind = k0 ∧ penPivots.betterExtreme x cStar.first.1 = true
          · obtain ⟨hxk, hbet_star⟩ := hbx
            cases rest with
            | nil =>
              have hak : a.first.1.kind = k0 := by simpa using hinv.pol.bottom_kind
              exact absurd (hxk.trans hak.symm) hkind
            | cons b bs =>
              have hab : a.first.1.kind ≠ b.first.1.kind := (List.isChain_cons_cons.mp hinv.pol.alt).1
              have hinv_b : StackPolInv k0 (b :: bs) := {
                nonempty := by simp
                cluster_eq := fun c hc => hinv.pol.cluster_eq c (List.mem_cons_of_mem _ hc)
                alt := (List.isChain_cons_cons.mp hinv.pol.alt).2
                bottom_kind := by simpa using hinv.pol.bottom_kind
              }
              have hbx_k : b.first.1.kind = x.kind := fractalKind_eq_of_ne_ne hab (Ne.symm hkind)
              obtain ⟨ys, hrew, m, hys_head, hm1⟩ := rewindPivots_succeeds_of_beats_all edge x (b :: bs)
                (hxk ▸ hinv_b) (by intro _; exact hbx_k)
                (fun c hc hck => hx_beats_all hxk hbet_star c (List.mem_cons_of_mem _ hc) (hck.trans hxk))
              rw [hrew] at hst_pol' ⊢
              obtain ⟨hmem_ys, hmatch_ys, htime_ys, _⟩ :=
                rewindPivots_preserves_best r bars k0 seen x hseen_bars hx_gt (b :: bs) ys hinv_b
                  (fun c hc => hinv.mem_seen c (List.mem_cons_of_mem _ hc))
                  hinv.matches_tail.2 hinv.time_ord.2 (by intro _; exact hbx_k) hrew
              exact {
                pol := by simpa using hst_pol'
                mem_seen := hmem_ys
                matches_tail := hmatch_ys
                time_ord := htime_ys
                has_best := ⟨⟨m, []⟩, List.mem_of_head? hys_head, by simpa [hm1] using hxk,
                  by simpa [hm1] using hx_is_best hxk hbet_star⟩
              }
          · have hnb_x : x.kind = k0 → penPivots.betterExtreme x cStar.first.1 = false := by
              intro hxk
              cases h : penPivots.betterExtreme x cStar.first.1 with
              | false => rfl
              | true => exact absurd ⟨hxk, h⟩ hbx
            cases hrew : penPivots.rewindPivots edge x rest with
            | none =>
              exact {
                pol := by simpa [hrew] using hst_pol'
                mem_seen := hkeep_seen
                matches_tail := hinv.matches_tail
                time_ord := hinv.time_ord
                has_best := hkeep_best hnb_x
              }
            | some ys =>
              cases rest with
              | nil =>
                rw [penPivots.rewindPivots.eq_def] at hrew
                simp at hrew
              | cons b bs =>
                have hab : a.first.1.kind ≠ b.first.1.kind := (List.isChain_cons_cons.mp hinv.pol.alt).1
                have hinv_b : StackPolInv k0 (b :: bs) := {
                  nonempty := by simp
                  cluster_eq := fun c hc => hinv.pol.cluster_eq c (List.mem_cons_of_mem _ hc)
                  alt := (List.isChain_cons_cons.mp hinv.pol.alt).2
                  bottom_kind := by simpa using hinv.pol.bottom_kind
                }
                have hbx_k : b.first.1.kind = x.kind := fractalKind_eq_of_ne_ne hab (Ne.symm hkind)
                obtain ⟨hmem_ys, hmatch_ys, htime_ys, hbest_ys⟩ :=
                  rewindPivots_preserves_best r bars k0 seen x hseen_bars hx_gt (b :: bs) ys hinv_b
                    (fun c hc => hinv.mem_seen c (List.mem_cons_of_mem _ hc))
                    hinv.matches_tail.2 hinv.time_ord.2 (by intro _; exact hbx_k) hrew
                refine {
                  pol := by simpa [hrew] using hst_pol'
                  mem_seen := hmem_ys
                  matches_tail := hmatch_ys
                  time_ord := htime_ys
                  has_best := ?_
                }
                rcases List.mem_cons.mp hcStar_mem with rfl | hcStar_b
                · -- cStar = a: a.kind = k0, x.kind ≠ a.kind = k0, and b::bs linked to x!
                  have hxk_ne : x.kind ≠ k0 := by rw [← hcStar_k]; exact hkind
                  obtain ⟨d, hdys, hdb, hdk, dm, hdm, hedge⟩ :=
                    rewindPivots_extract_link edge k0 x hxk_ne (b :: bs) ys hinv_b
                      (by intro _; exact hbx_k) hrew
                  have ha_seen : cStar.first.1 ∈ seen := hinv.mem_seen cStar (by simp) cStar.first (by simp)
                  have ha_bar : bars[cStar.first.1.center]? = some cStar.first.1.middle :=
                    hseen_bars cStar.first.1 ha_seen
                  have hdm_lt_a : dm.1.first < cStar.first.1.first :=
                    hinv.time_ord.1 d hdb cStar.first (by simp) dm hdm
                  have ha_lt_x : cStar.first.1.first < x.first := hx_gt cStar.first.1 ha_seen
                  have hdm_eq : penPivots.equalExtreme dm.1 d.first.1 = true :=
                    hinv_b.cluster_eq d hdb dm hdm
                  have hdm_k : dm.1.kind = k0 := ((equalExtreme_eq_true_iff dm.1 d.first.1).mp hdm_eq).1.trans hdk
                  have ha_not_bet_dm : penPivots.betterExtreme cStar.first.1 dm.1 = false :=
                    not_better_of_validPenPair_between r bars ha_bar hdm_lt_a ha_lt_x
                      (hcStar_k.trans hdm_k.symm) (of_decide_eq_true hedge)
                  have ha_not_bet_d : penPivots.betterExtreme cStar.first.1 d.first.1 = false := by
                    cases h : penPivots.betterExtreme cStar.first.1 d.first.1 with
                    | false => rfl
                    | true =>
                      exfalso
                      have hsym : penPivots.equalExtreme d.first.1 dm.1 = true := by
                        rw [equalExtreme_eq_true_iff] at hdm_eq ⊢
                        exact ⟨hdm_eq.1.symm, hdm_eq.2.symm⟩
                      have hc := betterExtreme_of_equal_right h hsym
                      simp [ha_not_bet_dm] at hc
                  refine ⟨d, hdys, hdk, ?_⟩
                  intro y hy hyk
                  have hy_not_a : penPivots.betterExtreme y cStar.first.1 = false := by
                    rcases List.mem_append.mp hy with hy_s | hy_x
                    · exact hcStar_best y hy_s hyk
                    · simp only [List.mem_singleton] at hy_x; subst hy_x; exact hnb_x hyk
                  exact not_better_of_not_better_trans (hcStar_k.trans hdk.symm) ha_not_bet_d hy_not_a
                · exact hbest_ys cStar hcStar_b hcStar_k hcStar_best hnb_x

private theorem foldl_stepPivots_best_inv (r : PenRule) (bars : List (MergedBar P))
    (k0 : FractalKind) :
    ∀ (xs seen : List (LocalFractal P)) (st : List (PenPivotCluster P)),
      (∀ f ∈ seen ++ xs, bars[f.center]? = some f.middle) →
      (seen ++ xs).Pairwise (fun a b => a.first < b.first) →
      StackBestInv bars k0 seen st →
      StackBestInv bars k0 (seen ++ xs)
        (xs.foldl (penPivots.stepPivots (fun a b => decide (ValidPenPair r bars a b))) st) := by
  intro xs
  induction xs with
  | nil =>
    intro seen st _ _ hinv
    simpa using hinv
  | cons x rest ih =>
    intro seen st hbars hpw hinv
    have hseen_bars : ∀ f ∈ seen, bars[f.center]? = some f.middle :=
      fun f hf => hbars f (List.mem_append_left _ hf)
    have hx_gt : ∀ f ∈ seen, f.first < x.first := by
      intro f hf
      have hpw' := List.pairwise_append.mp hpw
      exact hpw'.2.2 f hf x (by simp)
    have hinv' := stepPivots_best_inv r bars k0 seen x st hseen_bars hx_gt hinv
    have happ : (seen ++ [x]) ++ rest = seen ++ (x :: rest) := by simp
    have hbars' : ∀ f ∈ (seen ++ [x]) ++ rest, bars[f.center]? = some f.middle := by
      rw [happ]; exact hbars
    have hpw' : ((seen ++ [x]) ++ rest).Pairwise (fun a b => a.first < b.first) := by
      rw [happ]; exact hpw
    have hfin := ih (seen ++ [x]) _ hbars' hpw' hinv'
    simpa [happ] using hfin

/-! ## 第三部分：`penPivots.penRepair` 保持首极性最优极值，推出 INV-P3 -/

/-- 若链 `xs` 含 `k0` 性质的全局最优元素，则一步 `penPivots.penRepair` 后仍含 `k0` 性质的全局最优元素。 -/
private theorem penRepair_preserves_best (tie : PenTiePolicy)
    (edge : LocalFractal P → LocalFractal P → Bool)
    (allPivots : List (LocalFractal P)) (k0 : FractalKind) :
    ∀ (xs : List (LocalFractal P)) (prior : Option (LocalFractal P)) (ys : List (LocalFractal P)),
      penPivots.penRepair tie edge allPivots prior xs = some ys →
      ∀ c ∈ xs, c.kind = k0 →
        (∀ y ∈ allPivots, y.kind = k0 → penPivots.betterExtreme y c = false) →
        ∃ c' ∈ ys, c'.kind = k0 ∧
          ∀ y ∈ allPivots, y.kind = k0 → penPivots.betterExtreme y c' = false := by
  intro xs
  induction xs with
  | nil =>
    intro prior ys hrep
    simp [penPivots.penRepair] at hrep
  | cons a rest ih =>
    intro prior ys hrep c hc hck hcbest
    unfold penPivots.penRepair at hrep
    dsimp only at hrep
    generalize hprep :
      (if prior.isNone then
        (a :: allPivots).findSome? (fun x =>
          if penPivots.equalExtreme x a && rest.head?.all (edge x ·) then
            (allPivots.find? (edge · x)).map (·, x)
          else none)
      else none) = prepend at hrep
    generalize happ :
      (if rest.head?.isNone then
        (a :: allPivots).findSome? (fun x =>
          if penPivots.equalExtreme x a && prior.all (edge · x) then
            (allPivots.find? (edge x ·)).map (x, ·)
          else none)
      else none) = append at hrep
    cases prepend with
    | some xy =>
      rcases xy with ⟨x, y⟩
      simp only [Option.some.injEq] at hrep
      subst hrep
      rcases List.mem_cons.mp hc with rfl | hc_rest
      · have hprior_none : prior = none := by
          cases prior with | none => rfl | some _ => simp at hprep
        rw [hprior_none] at hprep
        simp only [Option.isNone_none, ↓reduceIte] at hprep
        obtain ⟨z, _, hz⟩ := List.exists_of_findSome?_eq_some hprep
        by_cases hcond : (penPivots.equalExtreme z c && rest.head?.all (edge z ·)) = true
        · simp only [hcond, ↓reduceIte, Option.map_eq_some_iff] at hz
          obtain ⟨u, _, hpair⟩ := hz
          cases hpair
          have heq := (Bool.and_eq_true _ _ |>.mp hcond).1
          have hyk : y.kind = k0 := ((equalExtreme_eq_true_iff y c).mp heq).1.trans hck
          refine ⟨y, by simp, hyk, ?_⟩
          intro w hw hwk
          cases h : penPivots.betterExtreme w y with
          | false => rfl
          | true =>
            exfalso
            have hc1 := betterExtreme_of_equal_right h heq
            have hnb := hcbest w hw hwk
            simp [hc1] at hnb
        · simp [hcond] at hz
      · exact ⟨c, by simp [hc_rest], hck, hcbest⟩
    | none =>
      cases append with
      | some xy =>
        rcases xy with ⟨x, y⟩
        simp only [Option.some.injEq] at hrep
        subst hrep
        have hrest_nil : rest = [] := by
          cases rest with | nil => rfl | cons _ _ => simp at happ
        subst hrest_nil
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc
        simp only [List.head?_nil, Option.isNone_none, ↓reduceIte] at happ
        obtain ⟨z, _, hz⟩ := List.exists_of_findSome?_eq_some happ
        by_cases hcond : (penPivots.equalExtreme z c && prior.all (edge · z)) = true
        · simp only [hcond, ↓reduceIte, Option.map_eq_some_iff] at hz
          obtain ⟨v, _, hpair⟩ := hz
          cases hpair
          have heq := (Bool.and_eq_true _ _ |>.mp hcond).1
          have hxk : x.kind = k0 := ((equalExtreme_eq_true_iff x c).mp heq).1.trans hck
          refine ⟨x, by simp, hxk, ?_⟩
          intro w hw hwk
          cases h : penPivots.betterExtreme w x with
          | false => rfl
          | true =>
            exfalso
            have hc1 := betterExtreme_of_equal_right h heq
            have hnb := hcbest w hw hwk
            simp [hc1] at hnb
        · simp [hcond] at hz
      | none =>
        dsimp only at hrep
        cases hfind : allPivots.find? (fun x =>
            penPivots.preferPivot tie x a && prior.all (edge · x) && rest.head?.all (edge x ·)) with
        | some x =>
          rw [hfind] at hrep
          simp only [Option.some.injEq] at hrep
          subst hrep
          rcases List.mem_cons.mp hc with rfl | hc_rest
          · have hx_cond := List.find?_some hfind
            simp only [Bool.and_eq_true] at hx_cond
            have hpref := hx_cond.1.1
            unfold penPivots.preferPivot at hpref
            rcases Bool.or_eq_true _ _ |>.mp hpref with hbet | heq_tie
            · have hxk : x.kind = k0 := ((betterExtreme_eq_true_iff x c).mp hbet).1.trans hck
              refine ⟨x, by simp, hxk, ?_⟩
              intro w hw hwk
              cases h : penPivots.betterExtreme w x with
              | false => rfl
              | true =>
                exfalso
                have hc1 := betterExtreme_trans h hbet
                have hnb := hcbest w hw hwk
                simp [hc1] at hnb
            · have heq := (Bool.and_eq_true _ _ |>.mp heq_tie).1
              have hxk : x.kind = k0 := ((equalExtreme_eq_true_iff x c).mp heq).1.trans hck
              refine ⟨x, by simp, hxk, ?_⟩
              intro w hw hwk
              cases h : penPivots.betterExtreme w x with
              | false => rfl
              | true =>
                exfalso
                have hc1 := betterExtreme_of_equal_right h heq
                have hnb := hcbest w hw hwk
                simp [hc1] at hnb
          · exact ⟨c, by simp [hc_rest], hck, hcbest⟩
        | none =>
          rw [hfind] at hrep
          dsimp only at hrep
          generalize hins :
            (rest.head?.bind fun b =>
              let interior := allPivots.filter (fun x => a.first < x.first && x.first < b.first)
              interior.findSome? fun x =>
                if edge a x then (interior.find? (fun y => edge x y && edge y b)).map (x, ·)
                else none) = insertions at hrep
          cases insertions with
          | some xy =>
            rcases xy with ⟨x, y⟩
            simp only [Option.some.injEq] at hrep
            subst hrep
            rcases List.mem_cons.mp hc with rfl | hc_rest
            · exact ⟨c, by simp, hck, hcbest⟩
            · exact ⟨c, by simp [hc_rest], hck, hcbest⟩
          | none =>
            simp only [Option.map_eq_some_iff] at hrep
            obtain ⟨rest', hrec, hys⟩ := hrep
            subst hys
            rcases List.mem_cons.mp hc with rfl | hc_rest
            · exact ⟨c, by simp, hck, hcbest⟩
            · obtain ⟨c', hc', hck', hcbest'⟩ := ih (some a) rest' hrec c hc_rest hck hcbest
              exact ⟨c', List.mem_cons_of_mem _ hc', hck', hcbest'⟩

private theorem saturatePivots_preserves_best (tie : PenTiePolicy)
    (edge : LocalFractal P → LocalFractal P → Bool)
    (allPivots : List (LocalFractal P)) (k0 : FractalKind) :
    ∀ (fuel : Nat) (xs : List (LocalFractal P)),
      (∃ c ∈ xs, c.kind = k0 ∧
        ∀ y ∈ allPivots, y.kind = k0 → penPivots.betterExtreme y c = false) →
      ∃ c ∈ penPivots.saturatePivots tie edge allPivots fuel xs, c.kind = k0 ∧
        ∀ y ∈ allPivots, y.kind = k0 → penPivots.betterExtreme y c = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs h
    simpa [penPivots.saturatePivots] using h
  | succ f ih =>
    intro xs h
    simp only [penPivots.saturatePivots]
    cases hrep : penPivots.penRepair tie edge allPivots none xs with
    | none => exact h
    | some ys =>
      obtain ⟨c, hc, hck, hcbest⟩ := h
      exact ih ys (penRepair_preserves_best tie edge allPivots k0 xs none ys hrep c hc hck hcbest)

/-- 回答 #2560 第 4 项（INV-P3 抽象最优形式，不依赖第 1 项 R-5）：
前提仅为 `Chan.Defs.Base.scanLocalFractals bars = f0 :: fs`（不要求无包含）；
结论是 `Chan.Defs.Base.penPivots` 输出链中存在与首分型同性质的分型 `c`，使得扫描表内没有任何
同性质分型按 `Chan.Defs.Base.penPivots.betterExtreme` 严格优于 `c`（允许等值）。
引用主干声明 `Chan.Defs.Base.scanLocalFractals`、`Chan.Defs.Base.penPivots` 与
`Chan.Defs.Base.penPivots.betterExtreme`。 -/
theorem inv_p3_penPivots_has_global_best (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier)
    {f0 : LocalFractal P} {fs : List (LocalFractal P)}
    (hscan : scanLocalFractals bars = f0 :: fs) :
    ∃ c ∈ penPivots r bars tie, c.kind = f0.kind ∧
      ∀ y ∈ scanLocalFractals bars, y.kind = f0.kind →
        penPivots.betterExtreme y c = false := by
  unfold penPivots
  dsimp only
  let S := scanLocalFractals bars
  let edge : LocalFractal P → LocalFractal P → Bool := fun a b => decide (ValidPenPair r bars a b)
  let st0 : List (PenPivotCluster P) := [⟨(f0, []), []⟩]
  have h0 : StackBestInv bars f0.kind [f0] st0 := {
    pol := {
      nonempty := by simp [st0]
      cluster_eq := by
        intro c hc m hm
        simp only [st0, List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        subst hm
        exact equalExtreme_refl _
      alt := List.isChain_singleton _
      bottom_kind := by simp [st0]
    }
    mem_seen := by
      intro c hc m hm
      simp only [st0, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm
      simp
    matches_tail := by
      intro m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm; rfl
    time_ord := by simp [st0, StackTimeOrd]
    has_best := by
      refine ⟨⟨(f0, []), []⟩, by simp [st0], rfl, ?_⟩
      intro y hy _
      simp only [List.mem_singleton] at hy
      subst hy
      exact betterExtreme_irrefl y
  }
  have hbars : ∀ f ∈ [f0] ++ fs, bars[f.center]? = some f.middle := by
    intro f hf
    have hfS : f ∈ scanLocalFractals bars := by simpa [hscan] using hf
    exact (scanLocalFractals_bars_getElem? bars hfS).2.1
  have hpw : ([f0] ++ fs).Pairwise (fun a b => a.first < b.first) := by
    simpa [hscan] using scanLocalFractals_pairwise_first bars
  have hfin := foldl_stepPivots_best_inv r bars f0.kind fs [f0] st0 hbars hpw h0
  have hst_eq : S.foldl (penPivots.stepPivots edge) [] = fs.foldl (penPivots.stepPivots edge) st0 := by
    simp [S, hscan, st0, penPivots.stepPivots]
  rw [show (scanLocalFractals bars).foldl (penPivots.stepPivots edge) [] =
      fs.foldl (penPivots.stepPivots edge) st0 from hst_eq]
  cases hst : fs.foldl (penPivots.stepPivots edge) st0 with
  | nil => exact absurd hst hfin.pol.nonempty
  | cons top rest =>
    rw [hst] at hfin
    obtain ⟨cStar, hcStar_mem, hcStar_k, hcStar_best⟩ := hfin.has_best
    obtain ⟨u, hu_mem, cm, hcm_mem, rfl⟩ :=
      clusterMatchesTail_covers_all (top :: rest) hfin.matches_tail cStar hcStar_mem top rfl top.first (by simp)
    have hcm_eq : penPivots.equalExtreme cm.1 cStar.first.1 = true :=
      hfin.pol.cluster_eq cStar hcStar_mem cm hcm_mem
    have hcm_k : cm.1.kind = f0.kind := ((equalExtreme_eq_true_iff cm.1 cStar.first.1).mp hcm_eq).1.trans hcStar_k
    have hinit_has : ∃ c ∈ (top.first.1 :: top.first.2).reverse, c.kind = f0.kind ∧
        ∀ y ∈ scanLocalFractals bars, y.kind = f0.kind → penPivots.betterExtreme y c = false := by
      refine ⟨cm.1, List.mem_reverse.mpr hu_mem, hcm_k, ?_⟩
      intro y hy hyk
      have hy' : y ∈ [f0] ++ fs := by simpa [hscan] using hy
      have hnb := hcStar_best y hy' hyk
      cases h : penPivots.betterExtreme y cm.1 with
      | false => rfl
      | true =>
        exfalso
        have hc1 := betterExtreme_of_equal_right h hcm_eq
        simp [hc1] at hnb
    simpa only [List.head?_cons, Option.map_some, Option.getD_some] using
      saturatePivots_preserves_best tie edge (scanLocalFractals bars) f0.kind
        (2 * (scanLocalFractals bars).length ^ 2 + 1) (top.first.1 :: top.first.2).reverse hinit_has

/-- 回答 #2560 第 4 项（INV-P3 显式价格极值形式，不依赖第 1 项 R-5）：
前提仅为 `Chan.Defs.Base.scanLocalFractals bars = f0 :: fs`（不要求无包含）；
结论是 `Chan.Defs.Base.penPivots` 输出链中存在与首分型同性质的分型 `c`，首极性为顶时其极值不低于
全历史所有顶分型，首极性为底时其极值不高于全历史所有底分型（允许等值，不保证首个或唯一）。
引用主干声明 `Chan.Defs.Base.scanLocalFractals`、`Chan.Defs.Base.penPivots` 与
`Chan.Defs.Base.LocalFractal.extreme`。 -/
theorem inv_p3_penPivots_has_global_extreme (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier)
    {f0 : LocalFractal P} {fs : List (LocalFractal P)}
    (hscan : scanLocalFractals bars = f0 :: fs) :
    ∃ c ∈ penPivots r bars tie, c.kind = f0.kind ∧
      ∀ y ∈ scanLocalFractals bars, y.kind = f0.kind →
        if f0.kind = .top then y.extreme ≤ c.extreme else c.extreme ≤ y.extreme := by
  obtain ⟨c, hc, hck, hbest⟩ := inv_p3_penPivots_has_global_best r bars tie hscan
  refine ⟨c, hc, hck, ?_⟩
  intro y hy hyk
  have hnb := hbest y hy hyk
  cases hf0 : f0.kind with
  | top =>
    simp only [↓reduceIte]
    by_contra hgt
    have hlt : c.extreme < y.extreme := not_le.mp hgt
    have : penPivots.betterExtreme y c = true := by
      rw [betterExtreme_eq_true_iff]
      exact ⟨hyk.trans hck.symm, by simp [hck, hf0, hlt]⟩
    simp [hnb] at this
  | bottom =>
    simp only [reduceCtorEq, ↓reduceIte]
    by_contra hgt
    have hlt : y.extreme < c.extreme := not_le.mp hgt
    have : penPivots.betterExtreme y c = true := by
      rw [betterExtreme_eq_true_iff]
      exact ⟨hyk.trans hck.symm, by simp [hck, hf0, hlt]⟩
    simp [hnb] at this


end Chan.Proofs.PenInvariantsPolarity
