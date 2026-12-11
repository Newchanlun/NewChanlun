import ChanLab.Proved.Tower.RuleComparison
import Chan.Proofs.CenterBasics
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.CanonicalTowerExistence

namespace Residual
open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws Chan.Proofs.CenterBasics ChanLab.Tower
abbrev rule := carryNineRule CarryNineParams.default
variable {P : Type} [LinearOrder P]

/-- 原生粗化的可见字段；成员身份另由 [i,j) 唯一枚举。 -/
structure Body (P : Type) [LinearOrder P] where
  dir : Dir
  band : Bar P
  span : Span
  entry : P
  exit : P
  deriving DecidableEq

def view (v : Seg P) : Body P := ⟨v.dir,v.range,v.source,v.entry,v.exit⟩
def add (b : Body P) (v : Seg P) : Body P :=
  {b with band := hullInterval b.band [v.range], span := b.span.join v.source, exit := v.exit}
def grow (o : Option (Body P)) (v : Seg P) := some ((o.map (add · v)).getD (view v))
def bodyOf (xs : List (Seg P)) := xs.foldl grow none

theorem body_snoc (xs : List (Seg P)) (v : Seg P) :
    bodyOf (xs++[v]) = grow (bodyOf xs) v := by simp [bodyOf,List.foldl_append]

private theorem fold_fields (b : Body P) (tail : List (Seg P)) :
    tail.foldl grow (some b) = some
      ⟨b.dir,hullInterval b.band (tail.map Seg.range),
       tail.foldl (fun s a => s.join a.source) b.span,b.entry,(tail.map Seg.exit).getLastD b.exit⟩ := by
  induction tail generalizing b with
  | nil => rfl
  | cons a rest ih =>
    change rest.foldl grow (some (add b a)) = _
    rw [ih]
    cases rest <;> rfl

theorem body_native {xs : List (Seg P)} {i j : Nat} (hij : i < j) (hle : j ≤ xs.length) :
    bodyOf (xs.extract i j) = (BlockRule.coarsen xs i j .firstSegment).map view := by
  unfold BlockRule.coarsen
  simp only [hij,hle,and_self,↓reduceIte]
  cases hx : xs.extract i j with
  | nil => rfl
  | cons a rest =>
    change rest.foldl grow (some (view a)) = _
    rw [fold_fields]
    cases rest with
    | nil => rfl
    | cons b tail =>
      simp [view,CoarseDirPolicy.dirOf,List.getLastD]
      exact List.getLast_map (f := Seg.exit) (l := b :: tail) (by simp)

def core3 (a b c : Bar P) : Option (Bar P) :=
  let lo := max (max a.lo b.lo) c.lo
  let hi := min (min a.hi b.hi) c.hi
  if h : lo ≤ hi then some ⟨lo,hi,h⟩ else none

inductive Phase (P : Type) [LinearOrder P] where
  | seek (s : Nat) (last : List (Bar P))
  | live (s : Nat) (core : Bar P)
  deriving DecidableEq

structure State (P : Type) [LinearOrder P] where
  i : Nat
  j : Nat
  agg : Option (Body P)
  phase : Phase P
  deriving DecidableEq

structure Event (P : Type) [LinearOrder P] where
  i : Nat
  j : Nat
  body : Body P
  deriving DecidableEq

def fresh (j : Nat) : State P := ⟨j,j,none,.seek j []⟩
def seekStep (s : Nat) (buf : List (Bar P)) (r : Bar P) : Phase P :=
  match buf with
  | a::b::_ => match core3 a b r with
    | some c => .live s c
    | none => .seek (s+1) [b,r]
  | _ => .seek s (buf++[r])

/-- 外层 none 是越域退出；内层 none 才是本片无新增。输入必须是已发布的子片。 -/
def push (st : State P) (v : Seg P) : Option (State P × Option (Event P)) :=
  let j := st.j + 1
  let b := (st.agg.map (add · v)).getD (view v)
  let wait := fun ph => some (⟨st.i,j,some b,ph⟩,none)
  match st.phase with
  | .seek s buf => wait (seekStep s buf v.range)
  | .live s c =>
    if ¬ overlaps c v.range then none
    else if j = s+9 then some (fresh j,some ⟨st.i,j,b⟩)
    else wait (.live s c)

/-- 对账字段，供证明使用；行情实现不保存 pre、rem 或 Center.cover。 -/
def PhaseOK (xs : List (Seg P)) (i : Nat) : Phase P → Prop
  | .seek s buf => firstSeedFrom xs i = none ∧ i ≤ s ∧
    ∃ pre rem, xs = pre ++ rem ∧ pre.length = s ∧ rem.length ≤ 2 ∧ (i = s ∨ rem.length = 2) ∧ rem.map Seg.range = buf
  | .live s c => firstSeedFrom xs i = some s ∧ xs.length < s+9 ∧
    ∃ z, Center.window? xs s xs.length = some z ∧ z.core = c

def OK (xs : List (Seg P)) (st : State P) : Prop :=
  st.j = xs.length ∧ st.i ≤ st.j ∧ st.agg = bodyOf (xs.drop st.i) ∧ PhaseOK xs st.i st.phase

private theorem miss_of_none {xs : List (Seg P)} {i s : Nat} (h : firstSeedFrom xs i = none)
    (hi : i ≤ s) : (Center.window? xs s (s+3)).isSome = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp yes
  have hl := (window?_le_len hz).2
  have : s ∈ (List.range (xs.length-i)).map (i+·) :=
    List.mem_map.mpr ⟨s-i,List.mem_range.mpr (by omega),by omega⟩
  exact List.find?_eq_none.mp h s this yes

/-- 扫描中只可能增加刚齐的那个首核。 -/
private theorem new_seed {xs : List (Seg P)} {i u : Nat} {v : Seg P}
    (old : firstSeedFrom xs i = none) (hn : firstSeedFrom (xs++[v]) i = some u) :
    i ≤ u ∧ u+3 = xs.length+1 ∧ (Center.window? (xs++[v]) u (u+3)).isSome = true := by
  obtain ⟨low,win,_⟩ := firstSeedFrom_info hn
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp win
  have le := (window?_le_len hz).2
  have nle : ¬ u+3 ≤ xs.length := by
    intro h
    rw [window?_prefix (List.prefix_append xs [v]) h,miss_of_none old low] at win
    contradiction
  simp only [List.length_append,List.length_singleton] at le
  exact ⟨low,by omega,win⟩

private theorem win3 (pre : List (Seg P)) (a b c : Seg P) :
    (Center.window? (pre++[a,b,c]) pre.length (pre.length+3)).map Center.core =
      core3 a.range b.range c.range := by
  unfold Center.window? core3
  simp [List.extract, Center.seedBounds, Center.core]

private theorem prefix_seed_none (xs : List (Seg P)) : firstSeedFrom xs xs.length = none := by
  simp [firstSeedFrom]

theorem fresh_ok (xs : List (Seg P)) : OK xs (fresh xs.length) :=
  ⟨rfl,le_rfl,by simp [fresh,bodyOf],prefix_seed_none xs,le_rfl,xs,[],by simp,rfl,by simp,Or.inl rfl,rfl⟩

private theorem nil_walk {xs : List (Seg P)} {i : Nat} (past : List Nat)
    (hn : firstSeedFrom xs i = none) : confirmedWalk rule 0 xs past i = [] := by
  have he : rule.ends 0 xs past i = [] := by
    apply ends_nil_of_rank_none
    intro j
    have hd : carrySeed? CarryNineParams.default xs (carryStart CarryNineParams.default i) = none := by
      simpa only [carrySeed?_default] using hn
    simp [rule,carryNineRule,carryScore,carryClass,hd] 
  rw [confirmedWalk]
  simp [winners,he]

theorem quiet {xs : List (Seg P)} {i : Nat} {ph : Phase P} (h : PhaseOK xs i ph) (past : List Nat) :
    confirmedWalk rule 0 xs past i = [] := by
  cases ph with
  | seek s buf => exact nil_walk past h.1
  | live s c =>
    obtain ⟨hs,hlt,z,hw,_⟩ := h
    have hx := extRun_eq_window_break hw (by simp)
    have hb := (window?_le_len hw).1
    have hn : winners rule 0 xs past i = [] :=
      carry_winners_nil_of_unbroken_lt9 hs (by omega) (by omega)
    rw [confirmedWalk]
    simp [hn]

theorem cap_walk {xs : List (Seg P)} {i s : Nat} (past : List Nat)
    (hs : firstSeedFrom xs i = some s) (hw : (Center.window? xs s (s+9)).isSome = true) :
    confirmedWalk rule 0 xs past i = (s+9) :: confirmedWalk rule 0 xs (i::past) (s+9) := by
  have hc : rule.confirmed 0 xs past i (s+9) = true := carry_cap9_confirmed hs hw
  have hn : winners rule 0 xs past i = [s+9] := carry_winner_of_window9 hs hw
  rw [confirmedWalk]
  split
  · rename_i j hj
    rw [hn] at hj
    simp only [List.cons.injEq,and_true] at hj
    subst j
    simp [hc]
  · rename_i h
    exact (h _ hn).elim

private theorem seek_snoc {xs : List (Seg P)} {i s : Nat} {buf : List (Bar P)}
    (h : PhaseOK xs i (.seek s buf)) (v : Seg P) :
    PhaseOK (xs++[v]) i (seekStep s buf v.range) := by
  obtain ⟨old,hi,pre,rem,rfl,rfl,hlen,ready,rfl⟩ := h
  have short (h : rem.length < 2) : firstSeedFrom ((pre++rem)++[v]) i = none := by
    cases he : firstSeedFrom ((pre++rem)++[v]) i with
    | none => rfl
    | some u =>
      obtain ⟨hl,heq,_⟩ := new_seed old he
      simp only [List.length_append] at heq
      omega
  cases rem with
  | nil =>
    exact ⟨short (by simp),hi,pre,[v],by simp,rfl,by simp,Or.inl (by simpa using ready),rfl⟩
  | cons a rem =>
    cases rem with
    | nil =>
      exact ⟨short (by simp),hi,pre,[a,v],by simp,rfl,by simp,Or.inr rfl,rfl⟩
    | cons b rem =>
      cases rem with
      | cons _ _ => simp at hlen
      | nil =>
        let ys := (pre++[a,b])++[v]
        have hext : ys = pre++[a,b,v] := by simp [ys]
        have hy : ys.length = pre.length+3 := by simp [hext]
        have tri : (Center.window? ys pre.length (pre.length+3)).map Center.core =
            core3 a.range b.range v.range := hext ▸ win3 pre a b v
        have unique {u} (hs : firstSeedFrom ys i = some u) : u = pre.length := by
          have hh := (new_seed old hs).2.1
          simp only [List.length_append,List.length_cons,List.length_nil] at hh
          omega
        change PhaseOK ys i (seekStep pre.length [a.range,b.range] v.range)
        cases ht : core3 a.range b.range v.range with
        | none =>
          have non : firstSeedFrom ys i = none := by
            cases hh : firstSeedFrom ys i with
            | none => rfl
            | some u =>
              have eu := unique hh
              have yes := (firstSeedFrom_info hh).2.1
              obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp yes
              rw [eu] at hz
              rw [ht,hz] at tri
              contradiction
          simp only [seekStep,ht]
          exact ⟨non,by omega,pre++[a],[b,v],by simp [hext],by simp,by simp,Or.inr rfl,rfl⟩
        | some c =>
          rw [ht] at tri
          obtain ⟨z,hz,hc⟩ := Option.map_eq_some_iff.mp tri
          have someSeed : firstSeedFrom ys i = some pre.length := by
            cases hh : firstSeedFrom ys i with
            | none =>
              have no := miss_of_none hh hi
              rw [hz] at no
              contradiction
            | some u => rw [unique hh]
          simp only [seekStep,ht]
          exact ⟨someSeed,by omega,z,hy.symm ▸ hz,hc⟩

/-- 发布后不持有旧的已发流。证明里所用的 past 可任取，且结论在一切延长中保留。 -/
def Link (xs : List (Seg P)) (i j : Nat) : Option (Event P) → Prop
  | none => i = j
  | some ev => ev.i = i ∧ ev.j = j ∧
    (BlockRule.coarsen xs i j .firstSegment).map view = some ev.body ∧
    ∀ ys, xs <+: ys → ∀ past, confirmedWalk rule 0 ys past i =
      j :: confirmedWalk rule 0 ys (i::past) j

theorem push_exact {xs : List (Seg P)} {st st' : State P} {ev : Option (Event P)}
    (h : OK xs st) (v : Seg P) (hit : push st v = some (st',ev)) :
    OK (xs++[v]) st' ∧ Link (xs++[v]) st.i st'.i ev := by
  obtain ⟨i,j,agg,ph⟩ := st
  obtain ⟨rfl,hi,ha,hp⟩ := h
  let ys := xs++[v]
  have hy : ys.length = xs.length+1 := by simp [ys]
  have hpre : xs <+: ys := List.prefix_append _ _
  let b := (agg.map (add · v)).getD (view v)
  change i ≤ xs.length at hi
  change agg = bodyOf (xs.drop i) at ha
  have hb : some b = bodyOf (ys.drop i) := by
    rw [show ys.drop i = xs.drop i ++ [v] from List.drop_append_of_le_length hi,body_snoc]
    simp [b,grow,ha]
  have waitOK (ph' : Phase P) (vph : PhaseOK ys i ph') :
      OK ys (⟨i,xs.length+1,some b,ph'⟩ : State P) := ⟨hy.symm,by dsimp;omega,hb,vph⟩
  cases ph with
  | seek s buf =>
    obtain ⟨rfl,rfl⟩ := Option.some.inj hit
    exact ⟨waitOK _ (seek_snoc hp v),rfl⟩
  | live s c =>
    obtain ⟨hs,hlt,z,hw,hc⟩ := hp
    have oldwin : Center.window? ys s xs.length = some z := (window?_prefix hpre le_rfl).trans hw
    have hseg : ys[xs.length]? = some v := by simp [ys]
    have seed := firstSeedFrom_prefix hpre hs
    by_cases touch : overlaps c v.range
    · have growWin := (window?_succ_isSome_iff oldwin hseg).mpr (by
        simpa only [Center.extendsWith,hc] using touch)
      obtain ⟨z',hz'⟩ := Option.isSome_iff_exists.mp growWin
      have cc := (window?_succ_core oldwin hz').trans hc
      by_cases cap : xs.length+1=s+9
      · simp only [push,touch,not_true_eq_false,↓reduceIte,cap,Option.some.injEq,
          Prod.mk.injEq] at hit
        obtain ⟨rfl,rfl⟩ := hit
        have hycap := hy.trans cap
        refine ⟨hycap ▸ fresh_ok ys,rfl,rfl,?_,?_⟩
        · change (BlockRule.coarsen ys i (s+9) .firstSegment).map view = some b
          rw [← hycap,← body_native (by omega) le_rfl]
          rw [List.extract_eq_take_drop, List.take_of_length_le (by simp)]
          exact hb.symm
        · intro more hm past
          exact cap_walk past (firstSeedFrom_prefix hm seed) (by
            rw [window?_prefix hm (le_of_eq hycap.symm),←cap]
            exact Option.isSome_iff_exists.mpr ⟨z',hz'⟩)
      · simp only [push,touch,not_true_eq_false,↓reduceIte,cap,Option.some.injEq,Prod.mk.injEq] at hit
        obtain ⟨rfl,rfl⟩ := hit
        exact ⟨waitOK _ ⟨seed,by omega,z',hy ▸ hz',cc⟩,rfl⟩
    · simp [push,touch] at hit

/-- 批量接口仅用于串接定理与复算；交易时逐片调用 push。保留每一片上的空位。 -/
def run (st : State P) : List (Seg P) → Option (State P × List (Option (Event P)))
  | [] => some (st,[])
  | v :: vs => do
    let (st', e) ← push st v
    let (last, es) ← run st' vs
    return (last,e :: es)

def eventAt (xs : List (Seg P)) (ij : Nat × Nat) : Option (Event P) :=
  (BlockRule.coarsen xs ij.1 ij.2 .firstSegment).map fun v => ⟨ij.1,ij.2,view v⟩

/-- 独立的全前缀读数：原生确认行，加原生相邻切点粗化。 -/
def readFrom (xs : List (Seg P)) (past : List Nat) (i : Nat) :=
  (rowBlockPairs i (confirmedWalk rule 0 xs past i)).mapM (eventAt xs)

theorem run_exact {xs vs : List (Seg P)} {st last : State P} {rows : List (Option (Event P))}
    (h : OK xs st) (hr : run st vs = some (last,rows)) :
    OK (xs++vs) last ∧ ∀ past, readFrom (xs++vs) past st.i = some (rows.filterMap id) := by
  induction vs generalizing xs st rows with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Option.some.inj hr
    simp only [List.append_nil]
    exact ⟨h,fun past => by simp [readFrom,quiet h.2.2.2 past,rowBlockPairs]⟩
  | cons v vs ih =>
    cases ht : push st v with
    | none => simp [run,ht] at hr
    | some pair =>
      obtain ⟨next,e⟩ := pair
      cases hs : run next vs with
      | none => simp [run,ht,hs] at hr
      | some pair =>
        obtain ⟨fin,out⟩ := pair
        simp [run,ht,hs] at hr
        obtain ⟨rfl,rfl⟩ := hr
        obtain ⟨hok,link⟩ := push_exact h v ht
        obtain ⟨hl,tailRead⟩ := ih hok hs
        rw [show xs ++ v :: vs = (xs ++ [v]) ++ vs by simp]
        refine ⟨hl,fun past => ?_⟩
        cases e with
        | none =>
          change st.i = next.i at link
          simpa [link] using tailRead past
        | some e =>
          obtain ⟨ei,ej,body,stable⟩ := link
          have hj : next.i ≤ (xs++[v]).length := hok.1 ▸ hok.2.1
          have hp := List.prefix_append (xs++[v]) vs
          have first : eventAt ((xs++[v])++vs) (st.i,next.i) = some e := by
            unfold eventAt
            simp only [coarsen_prefix hp hj]
            cases hco : BlockRule.coarsen (xs++[v]) st.i next.i .firstSegment with
            | none => simp [hco] at body
            | some seg =>
              simp only [hco,Option.map_some,Option.some.injEq] at body
              cases e; simp_all
          change (rowBlockPairs _ (confirmedWalk _ _ _ _ _)).mapM _ = _
          rw [stable _ hp past]
          simp only [rowBlockPairs,List.mapM_cons,first]
          change (readFrom _ (st.i :: past) next.i).bind _ = _
          rw [tailRead]
          rfl

/-- 从整条已发子片流的起点开始，读数就是 confirmedRow 的相邻切点及其原生粗化。 -/
theorem from_zero {xs : List (Seg P)} {last : State P} {rows : List (Option (Event P))}
    (h : run (fresh 0) xs = some (last,rows)) :
    (rowBlockPairs 0 (confirmedRow rule 0 xs)).mapM (eventAt xs) = some (rows.filterMap id) := by
  simpa [readFrom,confirmedRow,fresh] using (run_exact (fresh_ok ([] : List (Seg P))) h).2 []

theorem common_future {xs ys vs : List (Seg P)} {st last : State P}
    {rows : List (Option (Event P))} (hx : OK xs st) (hy : OK ys st)
    (h : run st vs = some (last,rows)) (a b : List Nat) :
    readFrom (xs++vs) a st.i = readFrom (ys++vs) b st.i :=
  ((run_exact hx h).2 a).trans ((run_exact hy h).2 b).symm

private theorem pairs_zip (i : Nat) (cs : List Nat) :
    rowBlockPairs i cs = (i :: cs).zip cs := by
  induction cs generalizing i with
  | nil => rfl
  | cons j js ih => simp [rowBlockPairs,ih]

def tagged (ij : Nat × Nat) (v : Seg P) : Event P := ⟨ij.1,ij.2,view v⟩

private theorem tag_blocks {xs : List (Seg P)} (pairs : List (Nat × Nat)) {bs : List (Seg P)}
    (h : pairs.mapM (fun ij => BlockRule.coarsen xs ij.1 ij.2 .firstSegment) = some bs) :
    pairs.mapM (eventAt xs) = some (pairs.zipWith tagged bs) := by
  induction pairs generalizing bs with
  | nil => simp
  | cons ij rest ih =>
    cases hc : BlockRule.coarsen xs ij.1 ij.2 .firstSegment with
    | none => simp [hc] at h
    | some v =>
      cases ht : rest.mapM (fun ij => BlockRule.coarsen xs ij.1 ij.2 .firstSegment) with
      | none => simp [hc,ht] at h
      | some vs =>
        simp [hc,ht] at h
        subst bs
        simp [eventAt,hc,ih ht,tagged]

/-- 非空原生切点行上，发行逐块等于 Stage.bottom.ascend 实际返回的段，而不止切点数相同。 -/
theorem ascend_exact (base : AltSeq P) {last : State P} {rows : List (Option (Event P))}
    {j : Nat} {js : List Nat} (hc : confirmedRow rule 0 base.items = j :: js)
    (h : run (fresh 0) base.items = some (last,rows)) :
    ∃ bs, (Stage.bottom base).ascend .firstSegment (0 :: j :: js) =
      some (0 :: j :: js, ⟨bs,0 :: j :: js⟩) ∧
      rows.filterMap id = ((0 :: j :: js).zip (j :: js)).zipWith tagged bs := by
  have geo := confirmedWalk_geometry rule 0 base.items [] 0 (Nat.zero_le _)
  change confirmedWalk rule 0 base.items [] 0 = _ at hc
  rw [hc] at geo
  obtain ⟨bs,hb,asc,_,_⟩ := ascend_chain .firstSegment (good_bottom base) geo.1 geo.2
  rw [bottom_map_raw base geo.2] at asc
  refine ⟨bs,asc,?_⟩
  have eq := from_zero h
  rw [confirmedRow,hc,pairs_zip] at eq
  exact Option.some.inj (eq.symm.trans (tag_blocks _ hb))

end Residual
