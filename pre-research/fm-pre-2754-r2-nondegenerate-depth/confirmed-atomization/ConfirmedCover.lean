import BookSplit
import ChanLab.Proved.Signal.Certifier
import ChanLab.Proved.Tower.Prefix
import Chan.Proofs.InterfaceLaws
namespace R2.Atomize
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws Chan.Proofs.TrendTypeBasics
open ChanLab.Tower ChanLab.Signal
universe u
variable {P : Type u} [LinearOrder P] {xs : List (Seg P)}

theorem nonempty_of_rank {r : BlockRule.{u}} (seeded : LawSeeded r) {k i j : Nat} {past : List Nat}
    {f : Finished xs} (hf : f.first = i) (he : f.stop = j)
    (hr : (r.rank k xs past i j).isSome = true) : f.centers ≠ [] := by
  obtain ⟨_,seed⟩ := seeded k xs past i j hr
  obtain ⟨d,hd,yes⟩ := List.any_eq_true.mp seed
  have n := List.mem_range.mp hd
  have acc := f.accounted (i+d) (List.mem_range.mpr (by omega)) (by omega) (by omega) yes
  intro empty; simp [empty] at acc

/-- 将已完成账限制在已确认的前缀上；不改枢、来源下标或两端。 -/
def restrictPrefix (f : Finished xs) (n : Nat) (ht : f.stop ≤ n) (hn : n ≤ xs.length) :
    Finished (xs.take n) where
  first := f.first
  stop := f.stop
  bounded := ⟨f.bounded.1,by simp [List.length_take]; omega⟩
  centers := f.centers
  ordered := f.ordered
  inside := by
    intro z hz; obtain ⟨lo,hi,e⟩ := f.inside z hz
    refine ⟨lo,hi,?_⟩
    rw [← e,List.extract_eq_take_drop,List.extract_eq_take_drop]
    apply List.ext_getElem
    · simp [List.length_take,List.length_drop]; omega
    · intro j _ _; simp [List.getElem_take,List.getElem_drop]
  accounted := by
    intro i hi lo h3 hc
    have c : CanSeedCenter (xs.take n) i = CanSeedCenter xs i := by
      unfold CanSeedCenter
      rw [List.getElem?_take_of_lt (by omega : i < n),
        List.getElem?_take_of_lt (by omega : i+1 < n),List.getElem?_take_of_lt (by omega : i+2 < n)]
    exact f.accounted i hi lo h3 (c ▸ hc)

/-- 每个旧行块单列一组真实完成块；组内仅在旧账非末枢 stop 处补切，组尾仍是旧行块尾。 -/
inductive Groups (pol : CenterPolicy) (xs : List (Seg P)) (n : Nat) :
    Nat → List Nat → List (Finished (xs.take n)) → Prop
  | nil (a : Nat) : Groups pol xs n a [] []
  | add {a j : Nat} {js : List Nat} {first rest : List (Finished (xs.take n))} :
    Pieces a j (greedyCenters pol xs a j) first → Groups pol xs n j js rest →
    Groups pol xs n a (j::js) (first++rest)

/-- 读出证明所用的全部子块尾，保留每一个旧块尾。不更改确认行。 -/
def refinedEnds (pol : CenterPolicy) (xs : List (Seg P)) : Nat → List Nat → List Nat
  | _,[] => []
  | a,j::js => ((greedyCenters pol xs a j).dropLast.map Center.stop ++ [j]) ++ refinedEnds pol xs j js

theorem Groups.stops {pol : CenterPolicy} {n a : Nat} {cs : List Nat} {bs : List (Finished (xs.take n))}
    (h : Groups pol xs n a cs bs) : bs.map Finished.stop = refinedEnds pol xs a cs := by
  induction h with
  | nil => rfl
  | add first _ ih => rw [List.map_append,first.2.2,ih,refinedEnds]

theorem Groups.cover {pol : CenterPolicy} {n a : Nat} {cs : List Nat} {bs : List (Finished (xs.take n))}
    (h : Groups pol xs n a cs bs) : Cover a (cs.getLastD a) bs := by
  induction h with
  | nil => rfl
  | add first _ ih => rw [List.getLastD_cons]; exact cover_append first.1 ih

/-- 确认行递归：从实际 winners 取得 rank，再由 LawSeeded 排除空枢账。 -/
theorem groupsWalk (r : BlockRule.{u}) (seeded : LawSeeded r) (pol : CenterPolicy) (k : Nat)
    (xs : List (Seg P)) (n : Nat) (hn : n ≤ xs.length) :
    ∀ (cs past : List Nat) (a : Nat), confirmedWalk r k xs past a = cs →
      (∀ j ∈ cs, j ≤ n) → ∃ bs, Groups pol xs n a cs bs := by
  intro cs; induction cs with
  | nil => intro past a _ _; exact ⟨[],.nil a⟩
  | cons j js ih =>
    intro past a eq bound
    rcases confirmedWalk_cases r k xs past a with empty|⟨t,win,_,step⟩
    · simp [eq] at empty
    rw [eq] at step
    obtain ⟨rfl,tail⟩ := List.cons.inj step
    obtain ⟨sc,hm⟩ := winner_mem r k xs win
    obtain ⟨lt,le,hscore⟩ := mem_ends r k xs hm
    let f := mkFinished pol xs a j ⟨lt,le⟩
    have nz : f.centers ≠ [] := nonempty_of_rank seeded (k:=k) (past:=past) (i:=a) (j:=j) (f:=f) rfl rfl (by simp [hscore])
    let t := restrictPrefix f n (bound j List.mem_cons_self) hn
    obtain ⟨parts,part⟩ := split_book t (show t.centers ≠ [] from nz)
    obtain ⟨rest,rpart⟩ := ih (a::past) j tail.symm (fun z hz => bound z (List.mem_cons_of_mem _ hz))
    exact ⟨parts++rest,.add part rpart⟩

/-- 真正的已确认行，前缀输入上按原账补切，保留所有旧边界；每个新块均为盘整。 -/
theorem row_refinement (r : BlockRule.{u}) (seeded : LawSeeded r) (pol : CenterPolicy)
    (k : Nat) (xs : List (Seg P)) (nonempty : confirmedRow r k xs ≠ []) :
    let cuts := confirmedRow r k xs
    let n := cuts.getLastD 0
    ∃ bs : List (Finished (xs.take n)), Groups pol xs n 0 cuts bs ∧ IsClassifiedChain (xs.take n) bs ∧
      ∀ b ∈ bs, classifyTrend b = some .consolidation := by
  intro cs n
  have geo := confirmedWalk_geometry r k xs [] 0 (Nat.zero_le _)
  change (0::cs).IsChain (· < ·) ∧ (∀ j ∈ 0::cs, j ≤ xs.length) at geo
  have ne : cs ≠ [] := nonempty
  have posLast : n ∈ cs := by
    have h : n = cs.getLast ne := by simp [n,List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast ne]
    exact h ▸ List.getLast_mem ne
  have hn : n ≤ xs.length := geo.2 n (List.mem_cons_of_mem _ posLast)
  have maxed : ∀ j ∈ cs, j ≤ n := by
    intro j hj
    obtain ⟨us,v,hl⟩ : ∃ us v, cs = us ++ [v] := by
      obtain ⟨us,hu⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast ne)
      exact ⟨us,_,hu⟩
    have ev : n = v := by simp [n,hl,List.getLastD_eq_getLast?]
    have pw := geo.1.pairwise
    rw [hl] at pw hj
    have p := (List.pairwise_append.mp (List.pairwise_cons.mp pw).2).2.2
    rcases List.mem_append.mp hj with hm | hm
    · exact le_trans (Nat.le_of_lt (p j hm v (by simp))) ev.ge
    · simp [ev,List.mem_singleton.mp hm]
  obtain ⟨bs,g⟩ := groupsWalk r seeded pol k xs n hn cs [] 0 rfl maxed
  have cov := Groups.cover g
  have gt := ((List.pairwise_cons.mp geo.1.pairwise).1 n posLast)
  have nz : bs ≠ [] := by intro e; rw [e] at cov; change 0 = n at cov; omega
  obtain ⟨h1,h2,h3,h4⟩ := cover_fields cov nz
  refine ⟨bs,g,⟨nz,h1,?_,h3,fun t ht => by rw [h4 t ht]; rfl⟩,h4⟩
  simpa only [List.length_take,Nat.min_eq_left hn] using h2

/-- 直接消去成核律的前提：默认九段的真实第 0 确认行，maxExt/minSeed 均适用。 -/
theorem defaultRow (pol : CenterPolicy) (xs : List (Seg P))
    (ne : confirmedRow (carryNineRule CarryNineParams.default) 0 xs ≠ []) :
    let cuts := confirmedRow (carryNineRule CarryNineParams.default) 0 xs
    let n := cuts.getLastD 0
    ∃ bs : List (Finished (xs.take n)), Groups pol xs n 0 cuts bs ∧ IsClassifiedChain (xs.take n) bs ∧
      ∀ b ∈ bs, classifyTrend b = some .consolidation :=
  row_refinement (carryNineRule CarryNineParams.default) (carryNine_seeded _) pol 0 xs ne

#print axioms split_book
#print axioms nonempty_of_rank
#print axioms defaultRow
end R2.Atomize
