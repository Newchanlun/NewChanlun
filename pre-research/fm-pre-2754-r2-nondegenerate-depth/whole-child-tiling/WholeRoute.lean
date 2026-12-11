import IntervalDP
namespace R2.Whole
abbrev Entry := Nat × List Nat
/-- 顶点是子界序号。每跳至少跨一个完整子块。 -/
inductive Route (E : Nat → Nat → Bool) (n : Nat) : Nat → List Nat → Prop
| done : Route E n n []
| step {i j tail} : i<j → E i j=true → Route E n j tail → Route E n i (j::tail)

/-- 第一个端点取得最长，但只在余段确实铺满的候选中比较；以后逐跳同样。 -/
inductive Best (E : Nat → Nat → Bool) (n : Nat) : Nat → List Nat → Prop
| done : Best E n n []
| step {i j tail} : i<j → E i j=true → Best E n j tail →
    (∀ t rs, i<t → E i t=true → Route E n t rs → t≤j) → Best E n i (j::tail)

theorem Best.route {E n i js} (b : Best E n i js) : Route E n i js := by
  induction b with
  | done=>exact .done
  | step lt h _ _ ih=>exact .step lt h ih

theorem Route.le {E n i js} (p : Route E n i js) : i≤n := by
  induction p with | done=>rfl | step h _ _ ih=>omega

theorem Route.first {E n i ps} (p : Route E n i ps) (lt : i<n) :
    ∃ j rs, i<j ∧ E i j=true ∧ Route E n j rs := by
  cases p with
  | done=>omega
  | step ij ej r=>exact ⟨_,_,ij,ej,r⟩

theorem Best.unique {E n i xs ys} (hx : Best E n i xs) (hy : Best E n i ys) : xs=ys := by
  induction hx generalizing ys with
  | done=>
    cases hy with
    | done=>rfl
    | step h e t _=>have := t.route.le;omega
  | @step i j tail ij e best large ih=>
    cases hy with
    | done=>have := best.route.le;omega
    | @step _ b rest ib eb bb lb=>
      have h := large _ _ ib eb bb.route
      have h' := lb _ _ ij e best.route
      obtain rfl : b=j := by omega
      rw [ih bb]

/-- 下一片不能并；更远的任一已选子界也同样受 Best.step 的可达判据约束。 -/
theorem Best.noJoin {E n i j k tail} (p : Best E n i (j::k::tail)) : E i k=false := by
  cases p with
  | step h _ right bound=>
    cases right with
    | step jk _ rest _=>
      cases eq : E i k with
      | false=>rfl
      | true=>have := bound _ _ (by omega) eq rest.route;omega

/-- 从终点向左，每个起点最多存一条能到达终点的路；按端点由大到小扫描已解表。 -/
def chart (E : Nat→Nat→Bool) (n : Nat) : Nat → List Entry
| 0=>[(n,[])]
| d+1=>
  let ts:=chart E n d
  let i:=n-(d+1)
  match ts.find? (fun x=>E i x.1) with
  | none=>ts
  | some (j,rest)=>ts++[(i,j::rest)]

private theorem largest {ts : List Entry} (desc : ts.Pairwise (fun a b=>b.1<a.1))
    {p : Entry→Bool} {y z} (f : ts.find? p=some y) (mem : z∈ts) (ok : p z=true) : z.1≤y.1 := by
  induction ts with
  | nil=>simp at f
  | cons a t ih=>
    obtain ⟨ha,ht⟩:=List.pairwise_cons.mp desc
    by_cases pa : p a=true
    · simp [List.find?,pa] at f;subst y
      rcases List.mem_cons.mp mem with rfl|hm
      · rfl
      · exact Nat.le_of_lt (ha _ hm)
    · have ft : t.find? p=some y := by simpa [List.find?,pa] using f
      rcases List.mem_cons.mp mem with rfl|hm
      · contradiction
      · exact ih ht ft hm

structure Invariant (E : Nat→Nat→Bool) (n d : Nat) (ts : List Entry) : Prop where
  sorted : ts.Pairwise (fun a b=>b.1<a.1)
  correct : ∀ s ∈ ts, n-d≤s.1 ∧ Best E n s.1 s.2
  complete : ∀ {i ps}, n-d≤i → Route E n i ps → ∃ ys,(i,ys)∈ts

theorem chart_ok (E : Nat→Nat→Bool) (n d : Nat) (bound : d≤n) :
    Invariant E n d (chart E n d) := by
  induction d with
  | zero=>
    refine ⟨by simp [chart],?_,?_⟩
    · intro s hs;obtain rfl:=List.mem_singleton.mp hs;exact ⟨by simp,.done⟩
    · intro i ps hi p
      have := p.le
      obtain rfl : i=n := by omega
      exact ⟨[],by simp [chart]⟩
  | succ d ih=>
    have inv:=ih (by omega)
    let ts:=chart E n d
    let i:=n-(d+1)
    have lt {x : Entry} (hx : x∈ts) : i<x.1 := by have :=(inv.correct x hx).1; dsimp [i];omega
    have first {ps} (p : Route E n i ps) :
        ∃ j ys,(j,ys)∈ts ∧ E i j=true := by
      obtain ⟨j,rs,ij,ej,r⟩:=p.first (by dsimp [i];omega)
      obtain ⟨xs,h⟩:= inv.complete (by dsimp [i] at ij;omega) r
      exact ⟨_,xs,h,ej⟩
    change Invariant E n (d+1) (match ts.find? (fun x=>E i x.1) with | none=>ts | some (j,rs)=>ts++[(i,j::rs)])
    cases find : ts.find? (fun x=>E i x.1) with
    | none=>
      refine ⟨inv.sorted,fun s hs=>⟨by exact Nat.le_of_lt (lt hs),(inv.correct s hs).2⟩,?_⟩
      intro a ps ha path
      by_cases eq : a=i
      · subst a;obtain ⟨j,rs,mem,edge⟩:=first path
        exact False.elim ((List.find?_eq_none.mp find _ mem) edge)
      · exact inv.complete (by dsimp [i] at eq;omega) path
    | some z=>
      obtain ⟨j,rs⟩:=z
      have mem : (j,rs)∈ts := List.mem_of_find?_eq_some find
      have win : E i j=true:=List.find?_some (p:=fun x : Entry=>E i x.1) find
      have best : Best E n i (j::rs) := by
        refine .step (lt mem) win (inv.correct _ mem).2 ?_
        intro t rest it et path
        obtain ⟨ps,hm⟩:=inv.complete (by dsimp [i] at it;omega) path
        exact largest inv.sorted find hm et
      refine ⟨List.pairwise_append.mpr ⟨inv.sorted,by simp,?_⟩,?_,?_⟩
      · intro x hx y hy;obtain rfl:=List.mem_singleton.mp hy;exact lt hx
      · intro x hx
        rcases List.mem_append.mp hx with old|new
        · exact ⟨Nat.le_of_lt (lt old),(inv.correct _ old).2⟩
        · obtain rfl:=List.mem_singleton.mp new;exact ⟨by rfl,best⟩
      · intro a ps ha path
        by_cases eq : a=i
        · subst a;exact ⟨j::rs,List.mem_append_right _ (by simp)⟩
        · obtain ⟨ys,hm⟩:=inv.complete (by dsimp [i] at eq;omega) path
          exact ⟨ys,List.mem_append_left _ hm⟩

def solve (E : Nat→Nat→Bool) (n : Nat) :=
    ((chart E n n).find? (fun x=>x.1==0)).map Prod.snd

theorem solve_best {E n ps} (h : solve E n=some ps) : Best E n 0 ps := by
  unfold solve at h
  obtain ⟨⟨i,rs⟩,hf,eq⟩:=Option.map_eq_some_iff.mp h
  obtain rfl : i=0 := eq_of_beq (List.find?_some (p:=fun x : Entry=>x.1==0) hf)
  cases eq;exact ((chart_ok E n n (by rfl)).correct _ (List.mem_of_find?_eq_some hf)).2

theorem solve_iff (E n) : (solve E n).isSome=true ↔ ∃ ps,Route E n 0 ps := by
  constructor
  · intro h; obtain ⟨ps,h⟩:=Option.isSome_iff_exists.mp h;exact ⟨ps,(solve_best h).route⟩
  · rintro ⟨ps,p⟩
    obtain ⟨ys,hy⟩:=(chart_ok E n n (by rfl)).complete (by omega) p
    unfold solve
    cases h : (chart E n n).find? (fun x=>x.1==0) with
    | none=>exact False.elim ((List.find?_eq_none.mp h _ hy) (by simp))
    | some u=>rfl

#print axioms solve_best
#print axioms solve_iff
#print axioms Best.unique
#print axioms Best.noJoin
end R2.Whole
