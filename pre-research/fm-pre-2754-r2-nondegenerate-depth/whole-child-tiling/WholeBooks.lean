import WholeRoute
import ChanLab.Proved.Tower.BacktestNoRepaint
import TypedInterval
import ChanLab.Proved.Signal.Certifier
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Proofs.CanonicalTower ChanLab.Signal ChanLab.Tower
open R2.Interval
namespace R2.Whole
variable {P : Type _} [LinearOrder P]
/-- 仅为可重现地挑一本证书；可铺性本身不依赖类型的查询次序。 -/
def kinds : List TrendKind := [.uptrend,.downtrend,.consolidation]
private theorem allKinds (k : TrendKind) : k∈kinds := by cases k <;> simp [kinds]
def free (xs : List (Seg P)) (a b : Nat) := kinds.findSome? (search xs a b)
theorem free_iff (xs : List (Seg P)) (a b : Nat) : (free xs a b).isSome=true ↔
    ∃ (f : Finished xs) (k : TrendKind), f.first=a ∧ f.stop=b ∧ classifyTrend f=some k := by
  simp only [free,List.isSome_findSome?,List.any_eq_true]
  constructor
  · rintro ⟨k,_,hit⟩;obtain ⟨f,ok⟩:=(search_iff xs a b k).1 hit;exact ⟨f,k,ok⟩
  · rintro ⟨f,k,ok⟩;exact ⟨k,allKinds k,(search_iff xs a b k).2 ⟨f,ok⟩⟩

instance layoutDec (xs : List (Seg P)) (b : Nat) (a : Nat) (cs : List (Center P)) :
    Decidable (Layout xs b a cs) := match cs with
  | []=>inferInstanceAs (Decidable (quiet xs a b=true))
  | c::cs =>
    let _ := layoutDec xs b c.stop cs
    inferInstanceAs (Decidable (Inside xs a b c ∧ quiet xs a c.start=true ∧ Layout xs b c.stop cs))

/-- 固定的是子块实际账本拼成的整列；一次检查整父区间，没有先行要求未分类的单个子块有类型。 -/
def prescribed (xs : List (Seg P)) (a b : Nat) (cs : List (Center P)) : Option (Finished xs) :=
  if hb : a<b ∧ b≤xs.length then
    if h : Layout xs b a cs then
      let ok:=(layout_iff xs a b cs).1 h
      let f : Finished xs:=⟨a,b,hb,cs,ok.1,ok.2.1,fun i _ lo hi se=>by simpa [Touch] using ok.2.2 i lo hi se⟩
      if (classifyTrend f).isSome then some f else none
    else none
  else none

theorem prescribed_iff (xs : List (Seg P)) (a b : Nat) (cs : List (Center P)) :
    (prescribed xs a b cs).isSome=true ↔ ∃ (f : Finished xs) (k : TrendKind),
      f.first=a ∧ f.stop=b ∧ f.centers=cs ∧ classifyTrend f=some k := by
  unfold prescribed
  constructor
  · split <;> try {intro bad;contradiction}
    split <;> try {intro bad;contradiction}
    dsimp only
    split
    · rename_i h;intro; obtain ⟨k,h⟩:=Option.isSome_iff_exists.mp h;exact ⟨_,k,rfl,rfl,rfl,h⟩
    · intro h;contradiction
  · rintro ⟨f,k,a',b',c',t⟩
    have ok : a<b ∧ b≤xs.length := by simpa [←a',←b'] using f.bounded
    have lay : Layout xs b a cs := by simpa [←a',←b',←c'] using finishedLayout f
    rw [dite_eq_left ok,dite_eq_left lay]
    have hk := Option.isSome_iff_exists.mpr ⟨k,t⟩
    cases f;subst_vars;simpa using hk

def marks (sub : BlockRule) (k : Nat) (xs : List (Seg P)) := 0::confirmedRow sub k xs
def ownBook (p : CenterPolicy) (xs : List (Seg P)) (ms : List Nat) : List (List (Center P)) :=
    (ms.zip ms.tail).map fun (a,b)=>greedyCenters p xs a b
def oracle {W : Type _} (ms : List Nat) (get : Nat→Nat→Nat→Nat→Option W) (i j : Nat) : Option W := do
  let a ← ms[i]?
  let b ← ms[j]?
  get i j a b
def bookOracle (xs : List (Seg P)) (ms : List Nat) (fixed : Option (List (List (Center P)))) :=
  oracle ms (fun i j a b=> match fixed with
    | none=>free xs a b
    | some zss=>prescribed xs a b ((zss.extract i j).flatten))

def books {W : Type _} (f : Nat→Nat→Option W) : Nat→List Nat→Option (List W)
| _,[]=>some []
| i,j::rest=>do return (←f i j)::(← books f j rest)

theorem books_ready {W : Type _} {f : Nat→Nat→Option W} {n i js}
    (p : Route (fun a b=>(f a b).isSome) n i js) : (books f i js).isSome=true := by
  induction p with
  | done=>rfl
  | step ij e route ih=>
    obtain ⟨w,hw⟩:=Option.isSome_iff_exists.mp e;obtain ⟨a,ha⟩:=Option.isSome_iff_exists.mp ih
    simp [books,hw,ha]

def decompose {W : Type _} (f : Nat→Nat→Option W) (n : Nat) : Option (List Nat × List W) := do
  let path ← solve (fun a b=>(f a b).isSome) n
  return (path,← books f 0 path)

theorem decompose_iff {W : Type _} (f : Nat→Nat→Option W) (n : Nat) :
    (decompose f n).isSome = true ↔ ∃ ps,Route (fun a b=>(f a b).isSome) n 0 ps := by
  rw [←solve_iff];unfold decompose
  cases h : solve (fun a b=>(f a b).isSome) n with
  | none=>rfl
  | some ps=>
    obtain ⟨w,e⟩:=Option.isSome_iff_exists.mp (books_ready (solve_best h).route);simp [e]

#print axioms free_iff
#print axioms prescribed_iff
#print axioms decompose_iff
end R2.Whole
