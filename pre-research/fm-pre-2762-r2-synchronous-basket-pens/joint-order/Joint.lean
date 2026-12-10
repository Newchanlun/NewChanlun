import Chan.Defs.Base.Pen
import Chan.Proofs.SymmetryBasics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Cast.Order

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path Chan.Proofs.SymmetryBasics
namespace R2.XsecJoint

def pt (x : ℚ) : Bar ℚ := ⟨x,x,le_rfl⟩
def a : List ℚ := (List.range 21).map fun (t : Nat) => 100 + (t:ℚ)
def a' : List ℚ := (List.range 21).map fun (t : Nat) => 100 + 100*(t:ℚ)
def b : List ℚ := [0,10,20,30,40,50,40,30,20,10,0,10,20,30,40,50,40,30,20,10,0]
def indexPts (w₁ w₂ : ℚ) := List.zipWith fun (x y : ℚ) => w₁*x+w₂*y
def penShape (r : PenRule) (pol : InitIncludePolicy) (xs : List ℚ) :=
  (parsePens r (klineNormalize pol (xs.map pt))).map fun p => (p.dir,p.source)
def expected : List (Dir × Span) := [(.down,⟨5,10,by decide⟩),(.up,⟨10,15,by decide⟩)]
def expand (pivot x : ℚ) := if pivot ≤ x then pivot+100*(x-pivot) else x
def stretch (pivot : ℚ) : OrderEmb ℚ ℚ :=
  OrderEmb.strict (expand pivot) (by intro x y h; unfold expand; split_ifs <;> linarith)
theorem originalJoint : SameOrderType ((a++b).map pt) ((a'++b).map pt) := by
  have eqn : ((a++b).map pt).map (mapBarEmb (stretch 100)) = (a'++b).map pt := by decide +kernel
  rw [←eqn]; exact sameOrderType_map_emb _ _
theorem literalReadout :
    a.length=21 ∧ a'.length=21 ∧ b.length=21 ∧
    penShape newPenRule ⟨.up⟩ (indexPts 1 1 a b)=expected ∧
    penShape newPenRule ⟨.up⟩ (indexPts 1 1 a' b)=[] := by decide +kernel

def rk (m : Fin 6) (n : Fin 5) (d : Bool) : PenRule := ⟨m.val,n.val,d⟩
def policy (v : Bool) : InitIncludePolicy := ⟨if v then .down else .up⟩
theorem grid : ∀ (m : Fin 6) (n : Fin 5) (d v : Bool),
    penShape (rk m n d) (policy v) (indexPts 1 1 a b)=expected ∧
    penShape (rk m n d) (policy v) (indexPts 1 1 a' b)=[] := by decide +kernel
theorem ruleFamily (r : PenRule) (hr : r.minMergedSpan≤5 ∧ r.minRawSpan≤4) (pol : InitIncludePolicy) :
    penShape r pol (indexPts 1 1 a b)=expected ∧ penShape r pol (indexPts 1 1 a' b)=[] := by
  rcases r with ⟨m,n,d⟩
  rcases pol with ⟨v⟩
  cases v
  · exact grid ⟨m,Nat.lt_succ_of_le hr.1⟩ ⟨n,Nat.lt_succ_of_le hr.2⟩ d false
  · exact grid ⟨m,Nat.lt_succ_of_le hr.1⟩ ⟨n,Nat.lt_succ_of_le hr.2⟩ d true
/-- 较小权重配上方的单调股，较大权重配下方的折返股；函数接收的股票顺序仍按原标签。 -/
def H (w s : ℚ) : List ℚ := (List.range 21).map fun (t : Nat) => (99+s*(t:ℚ))/w
def L (w : ℚ) : List ℚ := b.map fun x => (x+1)/w
def StocksOK (xs : List ℚ) := xs.length=21 ∧ ∀ x ∈ xs, 0 < x
theorem bBounds : ∀ x ∈ b, 0 ≤ x ∧ x ≤ 50 := by
  have hn : b.all (fun x => 0 ≤ x && x ≤ 50)=true := by decide +kernel
  simpa using hn
theorem goodH {w s : ℚ} (hw : 0<w) (hs : 0≤s) : StocksOK (H w s) := by
  refine ⟨by simp [H],?_⟩
  intro x hx
  obtain ⟨t,_,rfl⟩:=List.mem_map.mp hx
  exact div_pos (add_pos_of_pos_of_nonneg (by decide) (mul_nonneg hs (Nat.cast_nonneg _))) hw
theorem goodL {w : ℚ} (hw : 0<w) : StocksOK (L w) := by
  refine ⟨by rfl,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
  have := (bBounds y hy).1
  positivity
theorem moveHigh {w : ℚ} (hw : 0<w) : (H w 1).map (expand (99/w)) = H w 100 := by
  simp only [H,List.map_map]
  apply List.map_congr_left; intro t _
  simp only [Function.comp_apply,one_mul,expand]
  rw [ite_eq_left ((div_le_div_iff_of_pos_right hw).2 (le_add_of_nonneg_right (Nat.cast_nonneg _)))]
  ring
theorem keepLow {u v : ℚ} (hu : 0<u) (huv : u≤v) : (L v).map (expand (99/u)) = L v := by
  have hv : 0<v:=hu.trans_le huv
  simp only [L,List.map_map]
  apply List.map_congr_left; intro x hx
  simp only [Function.comp_apply,expand]
  apply ite_eq_right
  have h : x+1<99 := by linarith [(bBounds x hx).2]
  exact not_le_of_gt (lt_of_lt_of_le ((div_lt_div_iff_of_pos_right hv).2 h)
    (div_le_div_of_nonneg_left (by decide) hu huv))
theorem mapPoints (p : ℚ) {xs ys : List ℚ} (he : xs.map (expand p)=ys) :
    SameOrderType (xs.map pt) (ys.map pt) := by
  subst ys
  have he : mapBarEmb (stretch p) ∘ pt = pt ∘ expand p := by funext x; rfl
  simpa only [List.map_map,he] using sameOrderType_map_emb (stretch p) (xs.map pt)
theorem joint (u v : ℚ) (hu : 0<u) (huv : u≤v) :
    SameOrderType ((H u 1++L v).map pt) ((H u 100++L v).map pt) ∧
    SameOrderType ((L v++H u 1).map pt) ((L v++H u 100).map pt) := by
  constructor <;> apply mapPoints (99/u) <;> simp only [List.map_append,moveHigh hu,keepLow hu huv]
def slope (s : ℚ) := (List.range 21).map fun (t : Nat) => 100+s*(t:ℚ)
theorem resummed {u v : ℚ} (hu : 0<u) (hv : 0<v) (s : ℚ) :
    indexPts u v (H u s) (L v) = indexPts 1 1 (slope s) b := by
  unfold indexPts H L slope
  rw [List.zipWith_map,List.zipWith_map_left]
  congr 1
  funext t x
  field_simp
  ring
theorem indexSwap (u v : ℚ) (xs ys : List ℚ) :
    indexPts u v xs ys = indexPts v u ys xs := by
  unfold indexPts
  rw [List.zipWith_comm]
  congr 1
  funext y x
  apply add_comm
theorem slopeOne : slope 1 = a := by decide +kernel
theorem slope100 : slope 100 = a' := rfl
/-- 每个固定正有理权重对有四张严格正价格表；两世界的权重与股票标签固定。 -/
theorem weightedWitness (u v : ℚ) (hu : 0<u) (hv : 0<v) :
   ∃ A B A' B' : List ℚ, StocksOK A ∧ StocksOK B ∧ StocksOK A' ∧ StocksOK B' ∧
     SameOrderType ((A++B).map pt) ((A'++B').map pt) ∧
     indexPts u v A B=indexPts 1 1 a b ∧ indexPts u v A' B'=indexPts 1 1 a' b := by
  by_cases h : u≤v
  · refine ⟨H u 1,L v,H u 100,L v,goodH hu (by decide),goodL hv,goodH hu (by decide),
       goodL hv,(joint _ _ hu h).1,?_,?_⟩
    · rw [resummed hu hv,slopeOne]
    · rw [resummed hu hv,slope100]
  · have hvu := le_of_not_ge h
    refine ⟨L u,H v 1,L u,H v 100,goodL hu,goodH hv (by decide),goodL hu,
       goodH hv (by decide),(joint _ _ hv hvu).2,?_,?_⟩
    · rw [indexSwap u v,resummed hv hu,slopeOne]
    · rw [indexSwap u v,resummed hv hu,slope100]
/-- 即使只要求在严格正价、恰 21 点上正确，带股别和时间标签的联合序型也不够。 -/
theorem noIndexPenAggregator (r : PenRule) (hr : r.minMergedSpan≤5 ∧ r.minRawSpan≤4)
    (pol : InitIncludePolicy) (u v : ℚ) (hu : 0<u) (hv : 0<v) :
    ¬ ∃ G : List ℚ × List ℚ → List (Dir × Span),
      (∀ A B A' B', A.length=A'.length → B.length=B'.length →
        SameOrderType ((A++B).map pt) ((A'++B').map pt) → G (A,B)=G (A',B')) ∧
      ∀ A B, StocksOK A → StocksOK B → G (A,B)=penShape r pol (indexPts u v A B) := by
  rintro ⟨G,hinv,hcalc⟩
  obtain ⟨A,B,A',B',ha,hb,ha',hb',hjoint,hx,hy⟩ := weightedWitness u v hu hv
  have eqn := hinv A B A' B' (ha.1.trans ha'.1.symm) (hb.1.trans hb'.1.symm) hjoint
  rw [hcalc _ _ ha hb,hcalc _ _ ha' hb',hx,hy,(ruleFamily r hr pol).1,(ruleFamily r hr pol).2] at eqn
  contradiction
/-- 原稿 X2.1 的量词与等式方向。 -/
theorem no_index_pen_aggregator (r : PenRule) (hr : r.minMergedSpan ≤ 5 ∧ r.minRawSpan ≤ 4)
    (pol : InitIncludePolicy) (u v : ℚ) (hp : 0 < u ∧ 0 < v) :
    ¬ ∃ G : List ℚ × List ℚ → List (Dir × Span),
        (∀ A B A' B', A.length = A'.length → B.length = B'.length →
            SameOrderType ((A ++ B).map pt) ((A' ++ B').map pt) → G (A,B) = G (A',B')) ∧
        ∀ A B, A.length = B.length → penShape r pol (indexPts u v A B) = G (A,B) := by
  rintro ⟨G,hi,hg⟩
  exact noIndexPenAggregator r hr pol u v hp.1 hp.2
    ⟨G,hi,fun A B ha hb => (hg A B (ha.1.trans hb.1.symm)).symm⟩
theorem literalExtrema :
    ((parsePens newPenRule (klineNormalize ⟨.up⟩ ((indexPts 1 1 a b).map pt))).map
      (fun p => (p.start.pivot.extreme,p.stop.pivot.extreme))) = [(155,110),(110,165)] := by decide +kernel
#print axioms no_index_pen_aggregator
#print axioms literalExtrema
#print axioms literalReadout
#print axioms originalJoint
#print axioms ruleFamily
#print axioms weightedWitness
#print axioms noIndexPenAggregator
end R2.XsecJoint
