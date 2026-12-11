import Dynamic.Policy
import ChanLab.Proved.Fin.StockVoices

namespace Dynamic.Example
open ChanLab.Fin.FiniteCallMarket ChanLab.Fin.CallReplication ChanLab.Fin.NamedOption
open ChanLab.Fin.StockVoices
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- 甲、乙此前各已按 1000 元取得 100 股；信用余额和历史买入均在原账。 -/
def venue : FundFills.Venue := ⟨1,1,by decide,by decide,fun _ _ => 0,by intros; decide⟩
def names : List (Fin 2) := [0,1]
def seed (i : Fin 2) := FundFills.post venue (FundFills.fresh (if i=0 then 222600 else 100000)) .buy 1000 100
def sides (i : Fin 2) : FundFills.Side := if i=0 then .buy else .sell
def aDesk : Desk (Fin 2) :=
  ⟨venue,seed,fun i => ⟨sides i,100,1226⟩,fun _ => 1226⟩
def live1 (i : Fin 2) := aDesk.after i (aDesk.hit i 100)
def bDesk : Desk (Fin 2) :=
  ⟨venue,live1,fun i => ⟨if i=0 then .sell else .buy,100,1012⟩,fun _ => 1012⟩
def live2 (i : Fin 2) := bDesk.after i (bDesk.hit i 100)
def readRows (d : Desk (Fin 2)) (N : Fin 2 → ℕ) :=
  (d.named? names (fun _ => 100) N).map (List.map fun p => (p.1.val,p.2.1,p.2.2.cash,p.2.2.shares))

theorem stockReceipts :
    readRows aDesk (fun i => if i=0 then 200 else 0) = some [(0,100,0,200),(1,100,122600,0)] ∧
    readRows bDesk (fun _ => 100) = some [(0,100,101200,100),(1,100,21400,100)] ∧
    (seed 0).cash=122600 ∧ (seed 1).cash=0 ∧
    (∀ i, FundFills.Valid (seed i) ∧ FundFills.Valid (live1 i) ∧ FundFills.Valid (live2 i)) := by
  unfold FundFills.Valid
  decide +kernel

#eval readRows aDesk (fun i => if i=0 then 200 else 0)
#eval readRows bDesk (fun _ => 100)

noncomputable section
attribute [local irreducible] lowPx highPx spot
def project (b : FundFills.Book) : Row := ⟨b.cash,b.shares⟩
def X (u : Time) : Rows 2 := fun i =>
  project (if u.val < 2 then seed i else if u.val = 2 then live1 i else live2 i)
def cap : Tape | .lb | .lw => 2 | _ => 1
def zeroCap : Tape := fun _ => 0
def D (t : Pre) := if t.val=1 ∨ t.val=2 then cap else zeroCap
def tight (t : Pre) (s : Side4) := if t.val=1 ∧ s=.lb then 1 else D t s

-- 读回账户的确切字段；不把 targets 复用为实收股数。
def raw (b : FundFills.Book) : ℚ × ℕ := (b.cash,b.shares)
theorem rawRows (i : Fin 2) :
   raw (seed i) = (if i=0 then (122600,100) else (0,100)) ∧
   raw (live1 i) = (if i=0 then (0,200) else (122600,0)) ∧
   raw (live2 i) = (if i=0 then (101200,100) else (21400,100)) := by
  fin_cases i <;> decide +kernel

def row (c : ℚ) (q : ℕ) : Row := ⟨c,q⟩
def x0 (i : Fin 2) := if i=0 then row 122600 100 else row 0 100
def x1 (i : Fin 2) := if i=0 then row 0 200 else row 122600 0
def x2 (i : Fin 2) := if i=0 then row 101200 100 else row 21400 100

theorem normalize (u : Time) (i : Fin 2) :
    X u i = (if u.val < 2 then x0 i else if u.val=2 then x1 i else x2 i) := by
  have cv (a : FundFills.Book) (c : ℚ) (q : ℕ) (h : raw a = (c,q)) : project a = row c q := by
    obtain ⟨hc,hq⟩ := Prod.mk.inj h; simp [project,row,hc,hq]
  obtain ⟨r0,r1,r2⟩ := rawRows i
  by_cases hi : i=0 <;> simp [hi] at r0 r1 r2 <;>
    by_cases hu : u.val<2 <;> by_cases he : u.val=2 <;>
    simp [X,x0,x1,x2,hi,hu,he] <;> apply cv <;> assumption

theorem spots : spot 1 = 1226 ∧ spot 2 = 1012 := by
  unfold spot
  change (((ChanLab.Fin.GreeksTwoRows.stockQ 1:ℚ):ℝ) = 1226) ∧
         (((ChanLab.Fin.GreeksTwoRows.stockQ 2:ℚ):ℝ) = 1012)
  norm_num [ChanLab.Fin.GreeksTwoRows.stockQ,Fin.val_one]

theorem initOK (i : Fin 2) : 0 ≤ (X 0 i).cash ∧ 100 ∣ (X 0 i).shares := by
  rw [normalize]; by_cases h : i=0 <;> norm_num [x0,row,h]

theorem check1 : Check 1 x0 x1 cap := by
  constructor
  · intro i; by_cases h : i=0 <;> norm_num [x0,x1,row,units,funds,spots.1,h]
  · intro s; cases s <;> decide +kernel

theorem check2 : Check 2 x1 x2 cap := by
  constructor
  · intro i; by_cases h : i=0 <;> norm_num [x1,x2,row,units,funds,spots.2,h]
  · intro s; cases s <;> decide +kernel

theorem holdCheck (t : Pre) (x : Rows 2) (h : ∀ i, 0 ≤ (x i).cash ∧ 100 ∣ (x i).shares) :
   Check t x x zeroCap := by
  refine ⟨fun i => ⟨(h i).2,(h i).1,by simp [funds]⟩,?_⟩
  intro s; cases s <;> simp [orders,need,zeroCap]

theorem strategy : Strategy X D := by
  apply (strategy_iff _ _ initOK).mpr
  intro t
  have xn (u : Time) : X u = (if u.val<2 then x0 else if u.val=2 then x1 else x2) := by
    funext i; rw [normalize]; by_cases h : u.val<2 <;> by_cases e : u.val=2 <;> simp [h,e]
  rw [xn,xn]
  by_cases h1 : t.val=1
  · have ht : t=1 := Fin.ext h1; subst t; exact check1
  by_cases h2 : t.val=2
  · have ht : t=2 := Fin.ext h2; subst t; exact check2
  by_cases h0 : t.val=0
  · have ht : t=0 := Fin.ext h0; subst t
    apply holdCheck; intro i; by_cases h : i=0 <;> norm_num [x0,row,h]
  · have lo : ¬ t.val<2 := by omega
    have hn : ¬ t.val+1<2 := by omega
    have he : t.val+1≠2 := by omega
    simp only [Fin.val_castSucc,Fin.val_succ,lo,hn,he,h2,ite_false,D,h1,or_self] 
    apply holdCheck; intro i; by_cases h : i=0 <;> norm_num [x2,row,h]

theorem blocked : ¬ Strategy X tight := by
  intro h
  have cap1 := (((strategy_iff X tight initOK).mp h 1).2 .lb)
  have xn (i : Fin 2) : X (1:Pre).castSucc i = x0 i := by rw [normalize]; rfl
  have yn (i : Fin 2) : X (1:Pre).succ i = x1 i := by rw [normalize]; rfl
  simp only [orders,xn,yn] at cap1
  change (∑ i, need (units (x0 i)) (units (x1 i)) .lb) ≤ 1 at cap1
  revert cap1; decide +kernel

/-- 两套已给足库存的静态账，在全部节点的报价相等；这不能让不足的买侧成交。 -/
theorem staticButBlocked :
    (∀ i u v, marked (book (canonical (x1 i))) u v = marked (stockBook (x1 i)) u v) ∧
    ¬ Strategy X tight := by
  exact ⟨fun i => allMarks _ ((check1.1 i).1),blocked⟩

#print axioms stockReceipts
#print axioms strategy
#print axioms staticButBlocked
end
end Dynamic.Example
