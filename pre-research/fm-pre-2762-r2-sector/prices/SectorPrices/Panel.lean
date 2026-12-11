import SectorPrices.TwoTicks
import SectorMigration.Build

namespace R2.SectorPrices
open R2.Move

def warm (p : Quotes) : Prop := (∀ d, 0 < p d) ∧ ∀ d<233, p d = 1232-(d:ℚ)

def encode (r : Row) : Quotes := path (r.1.toNat-1) (r.2.toNat-1)

theorem encode_warm (r : Row) : warm (encode r) := ⟨path_pos _ _,shared_warm _ _⟩

theorem encode_read (r : Row) (hv : valid r) : point (encode r) = r := by
  unfold valid at hv
  have e := allPairs r.1.toNat r.2.toNat (by omega)
  unfold encode; rw [e]; exact Prod.ext (by omega) (by omega)

/-- 股票的标识类型任意，逐只保持标识；所有股票共用预热前缀和两个观察时刻。 -/
theorem named {ι : Type*} (r : ι → Row) (hv : ∀ i, valid (r i)) :
   ∃ pp : ι → Quotes, ∀ i, warm (pp i) ∧ point (pp i) = r i :=
   ⟨fun i => encode (r i), fun i => ⟨encode_warm _,encode_read _ (hv i)⟩⟩

theorem panelRead (ps : List Row) (hv : ∀ p∈ps, valid p) : (ps.map encode).map point = ps := by
  rw [List.map_map]; conv_rhs => rw [← List.map_id ps]
  apply List.map_congr_left; intro p h; exact encode_read p (hv p h)

theorem validPoint (p : Quotes) : valid (point p) := by
  have hm := grade_mono (hits p) 233 233 234 (by decide)
  have hb := run_bound 8 (ever (hits p) 233 234)
  simp only [grade] at hm; simp only [valid,point,grade]; omega

/-- 直接观察原始收盘所生成的板块总分和新晋数；不预设任意合法配表可实现。 -/
def MarketObserved (n c : ℕ) (t X Y : ℤ) : Prop :=
  ∃ pp : List Quotes, (∀ p∈pp, warm p) ∧ pp.length = n ∧
  let ps := pp.map point
  (ps.map Prod.fst).sum = X ∧ (ps.map Prod.snd).sum = Y ∧ (ps.map (role t)).count .cross = c

theorem raw_iff (n c : ℕ) (t X Y : ℤ) :
  MarketObserved n c t X Y ↔ Observed t n c X Y := by
  constructor
  · rintro ⟨pp,_,hn,hx,hy,hc⟩
    refine ⟨pp.map point,?_,by simpa using hn,hx,hy,hc⟩
    intro r h; obtain ⟨p,_,rfl⟩ := List.mem_map.mp h; exact validPoint p
  · rintro ⟨ps,hv,hn,hx,hy,hc⟩
    refine ⟨ps.map encode,?_,by simpa using hn,?_⟩
    · intro p h; obtain ⟨r,_,rfl⟩ := List.mem_map.mp h; exact encode_warm r
    · simp only [panelRead ps hv]; exact ⟨hx,hy,hc⟩

theorem marketRange {t X Y : ℤ} (ht : 2≤t ∧ t≤9) (n c : ℕ)
   (hx : n≤X ∧ X≤9*n) (hy : n≤Y ∧ Y≤9*n) :
  MarketObserved n c t X Y ↔ max 0 (low n t Y-high n t X) ≤ (c:ℤ) ∧
    (c:ℤ) ≤ min (Y-X) (high n t Y-low n t X) := (raw_iff ..).trans (exactRange ht n c X Y hx hy)

theorem marketEnds {t X Y : ℤ} (ht : 2≤t ∧ t≤9) (n : ℕ) (h : n≤X ∧ X≤Y ∧ Y≤9*n) :
    let lo := max 0 (low n t Y-high n t X)
    let hi := min (Y-X) (high n t Y-low n t X)
    lo ≤ hi ∧ MarketObserved n lo.toNat t X Y ∧ MarketObserved n hi.toNat t X Y := by
  obtain ⟨le,a,b⟩ := bothEnds ht n X Y h; exact ⟨le,(raw_iff ..).2 a,(raw_iff ..).2 b⟩

/-- 从 N、c、t 和两总分直接构造原始价格面板；不可能时返 none。 -/
def quotePanel (n c : ℕ) (t X Y : ℤ) : Option (List Quotes) :=
    (witness n c t X Y).map (List.map encode)

theorem quotePanel_ok {n c : ℕ} {t X Y : ℤ} (ht : 2≤t ∧ t≤9) {pp : List Quotes}
   (h : quotePanel n c t X Y = some pp) :
   (∀ p∈pp, warm p) ∧ Scored n c t X Y (pp.map point) := by
  cases hw : witness n c t X Y with
  | none => simp [quotePanel,hw] at h
  | some ps =>
    simp only [quotePanel,hw,Option.map_some,Option.some.injEq] at h
    subst pp
    have hsc := witness_ok ht hw
    refine ⟨?_,?_⟩
    · intro p hp; obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp; exact encode_warm r
    · simpa only [panelRead ps hsc.1] using hsc

def twoCloses (n c : ℕ) (t X Y : ℤ) : Option (List (ℚ × ℚ)) :=
  (quotePanel n c t X Y).map (List.map (fun p => (p 233,p 234)))

#eval twoCloses 4 1 7 20 21
#eval twoCloses 4 2 7 20 21
#eval twoCloses 4 3 7 4 31
#print axioms quotePanel_ok
end R2.SectorPrices
