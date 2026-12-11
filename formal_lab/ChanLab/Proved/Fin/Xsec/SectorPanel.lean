module

public import ChanLab.Proved.Fin.Xsec.SectorPrices
public import ChanLab.Proved.Xsec.SectorMigration

/-! # 从具名板块的两期总分生成逐股报价面板

例如四股、第七类起算强股，20→21 分可新晋零只或一只。把股名依次传给 namedPanel，
返回值保留每个股名和对应收盘函数（取下标 0…234 即完整实例）。marketRange 与
marketEnds 给出精确范围与两端；namedPanel_ok 从各股报价读回两期总分和新晋只数。
这些是选定 SMA 模型的构造行情，不是对这些股票的历史行情认定。
-/

open ChanLab.Xsec.SectorMigration
namespace ChanLab.Fin.SectorPrices

@[expose] public section

theorem panelRead (ps : List Row) (hv : ∀ p∈ps, valid p) : (ps.map encode).map point = ps := by
  rw [List.map_map]; conv_rhs => rw [← List.map_id ps]
  apply List.map_congr_left; intro p h; exact encode_read p (hv p h)

def MarketObserved (n c : ℕ) (t X Y : ℤ) : Prop :=
  ∃ pp : List Quotes, (∀ p∈pp, warm p) ∧ pp.length = n ∧
  let ps := pp.map point
  (ps.map Prod.fst).sum = X ∧ (ps.map Prod.snd).sum = Y ∧ (ps.map (role t)).count .cross = c

theorem raw_iff (n c : ℕ) (t X Y : ℤ) :
  MarketObserved n c t X Y ↔ Observed t n c X Y := by
  have validPoint (p : Quotes) : valid (point p) := by
    have hm := grade_mono (hits p) 233 233 234 (by decide)
    have hb := grade_bounds (hits p) 233 234
    have ha := grade_bounds (hits p) 233 233
    simp only [valid,point]; omega
  constructor
  · rintro ⟨pp,_,hn,hx,hy,hc⟩
    refine ⟨pp.map point,?_,by simpa using hn,hx,hy,hc⟩
    intro r h; obtain ⟨p,_,rfl⟩ := List.mem_map.mp h; exact validPoint p
  · rintro ⟨ps,hv,hn,hx,hy,hc⟩
    refine ⟨ps.map encode,?_,by simpa using hn,?_⟩
    · intro p h; obtain ⟨r,_,rfl⟩ := List.mem_map.mp h; exact path_warm _ _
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
    · intro p hp; obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp; exact path_warm _ _
    · simpa only [panelRead ps hsc.1] using hsc

/-- 以不重复的真实股名取报价；无效名册、门槛或不可行只数均返回 none。
两期共用同一行，不分别排序。空名册只表示空表，不取均值。 -/
def namedPanel {ι : Type*} [DecidableEq ι] (names : List ι) (c : ℕ) (t X Y : ℤ) :
    Option (List (ι × Quotes)) :=
  if names.Nodup ∧ 2 ≤ t ∧ t ≤ 9 then
    (quotePanel names.length c t X Y).map names.zip
  else none

theorem namedPanel_ok {ι : Type*} [DecidableEq ι] {names : List ι} {c : ℕ} {t X Y : ℤ}
    {panel : List (ι × Quotes)} (h : namedPanel names c t X Y = some panel) :
    names.Nodup ∧ panel.map Prod.fst = names ∧ (∀ row ∈ panel, warm row.2) ∧
    Scored names.length c t X Y (panel.map (fun row => point row.2)) := by
  unfold namedPanel at h
  split at h
  next ok =>
    cases hq : quotePanel names.length c t X Y with
    | none => simp [hq] at h
    | some ps =>
      simp only [hq,Option.map_some,Option.some.injEq] at h
      subst panel
      obtain ⟨hw,hs⟩ := quotePanel_ok ok.2 hq
      have he : ps.length = names.length := by simpa using hs.2.1
      have a : (names.zip ps).map Prod.fst = names := List.map_fst_zip (by omega)
      have b : (names.zip ps).map Prod.snd = ps := List.map_snd_zip (by omega)
      refine ⟨ok.1,a,?_,?_⟩
      · intro r hr; apply hw; rw [← b]; exact List.mem_map_of_mem hr
      · rw [← b, List.map_map] at hs
        exact hs
  next => contradiction

/-- 对合法股名与门槛，生成器恰好接受抽象紧区间内的只数。 -/
theorem namedPanel_exists {ι : Type*} [DecidableEq ι] (names : List ι) (hn : names.Nodup)
    (c : ℕ) {t X Y : ℤ} (ht : 2 ≤ t ∧ t ≤ 9) :
    (namedPanel names c t X Y).isSome = true ↔ MarketObserved names.length c t X Y := by
  rw [raw_iff, ← feasible_iff ht]
  simp [namedPanel, hn, ht, quotePanel, witness]


end

end ChanLab.Fin.SectorPrices
