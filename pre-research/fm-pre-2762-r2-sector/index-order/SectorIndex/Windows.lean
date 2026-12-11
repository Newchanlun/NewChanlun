import SectorIndex.Reader
namespace R2.SectorIndex
open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level
open Chan.Proofs.SymmetryBasics ChanLab.Tower
variable {T : Type}
abbrev Window (T : Type) := {s : Finset T // s.Nonempty}

def actualBar (p : T → ℚ) (s : Window T) : Bar ℚ :=
  ⟨s.1.inf' s.2 p,s.1.sup' s.2 p,by
    obtain ⟨i,hi⟩ := s.2; exact (s.1.inf'_le p hi).trans (s.1.le_sup' p hi)⟩

theorem commonTicks {r b : T → ℚ} (h : Same r b) (s : Window T) :
   ∃ lo∈s.1, ∃ hi∈s.1, (actualBar r s).lo=r lo ∧ (actualBar b s).lo=b lo ∧
                         (actualBar r s).hi=r hi ∧ (actualBar b s).hi=b hi := by
  obtain ⟨u,hu,qu⟩ := s.1.exists_mem_eq_inf' s.2 r
  obtain ⟨v,hv,qv⟩ := s.1.exists_mem_eq_sup' s.2 r
  refine ⟨u,hu,v,hv,qu,?_,qv,?_⟩
  · exact le_antisymm (s.1.inf'_le b hu)
      (s.1.le_inf' s.2 b fun i hi => (h u i).1 (qu ▸ s.1.inf'_le r hi))
  · exact le_antisymm (s.1.sup'_le s.2 b fun i hi => (h i v).1 (qv ▸ s.1.le_sup' r hi))
      (s.1.le_sup' b hv)

/-- 对同步报价先在各自时刻合成，再在共同桶内求实际高低；四种跨桶端点比较全保留。 -/
theorem windowOrder {r b : T → ℚ} (h : Same r b) (ws : List (Window T)) :
   SameOrderType (ws.map (actualBar r)) (ws.map (actualBar b)) := by
  refine ⟨by simp,?_⟩
  intro i j x y z v hx hy hz hv
  have hit : i<ws.length := by simpa using (List.getElem?_eq_some_iff.mp hx).1
  have hjt : j<ws.length := by simpa using (List.getElem?_eq_some_iff.mp hy).1
  simp [hit,hjt] at hx hy hz hv
  subst_vars
  obtain ⟨a,_,c,_,ra,ba,rc,bc⟩ := commonTicks h ws[i]
  obtain ⟨e,_,f,_,re,be,rf,bf⟩ := commonTicks h ws[j]
  simp only [ra,ba,rc,bc,re,be,rf,bf]; exact ⟨h _ _,h _ _,h _ _,h _ _⟩

theorem windowCuts {r b : T → ℚ} (h : Same r b) (ws : List (Window T)) (pol : InitIncludePolicy)
    (pr : PenRule) (start : ℕ) (cfg : SegRuleConfig) (rule : BlockRule) (hl : InterfaceLaws rule)
    (dir : CoarseDirPolicy) (cp : ChanLab.Signal.CenterPolicy) :
    let a := ((segmentBase pol pr start cfg).build (ws.map (actualBar r))).seq
    let z := ((segmentBase pol pr start cfg).build (ws.map (actualBar b))).seq
    canonicalCuts rule dir z = canonicalCuts rule dir a :=
    (ChanLab.Signal.kline_sameOrderType_full_invariance pol pr start cfg cp hl dir 0 0
       (windowOrder h ws)).1
end R2.SectorIndex
