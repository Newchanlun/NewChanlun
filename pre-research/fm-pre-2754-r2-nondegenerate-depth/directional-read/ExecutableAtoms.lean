import ConfirmedCover
namespace R2.Directional
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.TrendTypeBasics R2.TypedGlue R2.Atomize
variable {P : Type _} [LinearOrder P] {xs : List (Seg P)}

private theorem fence (f : Finished xs) {z w : Center P} {ws : List (Center P)}
    (e : f.centers = z::w::ws) : f.first < z.stop ∧ z.stop < f.stop ∧
      ∀ y ∈ w::ws, z.stop ≤ y.start := by
  have o := f.ordered
  rw [e,List.pairwise_cons] at o
  have iz := f.inside z (by simp [e]); have iw := f.inside w (by simp [e])
  have dz : z.start+3 ≤ z.stop := by simp [Center.stop,Center.cover]
  have dw : w.start+3 ≤ w.stop := by simp [Center.stop,Center.cover]
  have zw := o.1 w List.mem_cons_self
  exact ⟨by have := iz.1; omega,by have := iw.2.1; omega,o.1⟩

def atomsAux : (cs : List (Center P)) → (f : Finished xs) → f.centers = cs → List (Finished xs)
  | [],_,_ => []
  | [_],f,_ => [f]
  | z::w::ws,f,e =>
    let ok := fence f e
    let l := splitLeft f z.stop [z] (w::ws) e ok.1 ok.2.1 (by simp) ok.2.2
    let r := splitRight f z.stop [z] (w::ws) e ok.1 ok.2.1 (by simp) ok.2.2
    l :: atomsAux (w::ws) r rfl

def atoms (f : Finished xs) : List (Finished xs) := atomsAux f.centers f rfl

theorem atoms_spec (f : Finished xs) (ne : f.centers ≠ []) :
    Pieces f.first f.stop f.centers (atoms f) := by
  have build (cs : List (Center P)) (f : Finished xs) (e : f.centers = cs) (non : cs ≠ []) :
      Pieces f.first f.stop cs (atomsAux cs f e) := by
    induction cs generalizing f with
    | nil => contradiction
    | cons z zs ih =>
      cases zs with
      | nil =>
        have k := (classifyTrend_eq_consolidation_iff f).mpr (by simp [IsConsolidation,e])
        exact ⟨⟨rfl,k,rfl⟩,by simp [atomsAux,e],rfl⟩
      | cons w ws =>
        let h := fence f e
        let l := splitLeft f z.stop [z] (w::ws) e h.1 h.2.1 (by simp) h.2.2
        let r := splitRight f z.stop [z] (w::ws) e h.1 h.2.1 (by simp) h.2.2
        obtain ⟨hc,hm,ht⟩ := ih r rfl (by simp)
        change Pieces f.first f.stop (z::w::ws) (l :: atomsAux (w::ws) r rfl)
        have lk := (classifyTrend_eq_consolidation_iff l).2 (by rfl)
        exact ⟨⟨rfl,lk,hc⟩,by simp only [List.map_cons,hm]; rfl,
          by simp only [List.map_cons,ht,List.dropLast_cons_cons,List.cons_append];rfl⟩
  exact build _ f rfl ne
end R2.Directional
