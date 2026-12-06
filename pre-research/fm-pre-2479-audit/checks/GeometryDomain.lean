import ChanExplore.UpperStageShape
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open ChanExplore.BlockExtreme ChanExplore.UpperStage
namespace Audit2479
variable {P : Type _} [LinearOrder P]
theorem geometryOnly {blk : List (Seg P)} (hne : blk ≠ []) (ha : Alternating blk) (hs : StrictSegs blk) :
    IsPossibleClass (classifyBlock blk hne) = true := by
  have hbounds := start_end_in_blockHull hne
  have hlast := last_dir_of_alternating hne ha
  set h := blockHull blk hne
  set p0 := blockStart blk hne
  set pn := blockEnd blk hne
  have hp0_lo : h.lo ≤ p0 := hbounds.1
  have hp0_hi : p0 ≤ h.hi := hbounds.2.1
  have hpn_lo : h.lo ≤ pn := hbounds.2.2.1
  have hpn_hi : pn ≤ h.hi := hbounds.2.2.2
  unfold classifyBlock
  change IsPossibleClass ⟨if blk.length % 2 = 1 then .odd else .even, (blk.head hne).dir,
    extLocOf p0 pn h.hi, extLocOf p0 pn h.lo, netRelOf (blk.head hne).dir p0 pn⟩ = true
  by_cases hpar : blk.length % 2 = 1
  · simp only [hpar, ↓reduceIte] at hlast ⊢
    cases hd : (blk.head hne).dir with
    | up =>
      have hlast_up : (blk.getLast hne).dir = .up := hlast.trans hd
      have hp0_lt_hi : p0 < h.hi := start_lt_hi_of_head_up hne hs hd
      have hlo_lt_pn : h.lo < pn := lo_lt_end_of_last_up hne hs hlast_up
      have hp0_ne_hi : p0 ≠ h.hi := ne_of_lt hp0_lt_hi
      have hpn_ne_lo : pn ≠ h.lo := ne_of_gt hlo_lt_pn
      by_cases hpn_hi_eq : pn = h.hi
      · have hp0_lt_pn : p0 < pn := hpn_hi_eq ▸ hp0_lt_hi
        have hne_end : p0 ≠ pn := ne_of_lt hp0_lt_pn
        have hhi_loc : extLocOf p0 pn h.hi = .finish := by
          simp [extLocOf, hp0_ne_hi, hpn_hi_eq]
        have hnr : netRelOf .up p0 pn = .aligned := by
          simp [netRelOf, hne_end, hp0_lt_pn]
        by_cases hp0_lo_eq : p0 = h.lo
        · have hlo_loc : extLocOf p0 pn h.lo = .start := by
            simp [extLocOf, hp0_lo_eq, hpn_ne_lo]
          simp [hhi_loc, hlo_loc, hnr, IsPossibleClass]
        · have hlo_loc : extLocOf p0 pn h.lo = .interior := by
            simp [extLocOf, hp0_lo_eq, hpn_ne_lo]
          simp [hhi_loc, hlo_loc, hnr, IsPossibleClass]
      · have hhi_loc : extLocOf p0 pn h.hi = .interior := by
          simp [extLocOf, hp0_ne_hi, hpn_hi_eq]
        by_cases hp0_lo_eq : p0 = h.lo
        · have hp0_lt_pn : p0 < pn := hp0_lo_eq.symm ▸ hlo_lt_pn
          have hne_end : p0 ≠ pn := ne_of_lt hp0_lt_pn
          have hlo_loc : extLocOf p0 pn h.lo = .start := by
            simp [extLocOf, hp0_lo_eq, hpn_ne_lo]
          have hnr : netRelOf .up p0 pn = .aligned := by
            simp [netRelOf, hne_end, hp0_lt_pn]
          simp [hhi_loc, hlo_loc, hnr, IsPossibleClass]
        · have hlo_loc : extLocOf p0 pn h.lo = .interior := by
            simp [extLocOf, hp0_lo_eq, hpn_ne_lo]
          simp [hhi_loc, hlo_loc, IsPossibleClass]
    | down =>
      have hlast_dn : (blk.getLast hne).dir = .down := hlast.trans hd
      have hlo_lt_p0 : h.lo < p0 := lo_lt_start_of_head_down hne hs hd
      have hpn_lt_hi : pn < h.hi := end_lt_hi_of_last_down hne hs hlast_dn
      have hp0_ne_lo : p0 ≠ h.lo := ne_of_gt hlo_lt_p0
      have hpn_ne_hi : pn ≠ h.hi := ne_of_lt hpn_lt_hi
      by_cases hp0_hi_eq : p0 = h.hi
      · have hpn_lt_p0 : pn < p0 := hp0_hi_eq.symm ▸ hpn_lt_hi
        have hne_end : p0 ≠ pn := ne_of_gt hpn_lt_p0
        have hhi_loc : extLocOf p0 pn h.hi = .start := by
          simp [extLocOf, hp0_hi_eq, hpn_ne_hi]
        have hnr : netRelOf .down p0 pn = .aligned := by
          simp [netRelOf, hne_end, hpn_lt_p0]
        by_cases hpn_lo_eq : pn = h.lo
        · have hlo_loc : extLocOf p0 pn h.lo = .finish := by
            simp [extLocOf, hp0_ne_lo, hpn_lo_eq]
          simp [hhi_loc, hlo_loc, hnr, IsPossibleClass]
        · have hlo_loc : extLocOf p0 pn h.lo = .interior := by
            simp [extLocOf, hp0_ne_lo, hpn_lo_eq]
          simp [hhi_loc, hlo_loc, hnr, IsPossibleClass]
      · have hhi_loc : extLocOf p0 pn h.hi = .interior := by
          simp [extLocOf, hp0_hi_eq, hpn_ne_hi]
        by_cases hpn_lo_eq : pn = h.lo
        · have hpn_lt_p0 : pn < p0 := hpn_lo_eq ▸ hlo_lt_p0
          have hne_end : p0 ≠ pn := ne_of_gt hpn_lt_p0
          have hlo_loc : extLocOf p0 pn h.lo = .finish := by
            simp [extLocOf, hp0_ne_lo, hpn_lo_eq]
          have hnr : netRelOf .down p0 pn = .aligned := by
            simp [netRelOf, hne_end, hpn_lt_p0]
          simp [hhi_loc, hlo_loc, hnr, IsPossibleClass]
        · have hlo_loc : extLocOf p0 pn h.lo = .interior := by
            simp [extLocOf, hp0_ne_lo, hpn_lo_eq]
          simp [hhi_loc, hlo_loc, IsPossibleClass]
  · simp only [hpar, ↓reduceIte] at hlast ⊢
    cases hd : (blk.head hne).dir with
    | up =>
      have hlast_dn : (blk.getLast hne).dir = .down := by simpa [hd, Dir.flip] using hlast
      have hp0_lt_hi : p0 < h.hi := start_lt_hi_of_head_up hne hs hd
      have hpn_lt_hi : pn < h.hi := end_lt_hi_of_last_down hne hs hlast_dn
      have hp0_ne_hi : p0 ≠ h.hi := ne_of_lt hp0_lt_hi
      have hpn_ne_hi : pn ≠ h.hi := ne_of_lt hpn_lt_hi
      have hhi_loc : extLocOf p0 pn h.hi = .interior := by
        simp [extLocOf, hp0_ne_hi, hpn_ne_hi]
      by_cases hp0_lo_eq : p0 = h.lo
      · by_cases hpn_lo_eq : pn = h.lo
        · have heq : p0 = pn := hp0_lo_eq.trans hpn_lo_eq.symm
          have hlo_loc : extLocOf p0 pn h.lo = .bothEnds := by
            simp [extLocOf, hp0_lo_eq, hpn_lo_eq]
          have hnr : netRelOf .up p0 pn = .flat := by simp [netRelOf, heq]
          simp [hhi_loc, hlo_loc, hnr, IsPossibleClass]
        · have hlo_lt_pn : h.lo < pn := lt_of_le_of_ne hpn_lo (Ne.symm hpn_lo_eq)
          have hp0_lt_pn : p0 < pn := hp0_lo_eq.symm ▸ hlo_lt_pn
          have hne_end : p0 ≠ pn := ne_of_lt hp0_lt_pn
          have hlo_loc : extLocOf p0 pn h.lo = .start := by
            simp [extLocOf, hp0_lo_eq, hpn_lo_eq]
          have hnr : netRelOf .up p0 pn = .aligned := by
            simp [netRelOf, hne_end, hp0_lt_pn]
          simp [hhi_loc, hlo_loc, hnr, IsPossibleClass]
      · by_cases hpn_lo_eq : pn = h.lo
        · have hlo_lt_p0 : h.lo < p0 := lt_of_le_of_ne hp0_lo (Ne.symm hp0_lo_eq)
          have hpn_lt_p0 : pn < p0 := hpn_lo_eq ▸ hlo_lt_p0
          have hne_end : p0 ≠ pn := ne_of_gt hpn_lt_p0
          have hnlt : ¬ p0 < pn := not_lt_of_gt hpn_lt_p0
          have hlo_loc : extLocOf p0 pn h.lo = .finish := by
            simp [extLocOf, hp0_lo_eq, hpn_lo_eq]
          have hnr : netRelOf .up p0 pn = .reversed := by
            simp [netRelOf, hne_end, hnlt]
          simp [hhi_loc, hlo_loc, hnr, IsPossibleClass]
        · have hlo_loc : extLocOf p0 pn h.lo = .interior := by
            simp [extLocOf, hp0_lo_eq, hpn_lo_eq]
          simp [hhi_loc, hlo_loc, IsPossibleClass]
    | down =>
      have hlast_up : (blk.getLast hne).dir = .up := by simpa [hd, Dir.flip] using hlast
      have hlo_lt_p0 : h.lo < p0 := lo_lt_start_of_head_down hne hs hd
      have hlo_lt_pn : h.lo < pn := lo_lt_end_of_last_up hne hs hlast_up
      have hp0_ne_lo : p0 ≠ h.lo := ne_of_gt hlo_lt_p0
      have hpn_ne_lo : pn ≠ h.lo := ne_of_gt hlo_lt_pn
      have hlo_loc : extLocOf p0 pn h.lo = .interior := by
        simp [extLocOf, hp0_ne_lo, hpn_ne_lo]
      by_cases hp0_hi_eq : p0 = h.hi
      · by_cases hpn_hi_eq : pn = h.hi
        · have heq : p0 = pn := hp0_hi_eq.trans hpn_hi_eq.symm
          have hhi_loc : extLocOf p0 pn h.hi = .bothEnds := by
            simp [extLocOf, hp0_hi_eq, hpn_hi_eq]
          have hnr : netRelOf .down p0 pn = .flat := by simp [netRelOf, heq]
          simp [hhi_loc, hlo_loc, hnr, IsPossibleClass]
        · have hpn_lt_hi : pn < h.hi := lt_of_le_of_ne hpn_hi hpn_hi_eq
          have hpn_lt_p0 : pn < p0 := hp0_hi_eq.symm ▸ hpn_lt_hi
          have hne_end : p0 ≠ pn := ne_of_gt hpn_lt_p0
          have hhi_loc : extLocOf p0 pn h.hi = .start := by
            simp [extLocOf, hp0_hi_eq, hpn_hi_eq]
          have hnr : netRelOf .down p0 pn = .aligned := by
            simp [netRelOf, hne_end, hpn_lt_p0]
          simp [hhi_loc, hlo_loc, hnr, IsPossibleClass]
      · by_cases hpn_hi_eq : pn = h.hi
        · have hp0_lt_hi : p0 < h.hi := lt_of_le_of_ne hp0_hi hp0_hi_eq
          have hp0_lt_pn : p0 < pn := hpn_hi_eq ▸ hp0_lt_hi
          have hne_end : p0 ≠ pn := ne_of_lt hp0_lt_pn
          have hnlt : ¬ pn < p0 := not_lt_of_gt hp0_lt_pn
          have hhi_loc : extLocOf p0 pn h.hi = .finish := by
            simp [extLocOf, hp0_hi_eq, hpn_hi_eq]
          have hnr : netRelOf .down p0 pn = .reversed := by
            simp [netRelOf, hne_end, hnlt]
          simp [hhi_loc, hlo_loc, hnr, IsPossibleClass]
        · have hhi_loc : extLocOf p0 pn h.hi = .interior := by
            simp [extLocOf, hp0_hi_eq, hpn_hi_eq]
          simp [hhi_loc, hlo_loc, IsPossibleClass]


end Audit2479
