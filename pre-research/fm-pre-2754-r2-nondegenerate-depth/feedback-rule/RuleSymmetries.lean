import RuleCovariance
open Chan.Defs.Path Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order ChanLab.Tower ChanLab.Signal
open Chan.Proofs.InterfaceLaws Chan.Proofs.SymmetryBasics Chan.Proofs.RealEndpoints R2.Interval R2.Directional
namespace R2.RuleView
universe u
variable {P Q : Type u} [LinearOrder P] [LinearOrder Q]

def embedding (f : OrderEmb P Q) : Recode P Q where
  s := Seg.mapEmb f
  c := centerMapEmb f
  k := id
  start := centerMapEmb_start f
  stop := centerMapEmb_stop f
  window := window?_mapEmb f
  seed := Chan.Proofs.CleanSplit.canSeedCenter_mapEmb f
  kind := by
    intro K x y;cases K with
    | consolidation => rfl
    | uptrend => change gapUp _ _ ↔ gapUp _ _;rw [zZone_mapEmb,zZone_mapEmb];exact mapBarEmb_gapUp _ _ _
    | downtrend => change gapDown _ _ ↔ gapDown _ _;rw [zZone_mapEmb,zZone_mapEmb];exact mapBarEmb_gapDown _ _ _
  multi := fun _=>rfl
  con := rfl
  net := by
    intro xs a b;unfold target;rw [coarsen_mapEmb]
    cases h : BlockRule.coarsen xs a b .firstSegment with
    | none=>rfl
    | some s=>simp [priceDir?_mapEmb]
  greedy := fun p => greedyCenters_mapEmb p f
  cuts := fun k => confirmedRow_carry_default_mapEmb k f

def mirror (P : Type u) [LinearOrder P] : Recode P (OrderDual P) where
  s := dualSeg
  c := Center.dual
  k := TrendKind.dual
  start := fun _=>rfl
  stop := by intro z;simp [Center.stop,Center.dual,Center.cover]
  window := window?_dual
  seed := Chan.Proofs.CleanSplit.canSeedCenter_dual
  kind := by
    intro K x y;cases K with
    | consolidation=>rfl
    | uptrend=>change gapDown _ _ ↔ gapUp _ _;rw [zZone_dual,zZone_dual];exact dualBar_gapDown _ _
    | downtrend=>change gapUp _ _ ↔ gapDown _ _;rw [zZone_dual,zZone_dual];exact dualBar_gapUp _ _
  multi := by intro K;cases K <;> rfl
  con := rfl
  net := by
    intro xs a b;unfold target;rw [coarsen_dual]
    cases h : BlockRule.coarsen xs a b .firstSegment with
    | none=>rfl
    | some s=>
      simp only [Option.map_some,Option.bind_some,priceDir?_dualSeg]
      cases s.priceDir? with
      | none=>rfl
      | some d=>cases d <;> rfl
  greedy := greedyCenters_dual
  cuts := confirmedRow_dual carryNine_default_interfaceLaws
end R2.RuleView
