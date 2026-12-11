import SectorIndex.Structure
namespace R2.SectorIndex
open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Base
open Chan.Proofs.SymmetryBasics Chan.Proofs.InterfaceLaws ChanLab.Tower ChanLab.Signal Chan.Proofs.SignalBasics
open Chan.Defs.Signal
variable {I : Type} [Fintype I] {n : ℕ}

def Alternates (r : Fin n → ℚ) := (poly r).IsChain (fun s t => s.dir ≠ t.dir)

theorem sameAlt (r b : Fin n → ℚ) (h : Same r b) : Alternates r ↔ Alternates b := by
  have self : Same r r := fun _ _ => Iff.rfl
  simp only [Alternates,← fromCommon self,← fromCommon h,List.isChain_map,Seg.mapEmb]

def seq {r : Fin n → ℚ} (hr : Alternates r) : AltSeq ℚ := ⟨poly r,hr⟩

/-- 单层结构同构不假设折线方向交替；整座规范塔另需输入为 AltSeq。 -/
theorem structures (r : Fin n → ℚ) (p : I → Fin n → ℚ) (ha : Aligned r p) (w : I → ℚ)
    (hw : Positive w) (rule : BlockRule) (hl : InterfaceLaws rule) :
    StructIso rule (poly r) (poly (basket w p)) :=
  ChanLab.Option.Ratio.structIso_of_sameSegOrderType hl
    (commonOrder r _ ((universal r p).2 ha w hw))

theorem towers (r : Fin n → ℚ) (p : I → Fin n → ℚ) (ha : Aligned r p) (w : I → ℚ)
    (hw : Positive w) (hr : Alternates r) (rule : BlockRule) (hl : InterfaceLaws rule)
    (dir : CoarseDirPolicy) :
    ∃ hb : Alternates (basket w p), TowerStructIso rule dir (seq hr) (seq hb) := by
  have so := (universal r p).2 ha w hw
  exact ⟨(sameAlt r _ so).1 hr,ChanLab.Option.Ratio.towerStructIso_of_sameSegOrderType
    hl dir (commonOrder r _ so)⟩

/-- 对原始逐拍点 K 输入真的执行分型、笔、线段，不把相邻报价冒称为一支笔。
    同一公共段表的两次换价包含逐段方向、原始 K 线来源及实际入/出价。 -/
theorem sharedSegmentBase {r b : Fin n → ℚ} (h : Same r b) (pol : InitIncludePolicy)
    (pr : PenRule) (start : ℕ) (cfg : SegRuleConfig) :
    ∃ (m : ℕ) (cs : AltSeq (Fin m)) (f g : OrderEmb (Fin m) ℚ),
    ((segmentBase pol pr start cfg).build (bars r)).seq = cs.mapEmb f ∧
    ((segmentBase pol pr start cfg).build (bars b)).seq = cs.mapEmb g :=
    ChanLab.Base.segmentBase_sameOrderType pol pr start cfg (pointBars r b h)

theorem rawRead {r b : Fin n → ℚ} (h : Same r b) (pol : InitIncludePolicy)
    (pr : PenRule) (start : ℕ) (cfg : SegRuleConfig) (cp : CenterPolicy) (rule : BlockRule)
    (hl : InterfaceLaws rule) (dir : CoarseDirPolicy) (depth origin : ℕ) :
    let a := ((segmentBase pol pr start cfg).build (bars r)).seq
    let z := ((segmentBase pol pr start cfg).build (bars b)).seq
    canonicalCuts rule dir z = canonicalCuts rule dir a ∧
    match decompAtDepth? cp rule dir depth origin a, decompAtDepth? cp rule dir depth origin z with
    | none,none => True
    | some da,some dz => ∀ cut, phaseAt dz cut=phaseAt da cut ∧
       isThirdBuy dz cut=isThirdBuy da cut ∧ isThirdSell dz cut=isThirdSell da cut ∧
       orderBarLast? dz cut=orderBarLast? da cut
    | _,_ => False := by
  have q := kline_sameOrderType_full_invariance pol pr start cfg cp hl dir depth origin (pointBars r b h)
  dsimp only at q ⊢
  refine ⟨q.1,?_⟩
  have m := q.2
  split at m <;> simp_all
end R2.SectorIndex
