module

public import ChanLab.Proved.Fin.Xidx.TwoCenters
public import ChanLab.Proved.Signal.OrderInvariance
import ChanLab.Proved.Option.RatioStructIso
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # 固定篮子换成分，与固定成分改权重

先给任意正权重，可以分别缩放两条原带，保持整条篮子和各自的分支。
反过来若不换原报价，则以 (⅓,⅔) 实测三例均不再翻转。
-/

namespace ChanLab.Fin.Xidx
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Defs.Path ChanLab.Signal Chan.Proofs.InterfaceLaws

@[expose] public section
def reprice (u : ℚ) (xs : List ℚ) := xs.map (· / (2*u))
end

public section

/-- 点 K 上的逐拍保序换价，落实到每个实段（含来源窗）。 -/
theorem parseMap (f : OrderEmb ℚ ℚ) (xs : List ℚ) :
    parse (xs.map f.apply) = (parse xs).map (Seg.mapEmb f) := by
  have raw : (xs.map f.apply).map point = (xs.map point).map (mapBarEmb f) := by
    simp only [List.map_map]; rfl
  unfold parse
  rw [raw]
  exact congrArg AltSeq.items (ChanLab.Base.segmentBase_mapEmb f ⟨.up⟩ oldPenRule 0 .main (xs.map point))

/-- 严格保序换价下，恰有两枢时的关系（含无恰好两枢时的 none）不变。 -/
theorem branchMap (f : OrderEmb ℚ ℚ) (xs : List ℚ) :
    fullBranch (xs.map f.apply) = fullBranch xs := by
  simp only [fullBranch, parseMap, List.length_map, branch, greedyCenters_mapEmb]
  generalize greedyCenters .maxExt (parse xs) 0 (parse xs).length = zs
  rcases zs with _ | ⟨a, _ | ⟨b, _ | ⟨c,cs⟩⟩⟩ <;> simp [relPos_mapEmb]

private def priceEmb (u : ℚ) (hu : 0 < u) : OrderEmb ℚ ℚ :=
  OrderEmb.strict (· / (2*u)) (fun _ _ h => div_lt_div_of_pos_right h (by positivity))

/-- 对给定的任意正有理权重另造两列：仍是不同的报价，篮子逐项相等，两股各读原分支。 -/
theorem repricedTape (w : World) (u v : ℚ) (hu : 0 < u) (hv : 0 < v) :
    reprice u (P w) ≠ reprice v (Q w) ∧
    mix u v (reprice u (P w)) (reprice v (Q w)) = B w ∧
    fullBranch (reprice u (P w)) = some (stockBranch w) ∧
    fullBranch (reprice v (Q w)) = some (stockBranch w) := by
  have distinct : reprice u (P w) ≠ reprice v (Q w) := by
    obtain ⟨a,first⟩ : ∃ a : ℚ, (P w)[0]? = some a ∧ (Q w)[0]? = some a ∧ 0 < a := by
      cases w with
      | a => exact ⟨29, by decide +kernel⟩
      | b => exact ⟨34, by decide +kernel⟩
      | c => exact ⟨26, by decide +kernel⟩
    intro e
    have h := congrArg (fun xs : List ℚ => xs[0]?) e
    simp only [reprice, List.getElem?_map, first.1, first.2.1, Option.map_some, Option.some.injEq] at h
    have same : u = v := by
      have he := (div_eq_div_iff (by positivity : (2:ℚ)*u ≠ 0) (by positivity : (2:ℚ)*v ≠ 0)).mp h
      exact (mul_left_cancel₀ (by decide : (2:ℚ) ≠ 0) (mul_left_cancel₀ (ne_of_gt first.2.2) he)).symm
    subst v
    apply (sync w).2.2.2.2.2.2
    have back := congrArg (List.map (fun x : ℚ => x * (2*u))) e
    simpa [reprice, List.map_map, Function.comp_def, ne_of_gt hu] using back
  obtain ⟨p,q,_,_⟩ := branchFlip w .full
  refine ⟨distinct, ?_, (branchMap (priceEmb u hu) _).trans p,
    (branchMap (priceEmb v hv) _).trans q⟩
  simp only [reprice, mix, B, List.zipWith_map]
  congr 1
  funext x y
  field_simp [ne_of_gt hu, ne_of_gt hv]

/-- 两列分别缩放后，不再由价格段表相等传同构；满足 InterfaceLaws 的共同块规可沿保序像传递。 -/
theorem repricedIso (w : World) (u v : ℚ) (hu : 0 < u) (hv : 0 < v)
    {r : BlockRule} (laws : InterfaceLaws r) :
    StructIso r (parse (reprice u (P w))) (parse (reprice v (Q w))) ∧
    (w = .a → ¬ StructIso r (parse (B w)) (parse (reprice u (P w)))) := by
  constructor
  · change StructIso r (parse ((P w).map (priceEmb u hu).apply)) (parse ((Q w).map (priceEmb v hv).apply))
    rw [parseMap, parseMap, (segmentTables w).1, (segmentTables w).2.1]
    exact structIso_trans (structIso_symm (ChanLab.Option.Ratio.structIso_of_mapEmb laws _ _))
      (ChanLab.Option.Ratio.structIso_of_mapEmb laws _ _)
  · rintro rfl h
    have len := h.1
    change (parse (B .a)).length = (parse ((P .a).map (priceEmb u hu).apply)).length at len
    rw [parseMap, List.length_map, (segmentTables .a).2.2, (segmentTables .a).1] at len
    exact (by decide : (expectedBasket .a).length ≠ (expectedStock .a).length) len

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- 保持整条等权篮子不变，改用两条不同的 0.9B、1.1B，两股却都读成篮子分支。 -/
theorem sameBasketOtherStocks (w : World) :
    let lo := (B w).map ((9/10 : ℚ)*·)
    let hi := (B w).map ((11/10 : ℚ)*·)
    lo ≠ hi ∧ mix (1/2) (1/2) lo hi = B w ∧
      fullBranch lo = some (basketBranch w) ∧ fullBranch hi = some (basketBranch w) := by
  dsimp only
  have hb := (branchFlip w .full).2.2.1
  let f : OrderEmb ℚ ℚ := OrderEmb.strict ((9/10 : ℚ)*·) (fun _ _ h => mul_lt_mul_of_pos_left h (by decide +kernel))
  let g : OrderEmb ℚ ℚ := OrderEmb.strict ((11/10 : ℚ)*·) (fun _ _ h => mul_lt_mul_of_pos_left h (by decide +kernel))
  refine ⟨?_, ?_, (branchMap f _).trans hb, (branchMap g _).trans hb⟩ <;>
    cases w <;> decide +kernel

/-- 实测 (⅓,⅔)：只改权重不改原报价，三张篮子都改变，分支分别回到上涨、向上扩展、向下扩展。 -/
theorem fixedQuotesThirds (w : World) :
    mix (1/3) (2/3) (P w) (Q w) ≠ B w ∧
    fullBranch (mix (1/3) (2/3) (P w) (Q w)) = some (stockBranch w) := by
  cases w <;> decide +kernel

end
end ChanLab.Fin.Xidx
