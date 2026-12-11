import QuotePaths
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Limits Fund7a
namespace NT16Depth
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 4096

/-- 更换回试来源内的逐笔；仍固定同一个 p=72、同一个 11.6 和同一几何入口。 -/
def shortBlock : List ℚ :=
  pre 64 ++ [123/10,121/10,119/10,117/10,23/2,56/5,227/20,45/4,58/5,57/5,23/2]
/-- 逐个 n 重建所有实际正层，在每层直接检查全部有效切点；不借 raw 过滤。 -/
def anyThird (ps : List ℚ) : Bool :=
  (List.range (tower ps).val.cuts.length).any fun k =>
    (read (k+1) ps).any fun d =>
      (List.range (d.steps.length+1)).any (isThirdBuy d)

-- 将 0…75 分片检查，使复算时不必在一次归约中缓存全部规范塔。
private theorem block0 : (List.range' 0 8).filter (fun n => anyThird (shortBlock.take n)) = [] := by decide +kernel
private theorem block8 : (List.range' 8 8).filter (fun n => anyThird (shortBlock.take n)) = [] := by decide +kernel
private theorem block16 : (List.range' 16 8).filter (fun n => anyThird (shortBlock.take n)) = [] := by decide +kernel
private theorem block24 : (List.range' 24 8).filter (fun n => anyThird (shortBlock.take n)) = [] := by decide +kernel
private theorem block32 : (List.range' 32 8).filter (fun n => anyThird (shortBlock.take n)) = [] := by decide +kernel
private theorem block40 : (List.range' 40 8).filter (fun n => anyThird (shortBlock.take n)) = [] := by decide +kernel
private theorem block48 : (List.range' 48 8).filter (fun n => anyThird (shortBlock.take n)) = [] := by decide +kernel
private theorem block56 : (List.range' 56 8).filter (fun n => anyThird (shortBlock.take n)) = [] := by decide +kernel
private theorem block64 : (List.range' 64 8).filter (fun n => anyThird (shortBlock.take n)) = [] := by decide +kernel
private theorem block72 : (List.range' 72 4).filter (fun n => anyThird (shortBlock.take n)) = [75] := by decide +kernel

theorem firstAnywhere :
    (List.range 76).filter (fun n => anyThird (shortBlock.take n)) = [75] := by
  have split : List.range 76 = (List.range' 0 8) ++ (List.range' 8 8) ++ (List.range' 16 8) ++ (List.range' 24 8) ++ (List.range' 32 8) ++ (List.range' 40 8) ++ (List.range' 48 8) ++ (List.range' 56 8) ++ (List.range' 64 8) ++ (List.range' 72 4) := by decide
  rw [split]
  simp only [List.filter_append,block0,block8,block16,block24,block32,block40,block48,block56,block64,block72,List.nil_append]

theorem shortPoint :
    shortBlock.length = 75 ∧ (∀ q ∈ shortBlock, 0 < q) ∧
    hits shortBlock = [(1,8,67,72)] ∧
    (read 1 shortBlock).map (fun d => (Fund7c.backRow d 8,isThirdBuy d 8)) =
      some (some (.down,63,72,25/2,58/5,56/5,25/2),true) ∧
    (shortBlock.drop 72) = [58/5,57/5,23/2] ∧
    (rule.confirmed 0 (base shortBlock).items [54,45,36,27,18,9,0] 63 67) = false := by
  decide +kernel

theorem shortNoHigher (e : Nat) (he : 72 < e) :
    0 < extend shortBlock e ∧ extend shortBlock e < extend shortBlock 72 ∧
      extend shortBlock e ≠ extend shortBlock (e+1) := by
  by_cases before : e < 75
  · rcases (show e = 73 ∨ e = 74 by omega) with rfl|rfl <;> decide +kernel
  · have a : shortBlock.length ≤ e := by rw [shortPoint.1]; omega
    have b : shortBlock.length ≤ e+1 := by omega
    have eq : extend shortBlock 72 = 58/5 := by decide +kernel
    rw [eq]
    simp only [extend,List.getElem?_eq_none a,List.getElem?_eq_none b,Option.getD_none]
    rcases Nat.mod_two_eq_zero_or_one e with h|h <;> simp [h,Nat.add_mod] <;> norm_num

#print axioms firstAnywhere
#print axioms shortPoint
#print axioms shortNoHigher
end
end NT16Depth
