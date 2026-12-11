module

public import ChanLab.Proved.Fin.Xidx.Weights

/-! # 两股同构不能传给板块，板块原带也不能反推出两股的分支

只取正价、同拍、不同的两列，权重固定为 (½,½)。甲的一对原始报价对每一个共同块规都
是反例。三例各有 242 拍，只给双枢翻转的上界；X3.4(b) 的最少拍数仍 Open。
-/

namespace ChanLab.Fin.Xidx
open Chan.Defs.Level Chan.Defs.Order ChanLab.Signal

@[expose] public section

/-- 是否存在一个共同块规，能对所有同钟、不同、正价的具名成分把股股同构传给等权篮子？ -/
def SomeRuleTransfersStockIso : Prop :=
  ∃ r : BlockRule, ∀ p q : List ℚ,
    p.length = q.length → p ≠ q → p.all (0 < ·) = true → q.all (0 < ·) = true →
    StructIso r (parse p) (parse q) → StructIso r (parse (mix (1/2) (1/2) p q)) (parse p)

/-- 即使两股读到相同且非空的分支，整条篮子报价是否足以唯一读回该分支？ -/
def BasketDeterminesCommonBranch : Prop :=
  ∃ read : List ℚ → Option RelPos, ∀ (p q : List ℚ) (s : RelPos),
    p.length = q.length → p ≠ q → p.all (0 < ·) = true → q.all (0 < ·) = true →
    fullBranch p = some s → fullBranch q = some s → read (mix (1/2) (1/2) p q) = some s

end
public section

theorem SomeRuleTransfersStockIso_refuted : ¬ SomeRuleTransfersStockIso := by
  rintro ⟨r, transfer⟩
  obtain ⟨hp,hq,_,pp,pq,_,ne⟩ := sync .a
  obtain ⟨stocks,basket⟩ := ruleSeparation r
  exact basket (transfer _ _ (hp.trans hq.symm) ne pp pq stocks)

set_option maxRecDepth 200000 in
theorem BasketDeterminesCommonBranch_refuted : ¬ BasketDeterminesCommonBranch := by
  rintro ⟨read, inferBranch⟩
  obtain ⟨hp,hq,_,pp,pq,_,ne⟩ := sync .a
  obtain ⟨p,q,_,diff⟩ := branchFlip .a .full
  obtain ⟨split,mixEq,lo,hi⟩ := sameBasketOtherStocks .a
  have old : read (B .a) = some (stockBranch .a) :=
    inferBranch _ _ _ (hp.trans hq.symm) ne pp pq p q
  have new := inferBranch _ _ _ (by simp only [List.length_map]) split (by decide +kernel) (by decide +kernel) lo hi
  rw [mixEq] at new
  exact diff (Option.some.inj (old.symm.trans new))

end
end ChanLab.Fin.Xidx
