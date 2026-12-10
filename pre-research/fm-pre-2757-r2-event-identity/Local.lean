import Original
import Chan.Proofs.CenterBasics
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order Chan.Defs.Level
open Chan.Proofs.CenterBasics Chan.Proofs.Fm10bExpandBranch Chan.Proofs.InterfaceLaws
open Chan.Audit.Separation.Fm60bLegacyTally
namespace R2.Event60
variable {P : Type _} [LinearOrder P]
def step (xs:List (Seg P)) (z:Center P) (k:Nat) : Option (ScanHit P) := do
      let leave ← xs[k]?
      let back ← xs[k+1]?
      let side := back.dir.flip
      let (gap, third) := match side with
        | .up => (decide (z.leavesUp leave), decide (z.thirdBuyEvent leave back))
        | .down => (decide (z.leavesDown leave), decide (z.thirdSellEvent leave back))
      if third then
        some ⟨z, k, side, if gap then k else k + 1, hasExpansionAfterAtDd02 xs z k, .viaThird⟩
      else none
def near {P:Type _} [LinearOrder P] (z:Center P) (s:Seg P) : Dir→Prop
 | .up=>z.leavesUp s
 | .down=>z.leavesDown s
theorem shapeNear {xs:List (Seg P)} {z:Center P} {d:Dir} {i:Nat}
 (h:z.thirdShapeAt d xs i=true) : ∃ s,xs[z.stop]?=some s ∧ near z s d := by
 cases d with
 | up=>
   obtain ⟨_,l,b,hl,hb,(hh|⟨rfl,hg⟩),he⟩:=(thirdShapeAt_up_iff _ _ _).mp h
   · exact ⟨b,hh ▸ hb,he.2.2⟩
   · exact ⟨l,hl,hg⟩
 | down=>
   obtain ⟨_,l,b,hl,hb,(hh|⟨rfl,hg⟩),he⟩:=(thirdShapeAt_down_iff _ _ _).mp h
   · exact ⟨b,hh ▸ hb,he.2.2⟩
   · exact ⟨l,hl,hg⟩
theorem sameSide {xs:List (Seg P)} {z:Center P} {d e:Dir} {i j:Nat}
 (a:z.thirdShapeAt d xs i=true) (b:z.thirdShapeAt e xs j=true) : d=e := by
 obtain ⟨s,hs,hn⟩:=shapeNear a;obtain ⟨t,ht,hm⟩:=shapeNear b
 rw [hs] at ht;cases ht
 cases d <;> cases e <;> first | rfl | exact False.elim (leavesUp_not_leavesDown _ _ ⟨hn,hm⟩) | exact False.elim (leavesUp_not_leavesDown _ _ ⟨hm,hn⟩)
theorem sg (z:Center P) : z.start+3≤z.stop := by simp [Center.stop,Center.cover]
theorem stepId {xs:List (Seg P)} {z:Center P} {i:Nat} {h:ScanHit P}
 (he:step xs z i=some h) : h.z=z ∧ h.k=i := by
 unfold step at he
 cases hl:xs[i]? <;> simp [hl] at he
 rename_i l
 cases hb:xs[i+1]? <;> simp [hb] at he
 rename_i b
 cases hs:b.dir.flip <;> rw [hs] at he <;> dsimp only at he <;> rcases he with ⟨_,rfl⟩ <;> exact ⟨rfl,rfl⟩

/-- 扫描器前两格的命中侧与正式几何槽完全相同。第二格须用首个不延伸段的整段分离。 -/
theorem slot {xs:List (Seg P)} {z:Center P} {s:Seg P} {i:Nat}
 (cov:xs.extract z.start z.stop=z.cover) (hn:xs[z.stop]?=some s)
 (ne:¬z.extendsWith s) (pos:i+1=z.stop ∨ i=z.stop) (d:Dir) :
 (step xs z i).map (·.side)=some d ↔ z.thirdShapeAt d xs i=true := by
 have g:=z.core.ordered
 have sg0:=s.range.ordered
 have dis : s.range.hi<z.core.lo ∨ z.core.hi<s.range.lo := by
   rw [Center.extendsWith,Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi,not_and_or,not_le,not_le] at ne
   exact ne
 cases hl:xs[i]? with
 | none=>simp [step,thirdShapeAt,hl,cov]
 | some l=>
   cases hb:xs[i+1]? with
   | none=>simp [step,thirdShapeAt,hl,hb,cov]
   | some b=>
     have gapU : (z.core.hi<l.range.hi) → i+1=z.stop ∨ (i=z.stop ∧ z.leavesUp l) := by
       intro h;rcases pos with h|rfl
       · exact Or.inl h
       · rw [hl] at hn;cases hn
         rcases dis with hu|hu
         · exact False.elim ((not_lt_of_ge g) (lt_trans h hu))
         · exact Or.inr ⟨rfl,hu⟩
     have gapD : (l.range.lo<z.core.lo) → i+1=z.stop ∨ (i=z.stop ∧ z.leavesDown l) := by
       intro h;rcases pos with h|rfl
       · exact Or.inl h
       · rw [hl] at hn;cases hn
         rcases dis with hu|hu
         · exact Or.inr ⟨rfl,hu⟩
         · exact False.elim ((not_lt_of_ge g) (lt_trans hu h))
     cases bd:b.dir <;> cases d <;>
       simp [step,thirdShapeAt,hl,hb,cov,bd,Dir.flip,thirdBuyEvent,thirdSellEvent] <;>
       first | exact fun h _=>gapD h | exact fun h _=>gapU h
end R2.Event60
