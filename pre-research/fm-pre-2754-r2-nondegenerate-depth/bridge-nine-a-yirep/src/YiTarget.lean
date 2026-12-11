module
public import YiBridge
@[expose] public section
namespace Yi
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center
open Scratch.W5M9
universe u
variable {P : Type u} [LinearOrder P]

private theorem blocksCongr (r v : BlockRule.{u}) (k m : Nat) (xs : List (Seg P))
    (hr : ∀ q a j, r.rank k xs q a j = v.rank m xs q a j) :
    subBlocks r k xs = subBlocks v m xs := by
  have next (q : List Nat) (a : Nat) : subNext? r k xs q a = subNext? v m xs q a := by
    simp only [subNext?,BlockRule.preferred,BlockRule.ends,hr]
  have aux (f : Nat) (q : List Nat) (a : Nat) :
      subBlocksAux r k xs f q a = subBlocksAux v m xs f q a := by
    induction f generalizing q a with
    | zero => rfl
    | succ f ih => simp only [subBlocksAux,next,ih]
  exact aux _ _ _

/-- 把丙的目标层从 0 平移到 k，并在 k 读取：底层规则仍任意，读数和切点逐项相同。 -/
theorem targetTransport (p : TrendTypeParams) (sub : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) :
    let sub' := sameLevelSearchLeadRule k sub
    subRow (trendTypeRuleWith p sub') k xs = subRow (R p sub) 0 xs ∧
    (∀ a, trendTypeAt? p sub' k xs a = trendTypeAt? p (ruleBing sub) 0 xs a) ∧
    (∀ q a e, (trendTypeRuleWith p sub').confirmed k xs q a e = (R p sub).confirmed 0 xs q a e) := by
  let other := sameLevelSearchLeadRule k sub
  have blocks : subBlocks other k xs = subBlocks (ruleBing sub) 0 xs := by
    apply blocksCongr; intros; simp [other,ruleBing,sameLevelSearchLeadRule]
  have read (a : Nat) : trendTypeAt? p other k xs a = trendTypeAt? p (ruleBing sub) 0 xs a := by
    simp only [trendTypeAt?,unitStream,blocks]
  have endEq (a : Nat) : trendTypeEnd? p other k xs a = trendTypeEnd? p (ruleBing sub) 0 xs a := by
    simp only [trendTypeEnd?,read]
  have parent : subBlocks (trendTypeRuleWith p other) k xs = subBlocks (R p sub) 0 xs := by
    apply blocksCongr; intros; simp only [R,trendTypeRuleWith,endEq]
  have row : subRow (trendTypeRuleWith p other) k xs = subRow (R p sub) 0 xs := by
    simp only [subRow,parent]
  have cf (q : List Nat) (a e : Nat) : other.confirmed k xs q a e = (ruleBing sub).confirmed 0 xs q a e := by
    simp [other,ruleBing,sameLevelSearchLeadRule]
  refine ⟨row,read,?_⟩
  intro q a e
  change trendTypeConfirmed p other k xs a e = trendTypeConfirmed p (ruleBing sub) 0 xs a e
  simp only [trendTypeConfirmed,blocks,read,cf]

/-- 只要求传入该层的段列是共端交替折线；不假设塔的任意上层天然满足这一条件。 -/
theorem atTarget (zz : Zigzag P) (p : TrendTypeParams) (hp : p.units=.rep)
    (sub : BlockRule.{u}) (k i : Nat)
    (hi : i ∈ subRow (trendTypeRuleWith p (sameLevelSearchLeadRule k sub)) k zz.val.items)
    (hg : NineGeneric zz.val.items i) (dir : CoarseDirPolicy) :
    let xs := zz.val.items
    let child := sameLevelSearchLeadRule k sub
    let parent := trendTypeRuleWith p child
    (∀ a ∈ [i,i+3,i+6], a+3 ∈ subRow parent k xs ∧
       (∀ c ∈ subRow parent k xs, a<c → a+3≤c) ∧
       trendTypeAt? p child k xs a = some (.consolidation,a+3,true) ∧
       parent.confirmed k xs [] a (a+3) = true) ∧
    ∃ u v w : Seg P, BlockRule.coarsen xs i (i+3) dir = some u ∧
      BlockRule.coarsen xs (i+3) (i+6) dir = some v ∧
      BlockRule.coarsen xs (i+6) (i+9) dir = some w ∧ CanSeedCenter [u,v,w] 0 = true := by
  obtain ⟨rows,reading,conf⟩ := targetTransport p sub k zz.val.items
  rw [rows] at hi
  obtain ⟨h0,h3,h6⟩ := threeClosed zz p hp sub hi hg
  obtain ⟨a,b,c,f,g,h,seed,_⟩ := coarsened hg dir
  refine ⟨?_,a,b,c,f,g,h,seed⟩
  intro a ha
  have cert : ClosedTriple p sub zz.val.items a := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> assumption
  rw [rows,reading,conf]
  exact ⟨cert.stopCut,cert.adjacent,cert.reading,cert.confirmed⟩
end Yi
