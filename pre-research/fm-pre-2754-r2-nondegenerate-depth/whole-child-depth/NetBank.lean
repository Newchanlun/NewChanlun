import ForcedPath
import Towers
import ScoreShift
import Published
import DirectionalRead
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower ChanLab.Tower
open R2.CanonDeep R2.StreamDepth R2.Directional R2.WholeDeep R2.UniversalStream
namespace R2.WholeDeep
/-- 只在原规则已经确认的整块中找一本与粗段真实净价方向相同的账；随后冻结这本账。
无该证书时返回 none，不拼出假账；外层只用已有的 Whole.decompose。 -/
def netBank (xs : List (Seg ℚ)) (ms : List Nat) : Option (List (Finished xs)) :=
  (ms.zip ms.tail).mapM (fun (a,b)=>sameTrend xs a b)
def result (k : Nat) (s : Stage ℚ) : Option (List Nat × List (Finished s.items)) := do
  let ms:=R2.Whole.marks rule k s.items
  let fs ← netBank s.items ms
  R2.Whole.decompose (fixedF s.items ms fs) (ms.length-1)
def rise (k : Nat) (s : Stage ℚ) : Option (Stage ℚ) := do
  let (_,fs) ← result k s
  (s.ascend .firstSegment ((R2.Whole.marksOut fs).map (fun i=>s.raw[i]?.getD 0))).map Prod.snd

theorem cellDirection (w:Nat→E) (n h i:Nat) (hi:i<n) (hw:Strict w n) :
    target (items (fine w) (9*n) h) (9*i) (9*i+9)=some (kind (w i)) := by
  unfold target
  rw [coarsenCell (hw i hi) (by simp [items];omega) (slice9 w hi h)]
  exact netSeg _ (hw i hi) _ _
theorem cellFound (w:Nat→E) (n h i:Nat) (hi:i<n) (hw:Strict w n) :
    ∃ f : Finished (st (fine w) (9*n) h).items,
      sameTrend (st (fine w) (9*n) h).items (9*i) (9*i+9)=some f ∧
      f.first=9*i ∧ f.stop=9*i+9 ∧ classifyTrend f=some (kind (w i)) := by
  obtain ⟨f,a,b,c⟩:=certifiedRow w (h:=h) hw i hi
  have t:=cellDirection w n h i hi hw
  let cur:=(st (fine w) (9*n) h).items
  change target cur (9*i) (9*i+9)=_ at t
  obtain ⟨g,e⟩:=Option.isSome_iff_exists.mp ((R2.Interval.search_iff cur (9*i) (9*i+9) (kind (w i))).2 ⟨f,a,b,c⟩)
  refine ⟨g,?_,R2.Interval.search_sound e⟩
  unfold sameTrend;rw [t];exact e

theorem readCells (t n h k : Nat) (hn:0<n) (hh:0<h) :
  let s:=st (edge t) (9*n) h
  let ms:=R2.Whole.marks rule k s.items
  ∃ fs:List (Finished s.items), ms=marks n 9 ∧ netBank s.items ms=some fs ∧
     fs.length=n ∧ Aligned ms fs ∧ R2.Whole.marksOut fs=ms := by
  intro s ms
  let w:=edge (t+1)
  have sw : edge t=fine w:=self _
  have mr : ms=marks n 9:=by dsimp [ms,s];rw [sw];exact emittedRow w hh (strict _ _) k
  have pick (i:Nat) (hi:i<n) : ∃ f:Finished s.items,sameTrend s.items (9*i) (9*i+9)=some f ∧
      f.first=9*i ∧ f.stop=9*i+9 ∧ classifyTrend f=some (flag i) := by
    dsimp [s];rw [sw]
    obtain ⟨f,e,a,b,c⟩:=cellFound w n h i hi (strict _ _)
    exact ⟨f,e,a,b,c.trans (congrArg some (alternatingKind _ _))⟩
  choose g got hg using pick
  let fs:=List.ofFn (fun j:Fin n=>g j j.isLt)
  have l : fs.length=n:=List.length_ofFn
  have spec (i:Nat) (hi:i<fs.length) : sameTrend s.items (9*i) (9*i+9)=some fs[i] ∧
      fs[i].first=9*i ∧ fs[i].stop=9*i+9 ∧ classifyTrend fs[i]=some (flag i) := by
    rw [show fs[i]=g i (by omega) from List.getElem_ofFn _]
    exact ⟨got _ _,hg _ _⟩
  have cfg : Aligned ms fs := by
    refine ⟨by simp [mr,marks,l],?_,?_,fun i hi=>(spec i hi).2.2.2⟩
    · intro i hi;rw [(spec i hi).2.1,mr,List.getElem?_eq_getElem (by simp [marks];omega)]
      simp [marks,Nat.mul_comm]
    · intro i hi;rw [(spec i hi).2.2.1,mr,List.getElem?_eq_getElem (by simp [marks];omega)]
      simp [marks];omega
  refine ⟨fs,mr,?_,l,cfg,?_⟩
  · unfold netBank;rw [mr,consecutive]
    -- 使用有界下标的实际成功证书，空行也给空表。
    have call : (vlist n (fun j=>(j*9,j*9+9))).mapM (fun (a,b)=>sameTrend s.items a b) = some fs := by
      classical
      let alt:=g 0 hn
      let get:=fun i:Nat=>fs[i]?.getD alt
      have v : vlist n get=fs:=by
        apply List.ext_getElem (by simp [l]);intro i hi _
        simp [get,List.getElem?_eq_getElem (by simp [l] at *;omega: i<fs.length)]
      rw [←v]
      apply vl_mapM
      intro i hi;have il:i<fs.length:=by omega
      simpa [get,List.getElem?_eq_getElem il,Nat.mul_comm] using (spec i il).1
    exact call
  · unfold R2.Whole.marksOut
    apply List.ext_getElem (by simp [mr,marks,l]);intro i hi hi'
    cases i with
    | zero=>simp [mr,marks]
    | succ i=>rw [List.getElem_cons_succ,List.getElem_map]
              exact Option.some.inj ((cfg.stop i (by simp at hi;omega)).symm.trans (List.getElem?_eq_getElem hi'))
#print axioms readCells
end R2.WholeDeep
