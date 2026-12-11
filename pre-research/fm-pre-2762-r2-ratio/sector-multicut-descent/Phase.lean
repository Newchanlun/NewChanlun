import Lift
import Profiles
import Counter
namespace Multi.Patch
open Fast Criterion QSC SectorTree
set_option maxRecDepth 40000
attribute [local irreducible] tall short
theorem coneBranch {v : Tape} (h : Cone v) :
    br v = if strict v then some .separatedUp else some .expansionUp := patchBranch gridValid h
theorem canDescend : Down Cone br (some .expansionUp) := expansionDownTree gridValid
theorem exactBranch {a b : ℚ} (ha : near a) (hb : near b) :
    br (boxTape a b) = if cls a b then some .separatedUp else some .expansionUp := by
  have h : Cone (boxTape a b) := ⟨1,by decide +kernel,a,b,ha,hb,by simp⟩
  rw [coneBranch h]
  have s96 : boxTape a b 96 = 32 := val96
  have s1 : boxTape a b 180 = a := rfl
  have s2 : boxTape a b 228 = b := rfl
  simp only [strict,cls,s96,s1,s2,decide_eq_true_eq]
def a₀ := boxTape (32-1/16) (32+2/16)
def b₀ := boxTape (32+2/16) (32-1/16)
def c₀ := mid a₀ b₀
theorem inside {a b : ℚ} (ha : near a) (hb : near b) : Cone (boxTape a b) :=
  ⟨1,by decide +kernel,a,b,ha,hb,by simp⟩
theorem midShape : c₀ = boxTape (32+1/32) (32+1/32) := by
  funext i
  by_cases e : i=180 <;> by_cases d : i=228 <;>
    simp [c₀,mid,a₀,b₀,boxTape,quote,e,d] <;> ring
theorem exactTriple : br a₀=some .expansionUp ∧ br b₀=some .expansionUp ∧ br c₀=some .separatedUp := by
  unfold a₀ b₀; rw [midShape]
  rw [exactBranch (by norm_num [near]) (by norm_num [near]),exactBranch (by norm_num [near]) (by norm_num [near]),
      exactBranch (by norm_num [near]) (by norm_num [near])]
  norm_num [cls]
def duo (a b : Tape) (i : Fin 2) := if i=0 then a else b
theorem pairMid (a b : Tape) : basket (fun _ : Fin 2 => (1/2:ℚ)) (duo a b) = mid a b := by
  funext i; simp [basket,duo,Fin.sum_univ_two,mid]; ring
theorem noDescend : ¬ Down Cone br (some .separatedUp) := by
  intro h
  have ha : Cone a₀ := inside (by norm_num [near]) (by norm_num [near])
  have hb : Cone b₀ := inside (by norm_num [near]) (by norm_num [near])
  have all (i : Fin 2) : Cone (duo a₀ b₀ i) := by unfold duo; split <;> assumption
  have result : br (basket (fun _ : Fin 2 => (1/2:ℚ)) (duo a₀ b₀))=some .separatedUp := by
    rw [pairMid]; exact exactTriple.2.2
  obtain ⟨i,ok⟩ := (downIffHit Cone coneClosed br _).mp h _ (fun _ => by decide +kernel) _ all result
  unfold duo at ok; split at ok
  · rw [exactTriple.1] at ok; contradiction
  · rw [exactTriple.2.1] at ok; contradiction
end Multi.Patch
