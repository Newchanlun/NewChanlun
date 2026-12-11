import Chart
open Multi Multi.Patch SectorTree
namespace CQ
abbrev Hist := {v : Multi.Tape // Cone v}
abbrev M := ℚ × ℚ
def margin (v : Multi.Tape) : M := (v 180-v 96,v 228-v 96)
def code (h : Hist) := margin h.val
def up (m : M) := decide (0<m.1 ∧ 0<m.2)
def combine {n} (w : Fin (n+1) → ℚ) (p : ∀i,0<w i) (h : Fin (n+1) → Hist) : Hist :=
  ⟨basket w (fun i => (h i).val), coneClosed w p _ (fun i => (h i).property)⟩
def total {n} (w : Fin (n+1) → ℚ) (m : Fin (n+1) → M) : M :=
  (∑ i,w i*(m i).1,∑ i,w i*(m i).2)
theorem codeCombine {n} (w : Fin (n+1) → ℚ) (p : ∀i,0<w i) (h : Fin (n+1) → Hist) :
    code (combine w p h) = total w (code ∘ h) := by
  simp only [code,margin,combine,basket,total,Function.comp_apply,mul_sub,Finset.sum_sub_distrib]
def priceHist (r a b : ℚ) (hr : 0<r) (ha : near a) (hb : near b) : Hist :=
  ⟨fun i => r*boxTape a b i,⟨r,hr,a,b,ha,hb,rfl⟩⟩
theorem priceCode (r a b : ℚ) (hr ha hb) : code (priceHist r a b hr ha hb) = (r*(a-32),r*(b-32)) := by
  have e : boxTape a b 96 = 32 := val96
  have l : boxTape a b 180 = a := rfl
  have q : boxTape a b 228 = b := rfl
  simp only [code,margin,priceHist,e,l,q,mul_sub]
/-- Realize arbitrary dimensional differences by choosing one positive price scale. -/
def scaleFor (m : M) := 1+4*(|m.1|+|m.2|)
theorem scalePos (m : M) : 0<scaleFor m := by unfold scaleFor; linarith [abs_nonneg m.1, abs_nonneg m.2]
private theorem inBand (x r : ℚ) (hr : 0<r) (hd : 4*|x|<r) : near (32+x/r) := by
  have lo : -(1/4:ℚ)<x/r := (lt_div_iff₀ hr).mpr (by linarith [neg_abs_le x])
  have hi : x/r<(1/4:ℚ) := (div_lt_iff₀ hr).mpr (by linarith [le_abs_self x])
  exact ⟨by linarith,by linarith⟩
def realize (m : M) : Hist := priceHist (scaleFor m) (32+m.1/scaleFor m) (32+m.2/scaleFor m)
  (scalePos m) (inBand _ _ (scalePos m) (by unfold scaleFor; linarith [abs_nonneg m.2]))
  (inBand _ _ (scalePos m) (by unfold scaleFor; linarith [abs_nonneg m.1]))
theorem rightInverse (m : M) : code (realize m) = m := by
  have h := (scalePos m).ne'
  rw [realize,priceCode]; apply Prod.ext <;> dsimp <;> field_simp <;> ring
theorem upBit (h : Hist) : up (code h)=true ↔ strict h.val := by simp [up,code,margin,strict,sub_pos]
theorem nativeSig (h : Hist) : sig h.val = if up (code h) then Multi.Fast.tall else Multi.Fast.short := by
  simp only [Result.rubric h.property,upBit]
def ended (v : Multi.Tape) :=
  let xs := times.map v
  ChanLab.Fin.Xidx.branch (ChanLab.Fin.Xidx.parse xs) (ChanLab.Fin.Xidx.stop xs .ended)
def tag (b : Bool) : Option Chan.Defs.Order.RelPos := if b then some .separatedUp else some .expansionUp
attribute [local irreducible] Multi.Fast.tall Multi.Fast.short
theorem fullRead (h : Hist) : br h.val = tag (up (code h)) := by simp only [coneBranch h.property,tag,upBit]
theorem endedRead (h : Hist) : ended h.val = tag (up (code h)) := by
  have a : Multi.Fast.tall = Multi.Fast.explicitU := by unfold Multi.Fast.tall; exact Multi.Fast.s2565_2565
  have b : Multi.Fast.short = Multi.Fast.explicitE := by unfold Multi.Fast.short; exact Multi.Fast.s2555_2570
  have e : ended h.val = (sig h.val).ended.branch := (QSC.native_ended_branch _).symm
  rw [e,nativeSig,a,b]; cases up (code h) <;> rfl
end CQ
