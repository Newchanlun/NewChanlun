import GridTicks
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level R2.CanonDeep R2.StreamDepth
namespace R2.GridDepth
private theorem snoc {d:Nat} {s t u:Stage ℚ} (h:Through d s t)
 (last:CertifiedStep t u) : Through (d+1) s u := by
 induction h with
 | zero s=>exact Through.succ last (Through.zero _)
 | succ st _ ih=>exact Through.succ st (ih last)
private theorem top_nonempty {s t:Stage ℚ} {raw lc:List Nat} (ce:CertifiedAt s t raw lc) : t.items≠[] := by
 obtain ⟨bs,_,ch,_,eq,_⟩:=ce
 intro h
 have hn:=congrArg List.length eq
 simp [h] at hn
 exact ch.1 (by simpa using hn)

/-- 对照通用流 labelsAt：k 次升层之后，当前行又给出一轮真实的全块趋势证书；
总共 d=k+1 轮，严格封口叶还贡献一格。 -/
theorem publishedRow {G k:Nat} {p:Fin G→ℚ} (hp:StrictMono p) {h:List ℚ}
 (hg:∀ v∈h,∃ i,p i=v) {s t:Stage ℚ} {raw lc:List Nat}
 (th:Through k (Stage.bottom (closedTicks h)) s) (ce:CertifiedAt s t raw lc) :
 2^(k+2)≤G ∧ k+2≤G.log2 :=
 tickDepth p hp hg (snoc th ⟨raw,lc,ce⟩) (top_nonempty ce)

/-- 即便每层可换一个有限样本，只要全程固定同一组格点，全覆盖趋势证书也不能无界。 -/
theorem not_every_depth {G:Nat} {p:Fin G→ℚ} (hp:StrictMono p) :
 ¬(∀ k:Nat,∃ h:List ℚ,(∀ v∈h,∃ i,p i=v) ∧ ∃ s t:Stage ℚ,∃ raw lc:List Nat,
 Through k (Stage.bottom (closedTicks h)) s ∧ CertifiedAt s t raw lc) := by
 intro every
 obtain ⟨_,hg,_,_,_,_,th,ce⟩:=every G.log2
 have h: G.log2+2≤G.log2 := (publishedRow hp hg th ce).2
 omega

example : (101:Nat).log2=6 ∧ 2^7>101 := by decide
#print axioms publishedRow
#print axioms not_every_depth
end R2.GridDepth
