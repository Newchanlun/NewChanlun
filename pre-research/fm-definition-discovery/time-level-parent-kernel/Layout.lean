import Path
namespace KernelBridge
open Cross Reach Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level ChanLab.Tower
open Chan.Proofs.InterfaceLaws
structure Group where
  leaves : List S
  skip : Nat
  pivot : Q
  band : Q × Q

def val (v : S) := (v.range.lo,v.range.hi)
def envelope : List S → Option (Q × Q)
 | [] => none
 | a::tail => let r := hullInterval a.range (tail.map Seg.range); some (r.lo,r.hi)

structure Fits (g : Group) : Prop where
  short : g.skip=0 ∨ g.skip=1
  len : g.leaves.length=g.skip+9
  gap : ∀ (_ : g.skip=1) (h : 2<g.leaves.length),
    (g.leaves[0]'(by omega)).range.hi < (g.leaves[2]'h).range.lo
  shared : ∀ v ∈ g.leaves.drop g.skip, v.range.lo ≤ g.pivot ∧ g.pivot ≤ v.range.hi
  value : envelope g.leaves = some g.band

def full (gs : List Group) := gs.flatMap Group.leaves
def ends (i : Nat) : List Group → List Nat
 | [] => []
 | g::gs => let j := i+g.leaves.length; j :: ends j gs

private theorem localget (pre xs post : List S) {r : Nat} (hr : r<xs.length) :
    ((pre++xs++post)[pre.length+r]'(by simp;omega)) = xs[r] := by
  simp [List.append_assoc,List.getElem_append_right,List.getElem_append_left,hr]

private def sign (pre post : List S) (g : Group) (h : Fits g) :
    Tile (pre++g.leaves++post) pre.length (pre.length+g.leaves.length) := by
  have sl:=h.short
  have ln:=h.len
  refine ⟨pre.length+g.skip,by omega,by omega,by simp,?_,g.pivot,?_⟩
  · intro lt _
    have eq : g.skip=1 := by omega
    have a := localget pre g.leaves post (r:=0) (by omega)
    have c := localget pre g.leaves post (r:=2) (by omega)
    simpa only [Nat.add_zero] using a ▸ (show _ from c ▸ h.gap eq (by omega))
  · intro u hu hj
    let r := u-pre.length
    have rr : pre.length+r=u := by dsimp [r];omega
    have hr : r<g.leaves.length := by dsimp [r];omega
    have sr : g.skip ≤ r := by dsimp [r];omega
    have mem : g.leaves[r] ∈ g.leaves.drop g.skip := by
      let d := r-g.skip
      have hd : d<(g.leaves.drop g.skip).length := by simp [d];omega
      have hm := List.getElem_mem hd
      simpa only [List.getElem_drop,show g.skip+d=r by dsimp [d];omega] using hm
    have eq := localget pre g.leaves post hr
    simp only [rr] at eq
    rw [eq]
    exact h.shared _ mem

private theorem one_coarse (pre post : List S) (g : Group) (h : Fits g) :
    ∃ v, BlockRule.coarsen (pre++g.leaves++post) pre.length (pre.length+g.leaves.length)
      .firstSegment = some v ∧ val v = g.band := by
  have ln:=h.len
  have lt : pre.length < pre.length+g.leaves.length := by omega
  have le : pre.length+g.leaves.length ≤ (pre++g.leaves++post).length := by simp
  have extract : (pre++g.leaves++post).extract pre.length (pre.length+g.leaves.length) = g.leaves := by
    simp [List.extract,List.append_assoc]
  unfold BlockRule.coarsen
  simp only [lt,le,and_self,↓reduceIte,extract]
  have hv:=h.value
  cases he : g.leaves with
  | nil => simp [he] at ln
  | cons a rest =>
    simp only [he,envelope,Option.some.injEq] at hv
    exact ⟨_,rfl,hv⟩

/-- 由各真实子串的本地守卫一次得到原始切点、原生粗化和父价域。 -/
theorem layout (pre : List S) (gs : List Group) (ok : ∀ g ∈ gs, Fits g) :
    ∃ bs : List S, Tiling (pre++full gs) pre.length (ends pre.length gs) ∧
      (rowBlockPairs pre.length (ends pre.length gs)).mapM
        (fun ij => BlockRule.coarsen (pre++full gs) ij.1 ij.2 .firstSegment) = some bs ∧
      bs.map val = gs.map Group.band := by
  induction gs generalizing pre with
  | nil => exact ⟨[],by simpa [full,ends] using (Tiling.stop (xs:=pre)),rfl,rfl⟩
  | cons g gs ih =>
    have hg := ok g (by simp)
    obtain ⟨bs,t,cs,b⟩ := ih (pre++g.leaves) (fun a ha => ok a (by simp [ha]))
    obtain ⟨v,co,vb⟩ := one_coarse pre (full gs) g hg
    have sg := sign pre (full gs) g hg
    change ∃ bs, Tiling (pre++(g.leaves++full gs)) pre.length _ ∧ _
    simp only [← List.append_assoc,ends]
    simp only [List.length_append] at t cs
    have fc : pre++full (g::gs) = pre++g.leaves++full gs := (List.append_assoc ..).symm
    exact ⟨v::bs,Tiling.step sg t,by simp only [fc,rowBlockPairs,List.mapM_cons,co,cs];rfl,by simp [vb,b]⟩
end KernelBridge
