module

public import Chan.Defs.Base.Instance
public import Chan.Defs.Level.CleanSplit
public import Chan.Proofs.CanonicalTowerHistory

/-!
# #2630 B-26、B-29、B-32：同一输入上的基底和进位规则对照
-/

@[expose] public section

namespace Chan.Audit.Separation.Fm84BasesAndRules

open Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level Chan.Defs.Order

def bars : List (Bar Nat) :=
  ([0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List Nat).map fun p => ⟨p,p,le_rfl⟩

def segments := (segmentBase (P := Nat) ⟨.up⟩).build bars
def fractals := (fractalDirectBase (P := Nat) ⟨.up⟩).build bars
def carry := carryNineRule CarryNineParams.default

/-- B-26、B-29：同一串十二根点值 K 线，线段基底为空，分型直连有九段；
同用默认九段规则，分型基底可从零点确认首块，线段基底没有候选。不比较跨基底的深度序。 -/
theorem differentBasesDifferentFirstLayer :
    segments.seq.items.length = 0 ∧ fractals.seq.items.length = 9 ∧
    carry.ends 0 segments.seq.items [] 0 = [] ∧
    carry.confirmed 0 fractals.seq.items [] 0 9 = true := by decide +kernel

def segmentsTower : LevelTower carry .firstSegment segments.seq :=
  Chan.Proofs.CanonicalTower.emptyTower carry .firstSegment segments.seq

def fractalRow : CutChain fractals.seq.items.length :=
  ⟨[0,9], by decide +kernel, by decide +kernel, by decide +kernel⟩

def fractalTower : LevelTower carry .firstSegment fractals.seq :=
  Chan.Proofs.CanonicalTower.History.mkOneRowTower carry .firstSegment fractals.seq
    fractalRow (by decide +kernel) (by decide +kernel)

/-- B-26：两座塔均通过合法性和局部规范性检查，线段基底深度为 0，分型直连基底深度为 1。
结论只比较这两次输出的行数，不把异类级别判成同一类型。 -/
theorem differentBasesDifferentDepth :
    ValidDecomp segmentsTower = true ∧ IsLocalCanonical segmentsTower = true ∧
    ValidDecomp fractalTower = true ∧ IsLocalCanonical fractalTower = true ∧
    segmentsTower.cuts.length = 0 ∧ fractalTower.cuts.length = 1 := by decide +kernel

/-- B-29、B-32：在同一分型直连底层，默认九段与洁净三分的占优首块尾分别为 9 与 3。
此处只读首块，同规则内唯一性和不同规则的优劣另议。 -/
theorem differentRulesDifferentFirstCut :
    carry.preferred 0 fractals.seq.items [] 0 9 = true ∧
    carry.preferred 0 fractals.seq.items [] 0 3 = false ∧
    cleanSplitRule.preferred 0 fractals.seq.items [] 0 9 = false ∧
    cleanSplitRule.preferred 0 fractals.seq.items [] 0 3 = true := by decide +kernel

end Chan.Audit.Separation.Fm84BasesAndRules
