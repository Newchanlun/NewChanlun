import Inputs
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower ChanLab.Signal
namespace R2.Whole.Cases
set_option maxHeartbeats 8000000
set_option maxRecDepth 60000
def pattern : List Int := [100,102,94,99,97,99,97,98,91,93,91,94,86,88,86,90,85,86,83,85,79,83]
def pieces (a b : Int) (double : Bool) : List Nat :=
  let t:=if double then pattern else pattern.take 12
  let mult:=if double then 6 else 17
  t.tail.map fun p=>(5000+102*a+mult*(b-a)*(100-p)).toNat
def shape : List Int := [0,1,0,3,2,4,0,1]
def rawPts := [(5000+102*shape.headD 0).toNat] ++ ((shape.zip shape.tail).zipIdx.flatMap fun ((a,b),i)=>pieces a b (i=0))
def sx := prices rawPts
def low : Stage Nat := ⟨sx,List.range (sx.length+1)⟩
def frozen0 : List Nat := [0,11,21,32,43,54,65,76,87]
def expected : List Nat := [0,21,32,43,54,65,76,87]
/-- 候选账给相对子块的窗坐标，窗口和覆盖在当前段列表上重建。 -/
def exactWindows (xs : List (Seg Nat)) (k a b : Nat) : Option (List (Center Nat)) :=
    (if k=1 then [(2,5)] else if b-a=10 then [(1,5),(7,10)] else [(3,6),(8,11)]).mapM
       (fun (i,j)=>Center.window? xs (a+i) (a+j))
def fixedRun (k : Nat) (s : Stage Nat) (ms : List Nat) := do
  let zss ← (ms.zip ms.tail).mapM fun (a,b)=>exactWindows s.items k a b
  decompose (bookOracle s.items ms (some zss)) (ms.length-1)
def stepReport (k : Nat) (s : Stage Nat) (ms : List Nat) :=
    (fixedRun k s ms).map (fun (_,fs)=>(marksOut fs,(kindsOut fs).map code))
def step (k : Nat) (s : Stage Nat) : Option (Stage Nat) := do
  let (_,fs) ← fixedRun k s (marks nine k s.items)
  (s.ascend .firstSegment ((marksOut fs).map (fun i=>s.raw[i]?.getD 0))).map Prod.snd
theorem lowConfirmed : marks nine 0 low.items=frozen0 := by decide +kernel
theorem lowGeometry : sx.length=87 ∧ sx.IsChain (fun a b=>a.dir≠b.dir ∧ a.exit=b.entry) ∧
    sx.all (fun a=>a.priceDir?.isSome)=true := by decide +kernel
theorem lowResult : stepReport 0 low frozen0=some (expected,[1,2,1,2,1,2,1]) := by decide +kernel
def u : Stage Nat := ((low.ascend .firstSegment expected).get (by decide +kernel)).2
theorem edgeUsed : step 0 low=some u := by
  unfold step;rw [lowConfirmed]
  have h:=lowResult;unfold stepReport at h
  cases eq : fixedRun 0 low frozen0 with
  | none=>simp [eq] at h
  | some p=>
    obtain ⟨ix,fs⟩:=p
    simp [eq] at h
    change (low.ascend .firstSegment ((marksOut fs).map (fun i=>low.raw[i]?.getD 0))).map Prod.snd=some u
    rw [h.1,show (expected.map (fun i=>low.raw[i]?.getD 0))=expected by decide +kernel]
    exact Option.map_eq_some_iff.mpr ⟨_,(Option.some_get _).symm,rfl⟩
theorem highResult : u.raw=expected ∧ marks nine 1 u.items=[0,7] ∧
    stepReport 1 u [0,7]=some ([0,7],[0]) ∧
    (step 1 u).map (fun s=>(s.raw,s.items.map (fun q=>(q.entry,q.exit))))=some ([0,87],[(5000,5102)]) := by decide +kernel
/-- 所冻结的不只是窗下标；每张子账独自在其原子规则区间上也是有类型的真实 Finished。 -/
def checkedAt (k : Nat) (s : Stage Nat) (ms : List Nat) :=
  (ms.zip ms.tail).all fun (a,b)=>((exactWindows s.items k a b).bind (prescribed s.items a b)).isSome
theorem checkedChildren : checkedAt 0 low (marks nine 0 low.items)=true ∧
    checkedAt 1 u (marks nine 1 u.items)=true := by
  rw [lowConfirmed,highResult.2.1];decide +kernel
theorem twoLevels : ((step 0 low).bind (step 1)).map (fun s=>(s.raw,s.items.map (fun q=>(q.entry,q.exit)))) =
    some ([0,87],[(5000,5102)]) := by rw [edgeUsed];exact highResult.2.2.2
#print axioms lowConfirmed
#print axioms lowResult
#print axioms checkedChildren
#print axioms highResult
#print axioms twoLevels
end R2.Whole.Cases
