import ADHistory
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND R2.Delayed R2.Whole R2.WholeDeep R2.LivePair
namespace R2.AllDepth

private def label : Option TrendKind → String
  | some .uptrend => "涨"
  | some .downtrend => "跌"
  | some .consolidation => "盘整"
  | none => "无"

private def readBook {xs : List (Seg ℚ)} (f : Finished xs) :=
  (f.first,f.stop,label (classifyTrend f),f.centers.map Center.start)

/-- 直接执行同一第三层局部输入上的原函数；flow/currentNext 证明该输入就是当拍实收的 stage。 -/
def thirdProbe (m : Nat) :=
  let s:=row 2 m 441
  let ms:=R2.Whole.marks rule 2 s.items
  (m,ms, (netBank s.items ms).map (List.map readBook),
    (result 2 s).map fun v=>(v.1,v.2.map readBook),
    publishAt s 2 (ms.length-3),offer 2 s)

#eval thirdProbe 30
#eval thirdProbe 31
#eval thirdProbe 42
-- 真实底层逐笔入口；另列全史计数是 bookExact 导出的精确读数，避免重跑指数规模搜索。
#eval book theTick 33 0
#eval ([32,33,54,453,662,663,894,1104,9483,13892,13893,18744,23154,291723] : List Nat).map
  (fun q=>(q,count q 1,count q 2,count q 3,count q 4))

theorem clocks123 (n : Nat) :
    deadline 1 n=21*n+12 ∧ deadline 2 n=441*n+222 ∧ deadline 3 n=9261*n+4632 := by
  refine ⟨?_,?_,?_⟩
  · change 21*n+10+2=21*n+12;omega
  · change 21*(21*n+10)+10+2=441*n+222;omega
  · change 21*(21*(21*n+10)+10)+10+2=9261*n+4632;omega

/-- 这个外部消费者同时约束三个不同结论：路径存在、档案存在、账本实返。 -/
theorem consume (k i q : Nat) :
    let T:=21^(k+1)*(i+1)+(21^(k+1)-1)/2+2
    (could q k (i+1) ↔ T≤q) ∧ (i<(book theTick q k).length ↔ T≤q) ∧
    (T≤q → ∃ s, current theTick q k=some s ∧ OnBooks s k i) := by
  intro T
  have read := firstProposal q k i
  have saved := firstArchive q k i
  rw [clockClosed] at read saved
  refine ⟨read,saved,?_⟩
  intro time; obtain ⟨s,hit,real,_⟩:=allBooks q k i (saved.2 time)
  exact ⟨s,hit,real⟩

#print axioms consume
#print axioms atRelease
#print axioms closedCount
#print axioms rawCap
#print axioms thirdObject
#print axioms allBooks
#print axioms flow
#print axioms baseAgrees
#print axioms secondAgrees
#print axioms liveLift
#print axioms causal
#print axioms samePush
#print axioms finiteBook
#print axioms currentArchivePrefix
#print axioms growing
#print axioms repeatInput
#print axioms reread
end R2.AllDepth
