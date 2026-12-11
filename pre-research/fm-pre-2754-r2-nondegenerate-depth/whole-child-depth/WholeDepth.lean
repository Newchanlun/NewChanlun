import NetBank
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower ChanLab.Tower
open R2.CanonDeep R2.StreamDepth R2.UniversalStream
namespace R2.WholeDeep

theorem stageRow (t n h k : Nat) (hn:0<n) (hh:0<h) :
  let s:=st (edge t) (9*n) h
  let ms:=R2.Whole.marks rule k s.items
  ∃ fs:List (Finished s.items), netBank s.items ms=some fs ∧ fs.length=n ∧
    result k s=some (allEnd 0 n,fs) ∧ Aligned ms fs ∧
    ms=marks n 9 ∧ R2.Whole.marksOut fs=ms ∧
    s.ascend .firstSegment (marks n (9*h))=some (ms,st (edge (t+1)) n (9*h)) ∧
    rise k s=some (st (edge (t+1)) n (9*h)) := by
  intro s ms
  obtain ⟨fs,bounds,nb,len,align,ends⟩:=readCells t n h k hn hh
  have de:=parentDecomp align
  have ml : ms.length-1=fs.length:=by rw [align.len];omega
  have re : result k s=some (allEnd 0 n,fs) := by
    change (do let f ← netBank s.items ms;R2.Whole.decompose (fixedF s.items ms f) (ms.length-1))=_
    rw [nb,ml]
    change R2.Whole.decompose (fixedF s.items ms fs) fs.length=some (allEnd 0 n,fs)
    rw [de,len]
  have ge : s.ascend .firstSegment (marks n (9*h))=some (ms,st (edge (t+1)) n (9*h)) := by
    change ms=marks n 9 at bounds
    rw [bounds];dsimp [s];rw [self t];exact ascendRow _ hn hh (strict _ _)
  have raw : marks n (9*h)=ms.map (fun i=>s.raw[i]?.getD 0) := (ascend_info _ _ _ _ ge).2
  refine ⟨fs,nb,len,re,align,bounds,ends,ge,?_⟩
  unfold rise;rw [re]
  change (s.ascend .firstSegment ((R2.Whole.marksOut fs).map _)).map Prod.snd=_
  rw [ends,←raw,ge];rfl

def go (d k:Nat) (s:Stage ℚ) : Option (Stage ℚ) := match d with
  | 0=>some s
  | u+1=>(rise k s).bind (go u (k+1))

theorem travel (d t N h k : Nat) (hn:0<N) (hh:0<h) :
    go d k (st (edge t) (9^d*N) h)=some (st (edge (t+d)) N (9^d*h)) := by
  induction d generalizing t h k with
  | zero=>simp [go]
  | succ d ih=>
    have fit : 9^(d+1)*N=9*(9^d*N) := by ring
    have nn : 0<9^d*N :=Nat.mul_pos (by positivity) hn
    obtain ⟨_,_,_,_,_,_,_,_,r⟩:=stageRow t (9^d*N) h k nn hh
    rw [fit,go,r];dsimp only [Option.bind_some]
    rw [ih (t+1) (9*h) (k+1) (by omega)]
    rw [show t+1+d=t+(d+1) by omega,show 9^d*(9*h)=9^(d+1)*h by ring]

/-- 同一 x，无目标层输入。达到各层的整块里程碑时，读出的每个父块恰含一个完整已确认子块。 -/
theorem oneMarket (k N : Nat) (hn:0<N) :
  let b:=Stage.bottom (base (clock k N))
  let s:=st (edge k) (9*N) (9^k)
  let ms:=R2.Whole.marks rule k s.items
  go k 0 b=some s ∧ go (k+1) 0 b=some (st (edge (k+1)) N (width k)) ∧
  ∃ fs:List (Finished s.items),result k s=some (allEnd 0 N,fs) ∧ fs.length=N ∧
    ms=marks N 9 ∧ R2.Whole.marksOut fs=ms ∧ Aligned ms fs ∧
    s.ascend .firstSegment (marks N (width k))=some (ms,st (edge (k+1)) N (width k)) ∧
    ∀ j (hj:j<fs.length),classifyTrend fs[j]=some (flag j) := by
  intro b s ms
  have eb : b=st (edge 0) (width k*N) 1:=bottomAt k N
  have wid:width k=9*9^k:=by simp [width,pow_succ,Nat.mul_comm]
  have one : go k 0 b=some s := by
    rw [eb,wid,show 9*9^k*N=9^k*(9*N) by ring]
    simpa [s] using travel k 0 (9*N) 1 0 (by omega) (by decide)
  have last : go (k+1) 0 b=some (st (edge (k+1)) N (width k)) := by
    rw [eb];simpa [width] using travel (k+1) 0 N 1 0 hn (by decide)
  obtain ⟨fs,_,len,res,a,m,e,g,_⟩:=stageRow k N (9^k) k hn (by positivity)
  exact ⟨one,last,fs,res,len,m,e,a,wid.symm ▸ g,a.kind⟩

/-- 没有已确认子块时只返回空分割，真实升层不发生。 -/
theorem emptyStops (k:Nat) (s:Stage ℚ) (e:confirmedRow rule k s.items=[]) :
    result k s=some ([],[]) ∧ rise k s=none := by
  have m:R2.Whole.marks rule k s.items=[0]:=congrArg (List.cons 0) e
  have r:result k s=some ([],[]) := by simp [result,m,netBank,R2.Whole.decompose,R2.Whole.solve,R2.Whole.chart,R2.Whole.books]
  refine ⟨r,?_⟩;simp [rise,r,R2.Whole.marksOut,Stage.ascend]
#print axioms oneMarket
#print axioms stageRow
#print axioms emptyStops
end R2.WholeDeep
