module

public import Chan.Defs.Base.Pen
public import Chan.Defs.Path.History
import Mathlib.Data.List.Infix

/-!
# 原始 K 线、分型与笔的逐前缀精化（#2756）

只把已经落定的分型送进持久折栈。读数时临时加入末窗口，按当前分型表做主干要求的
全局饱和修补。折栈回溯、列表遍历与饱和修补都没有固定工作量上界的承诺。
-/

@[expose] public section

namespace Chan.Exec

open Chan.Defs.Path

universe u v w

section Framework

variable {A : Type u} {B : Type v}

/-- 纯函数增量机（经典 Moore 机，单步不读位置）。需要原始下标的执行体在状态里自带计数器。 -/
structure Machine (A : Type u) (B : Type v) where
  State : Type w
  init : State
  step : State → A → State
  read : State → B

/-- 从初值吃进整段历史。 -/
def Machine.run (m : Machine.{u, v, w} A B) (h : History A) : m.State := h.foldl m.step m.init

/-- 增量读数。 -/
def Machine.eval (m : Machine.{u, v, w} A B) (h : History A) : B := m.read (m.run h)

/-- 在任一有限历史上，增量读数等于批量重算。 -/
def Refines (m : Machine.{u, v, w} A B) (batch : History A → B) : Prop :=
  ∀ h, m.eval h = batch h


/-- 从给定状态开始，包含初始读数；每根输入只推进一步。 -/
def Machine.scanFrom (m : Machine.{u, v, w} A B) : m.State → List A → List B
  | s, [] => [m.read s]
  | s, a :: xs => m.read s :: m.scanFrom (m.step s a) xs

/-- 逐步扫描与在各前缀上分别折叠的读数逐项一致。 -/
theorem Machine.scanFrom_eq (m : Machine.{u, v, w} A B) (s : m.State) (xs : List A) :
    m.scanFrom s xs = xs.inits.map (fun p => m.read (p.foldl m.step s)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [Machine.scanFrom, List.inits_cons, List.map_cons, List.map_map]
    exact congrArg (m.read s :: ·) (ih (m.step s a))

end Framework
end Chan.Exec
namespace Chan.Exec

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path

universe u

section Layers

variable {P : Type u} [LinearOrder P]

/-- 包含处理执行体状态：已落定部分（逆序）、待定末根、当前合并方向、已到达根数。 -/
structure KlineState (P : Type u) [LinearOrder P] where
  doneRev : List (MergedBar P)
  pending : Option (MergedBar P)
  dir : Dir
  count : Nat

/-- 初值：开头方向由策略给定。 -/
def KlineState.init (policy : InitIncludePolicy) : KlineState P := ⟨[], none, policy.initial, 0⟩

/-- 单步：只拿待定末根与新根比较，与 `klineNormalize.loop` 逐步对应。 -/
def KlineState.step (s : KlineState P) (b : Bar P) : KlineState P :=
  match s.pending with
  | none => ⟨s.doneRev, some (MergedBar.singleton b s.count), s.dir, s.count + 1⟩
  | some a =>
    let next := MergedBar.singleton b s.count
    if hasInclusion a.range b then ⟨s.doneRev, some (mergePair s.dir a next), s.dir, s.count + 1⟩
    else ⟨a :: s.doneRev, some next, if a.range.hi < b.hi then .up else .down, s.count + 1⟩

/-- 读数：已落定部分接待定末根。 -/
def KlineState.read (s : KlineState P) : List (MergedBar P) :=
  match s.pending with
  | none => []
  | some a => (a :: s.doneRev).reverse

/-- 包含处理执行体。 -/
def klineMachine (policy : InitIncludePolicy) : Machine.{u, u, u} (Bar P) (List (MergedBar P)) where
  State := KlineState P
  init := KlineState.init policy
  step := KlineState.step
  read := KlineState.read

/-- K 线层精化：包含处理执行体在每个前缀上等于 `klineNormalize`。 -/
theorem klineMachine_refines (policy : InitIncludePolicy) :
    Refines (klineMachine (P := P) policy) (klineNormalize policy) := by
  have loop_eq : ∀ (xs : List (Bar P)) (i : Nat) (dir : Dir) (doneRev : List (MergedBar P))
      (a : MergedBar P),
      KlineState.read (xs.foldl KlineState.step (⟨doneRev, some a, dir, i⟩ : KlineState P)) =
        klineNormalize.loop i dir doneRev a xs := by
    intro xs
    induction xs with
    | nil => intro i dir doneRev a; simp [KlineState.read, klineNormalize.loop]
    | cons b bs ih =>
      intro i dir doneRev a
      simp only [List.foldl_cons, KlineState.step, klineNormalize.loop]
      split_ifs <;> exact ih _ _ _ _
  intro h
  cases h with
  | nil => rfl
  | cons y ys => exact loop_eq ys 1 policy.initial [] (MergedBar.singleton y 0)

/-- 末三根合并 K 线上的窗口分型（至多一个）；`i` 为左根在合并序列中的下标。复用主干扫描器。 -/
def window3 (i : Nat) (a b c : MergedBar P) : List (LocalFractal P) := scanFractalsFrom i [a, b, c]

/-- 分型执行体状态：包含处理状态与右翼已落定的分型（逆序）。 -/
structure FractalState (P : Type u) [LinearOrder P] where
  kline : KlineState P
  settledRev : List (LocalFractal P)

/-- 初值。 -/
def FractalState.init (policy : InitIncludePolicy) : FractalState P := ⟨KlineState.init policy, []⟩

/-- 单步：旧待定根刚落定时，以它为右翼的窗口从此不变，并入已落定分型。 -/
def FractalState.step (s : FractalState P) (b : Bar P) : FractalState P :=
  let k' := s.kline.step b
  if k'.doneRev.length = s.kline.doneRev.length + 1 then
    match k'.doneRev with
    | c :: b' :: a :: _ => ⟨k', (window3 (k'.doneRev.length - 3) a b' c).reverse ++ s.settledRev⟩
    | _ => ⟨k', s.settledRev⟩
  else ⟨k', s.settledRev⟩

/-- 读数：已落定分型接末窗口（右翼为待定根）。 -/
def FractalState.read (s : FractalState P) : List (LocalFractal P) :=
  let bars := s.kline.read
  s.settledRev.reverse ++
    match bars.reverse with
    | c :: b :: a :: _ => window3 (bars.length - 3) a b c
    | _ => []

/-- 分型执行体。 -/
def fractalMachine (policy : InitIncludePolicy) : Machine.{u, u, u} (Bar P) (List (LocalFractal P)) where
  State := FractalState P
  init := FractalState.init policy
  step := FractalState.step
  read := FractalState.read
/-- 笔执行参数：笔规则与破平策略。执行体对二者参数化。 -/
structure PenExecParams where
  rule : PenRule
  tie : PenTiePolicy
  deriving DecidableEq

/-- 笔执行体状态：分型状态、已落定分型上的在线折栈（`penPivots.stepPivots` 的左折）与已并入个数。 -/
structure PenState (P : Type u) [LinearOrder P] where
  fractal : FractalState P
  stack : List (PenPivotCluster P)
  folded : Nat

/-- 初值。 -/
def PenState.init (policy : InitIncludePolicy) : PenState P := ⟨FractalState.init policy, [], 0⟩

/-- 单步：只把新落定的分型并入折栈。连边只读两端中心之间的合并 K 线（`validPenPair_congr_take`）。 -/
def PenState.step (p : PenExecParams) (s : PenState P) (b : Bar P) : PenState P :=
  let f' := s.fractal.step b
  let bars := f'.kline.read
  let edge := fun y z => decide (ValidPenPair p.rule bars y z)
  let fresh := (f'.settledRev.take (f'.settledRev.length - s.folded)).reverse
  ⟨f', fresh.foldl (penPivots.stepPivots edge) s.stack, f'.settledRev.length⟩

/-- 端点读数：末窗口分型临时并栈，取锚链后做全局饱和修补（与 `penPivots` 同一燃料）。
本层有两处非局部环节：全局饱和修补，以及折栈回溯。 -/
def PenState.pivots (p : PenExecParams) (s : PenState P) : List (LocalFractal P) :=
  let bars := s.fractal.kline.read
  let allPivots := s.fractal.read
  let edge := fun y z => decide (ValidPenPair p.rule bars y z)
  let stack := (allPivots.drop s.folded).foldl (penPivots.stepPivots edge) s.stack
  let anchor := stack.head?.map (fun c => (c.first.1 :: c.first.2).reverse)
  penPivots.saturatePivots p.tie edge allPivots (2 * allPivots.length ^ 2 + 1) (anchor.getD [])

/-- 笔读数。 -/
def PenState.read (p : PenExecParams) (s : PenState P) : List (Pen P) :=
  match s.pivots p with
  | [] => []
  | f :: fs => connectPivots ⟨f, none, by simp⟩ fs

/-- 笔执行体。 -/
def penMachine (policy : InitIncludePolicy) (p : PenExecParams) :
    Machine.{u, u, u} (Bar P) (List (Pen P)) where
  State := PenState P
  init := PenState.init policy
  step := PenState.step p
  read := PenState.read p

end Layers
end Chan.Exec

open Chan.Defs Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path
namespace Chan.Exec
universe u
variable {P:Type u} [LinearOrder P]
def endWindow (rev:List (MergedBar P)) : List (LocalFractal P) :=
 match rev with
 | c::b::a::_=>window3 (rev.length-3) a b c
 | _=>[]
theorem scanHead (i:Nat) (a b c:MergedBar P) (t:List (MergedBar P)):
 scanFractalsFrom i (a::b::c::t)=window3 i a b c++scanFractalsFrom (i+1) (b::c::t):=by
 simp only [scanFractalsFrom,window3]
 split <;> rfl
theorem appendWindow (i:Nat) (pref:List (MergedBar P)) (a b c:MergedBar P):
 scanFractalsFrom i (pref++[a,b,c])=scanFractalsFrom i (pref++[a,b])++window3 (i+pref.length) a b c:=by
 induction pref generalizing i with
 | nil=>simp [window3,scanFractalsFrom]
 | cons p pref ih=>
   have recur:=ih (i+1)
   cases pref with
   | nil=>simp only [List.cons_append,List.nil_append,List.length_cons,List.length_nil] at *
          rw [scanHead i p a b [c],scanHead i p a b []];simp [window3,scanFractalsFrom]
   | cons z tail=>
     cases tail with
     | nil=>simp only [List.cons_append,List.nil_append,List.length_cons,List.length_nil] at *
            rw [scanHead i p z a [b,c],scanHead i p z a [b],recur,List.append_assoc]
     | cons w t=>
       simp only [List.cons_append] at *
       rw [scanHead i p z w _,scanHead i p z w _,recur,List.append_assoc]
       simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
theorem scanSnoc (rev:List (MergedBar P)) (b:MergedBar P):
 scanLocalFractals (b::rev).reverse=scanLocalFractals rev.reverse++endWindow (b::rev) := by
 cases rev with
 | nil=>rfl
 | cons a t=>cases t with
   | nil=>rfl
   | cons z p=>
     simpa [scanLocalFractals,endWindow,List.append_assoc] using appendWindow 0 p.reverse z a b
theorem centerBound (i:Nat) (l:List (MergedBar P)) (f:LocalFractal P) (hf:f∈scanFractalsFrom i l):
 f.center<i+l.length := by
 match l with
 | []|[_]|[_,_]=>simp [scanFractalsFrom] at hf
 | a::b::c::t=>
   rw [scanHead] at hf;rcases List.mem_append.mp hf with here|later
   · simp only [window3,scanFractalsFrom] at here
     split at here <;> simp_all [LocalFractal.center]
   · have:=centerBound (i+1) (b::c::t) f later;simp at *;omega
termination_by l.length
end Chan.Exec

open Chan.Defs Chan.Defs.Order Chan.Defs.Base
namespace Chan.Exec
universe u
variable {P:Type u} [LinearOrder P]
theorem validPenPair_congr_take (r : PenRule) (bars₁ bars₂ : List (MergedBar P)) (n : Nat)
    (a b : LocalFractal P) (hpre : bars₁.take n = bars₂.take n) (hb : b.center < n) :
    ValidPenPair r bars₁ a b ↔ ValidPenPair r bars₂ a b := by
 by_cases hi:a.first+3≤b.first
 · have LE:a.center≤b.center:=by dsimp [LocalFractal.center];omega
   have len:a.center+(b.center-a.center+1)≤n:=by omega
   have pre (m:Nat) (hm:m≤n):bars₁.take m=bars₂.take m:=by
     simpa [List.take_take,Nat.min_eq_left hm] using congrArg (List.take m) hpre
   unfold ValidPenPair;rw [List.take_drop,List.take_drop,pre _ len]
 · simp [ValidPenPair,hi]
abbrev Edge (P:Type u) [LinearOrder P] := LocalFractal P→LocalFractal P→Bool
theorem linkRight {e₁ e₂:Edge P} {x:LocalFractal P} (he:∀a,e₁ a x=e₂ a x) (p:Option (PenPivotCluster P)):
 penPivots.linkPivot e₁ p x=penPivots.linkPivot e₂ p x:=by
 cases p <;> simp [penPivots.linkPivot,he]
theorem rewindRight {e₁ e₂:Edge P} {x:LocalFractal P} (he:∀a,e₁ a x=e₂ a x) (s:List (PenPivotCluster P)):
 penPivots.rewindPivots e₁ x s=penPivots.rewindPivots e₂ x s:=by
 match s with
 | []=>rfl
 | [p]=>simp [penPivots.rewindPivots,linkRight he]
 | p::q::t=>simp only [penPivots.rewindPivots,linkRight he,rewindRight he t]
termination_by s.length
theorem foldRight {e₁ e₂:Edge P} (l:List (LocalFractal P)) (s:List (PenPivotCluster P))
 (he:∀x∈l,∀a,e₁ a x=e₂ a x):
 l.foldl (penPivots.stepPivots e₁) s=l.foldl (penPivots.stepPivots e₂) s:=by
 induction l generalizing s with
 | nil=>rfl
 | cons x t ih=>
   have hx:=he x (by simp)
   have eq:penPivots.stepPivots e₁ s x=penPivots.stepPivots e₂ s x:=by
     cases s with
     | nil=>rfl
     | cons a st=>simp only [penPivots.stepPivots,linkRight hx,rewindRight hx]
   simp only [List.foldl_cons,eq]
   exact ih _ (fun y hy=>he y (List.mem_cons_of_mem _ hy))
end Chan.Exec

open Chan.Defs Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path
namespace Chan.Exec
universe u
variable {P:Type u} [LinearOrder P]
def closed (s:KlineState P):=s.doneRev.reverse
def GoodK (s:KlineState P):Prop:=s.pending=none→s.doneRev=[]
def GoodF (s:FractalState P):Prop:=s.settledRev.reverse=scanLocalFractals (closed s.kline) ∧ GoodK s.kline
theorem kChange (k:KlineState P) (b:Bar P):
 (k.step b).doneRev=k.doneRev ∨ ∃a,(k.step b).doneRev=a::k.doneRev := by
 cases p:k.pending with
 | none=>left;simp [KlineState.step,p]
 | some a=>by_cases incl:hasInclusion a.range b
           · left;simp [KlineState.step,p,incl]
           · right;exact ⟨a,by simp [KlineState.step,p,incl]⟩
theorem kFilled (k:KlineState P) (b:Bar P):GoodK (k.step b):=by
 unfold GoodK;cases p:k.pending with
 | none=>simp [KlineState.step,p]
 | some a=>by_cases incl:hasInclusion a.range b <;> simp [KlineState.step,p,incl]
theorem kClosedPrefix (k:KlineState P) (b:Bar P):closed k <+: closed (k.step b):=by
 rcases kChange k b with h|⟨a,h⟩
 · unfold closed;rw [h]
 · unfold closed;rw [h,List.reverse_cons];exact List.prefix_append _ _
theorem kVisible {k:KlineState P} (g:GoodK k):closed k <+: k.read:=by
 cases p:k.pending with
 | none=>simp [KlineState.read,closed,p,g p]
 | some a=>simp [KlineState.read,closed,p]
def newWindows (s:FractalState P) (b:Bar P) :=
 if (s.kline.step b).doneRev.length=s.kline.doneRev.length+1 then endWindow (s.kline.step b).doneRev else []
theorem fChange (s:FractalState P) (b:Bar P):
 s.step b=⟨s.kline.step b,(newWindows s b).reverse++s.settledRev⟩ := by
 simp only [FractalState.step,newWindows]
 split
 · generalize h:(KlineState.step s.kline b).doneRev=l
   cases l with
   | nil=>rfl
   | cons c t=>cases t with
     | nil=>rfl
     | cons y t=>cases t <;> rfl
 · rfl
theorem fGoodStep (s:FractalState P) (b:Bar P) (h:GoodF s):GoodF (s.step b):=by
 rw [fChange];refine ⟨?_,kFilled _ _⟩
 change ((newWindows s b).reverse++s.settledRev).reverse=scanLocalFractals _
 rw [List.reverse_append,List.reverse_reverse,h.1]
 rcases kChange s.kline b with e|⟨a,e⟩
 · simp [newWindows,closed,e]
 · simpa [newWindows,closed,e] using (scanSnoc s.kline.doneRev a).symm
theorem fGoodInit (p:InitIncludePolicy):GoodF (FractalState.init (P:=P) p):=⟨rfl,fun _=>rfl⟩
theorem readTail (s:FractalState P):
 s.read=s.settledRev.reverse++endWindow s.kline.read.reverse := by
 simp only [FractalState.read,endWindow]
 generalize e:s.kline.read=l
 generalize hr:l.reverse=t
 have len:=congrArg List.length hr;simp only [List.length_reverse] at len
 cases t with
 | nil=>rfl
 | cons c t=>cases t with
   | nil=>rfl
   | cons b t=>cases t with
     | nil=>rfl
     | cons a t=>rw [len]
theorem fRead {s:FractalState P} (h:GoodF s):s.read=scanLocalFractals s.kline.read := by
 rw [readTail,h.1]
 cases hk:s.kline.pending with
 | none=>simp [closed,h.2 hk,KlineState.read,hk,endWindow,scanLocalFractals,scanFractalsFrom]
 | some a=>simp only [KlineState.read,hk,List.reverse_reverse,closed];exact (scanSnoc _ _).symm
theorem fRun (p:InitIncludePolicy) (h:List (Bar P)):
 let s:=(fractalMachine p).run h
 s.kline=(klineMachine p).run h ∧ GoodF s := by
 induction h using List.reverseRecOn with
 | nil=>exact ⟨rfl,fGoodInit p⟩
 | append_singleton h b ih=>
   obtain ⟨old,g⟩:=ih
   change _ ∧ _;simp only [Machine.run,List.foldl_append,List.foldl_cons,List.foldl_nil] at old g ⊢
   change ((FractalState.step _ b).kline=KlineState.step _ b) ∧ GoodF (FractalState.step _ b)
   constructor
   · change ((FractalState.step ((fractalMachine p).run h) b).kline)=_
     exact (congrArg FractalState.kline (fChange ((fractalMachine p).run h) b)).trans (congrArg (fun x=>KlineState.step x b) old)
   · exact fGoodStep _ b g
theorem fractalMachine_refines (policy : InitIncludePolicy) :
    Refines (fractalMachine (P := P) policy) (fun h => scanLocalFractals (klineNormalize policy h)) := by
 intro h
 obtain ⟨eq,g⟩:=fRun policy h
 change FractalState.read _=_
 rw [fRead g,eq]
 exact congrArg scanLocalFractals (klineMachine_refines policy h)
end Chan.Exec

open Chan.Defs Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path
namespace Chan.Exec
universe u
variable {P:Type u} [LinearOrder P]
def relation (r:PenRule) (xs:List (MergedBar P)):Edge P:=fun a b=>decide (ValidPenPair r xs a b)
def stackOf (p:PenExecParams) (xs:List (MergedBar P)) (l:List (LocalFractal P)):=
 l.foldl (penPivots.stepPivots (relation p.rule xs)) []
def GoodPen (p:PenExecParams) (s:PenState P):Prop:=
 GoodF s.fractal ∧ s.folded=s.fractal.settledRev.length ∧
 ∀ xs,closed s.fractal.kline <+: xs → s.stack=stackOf p xs s.fractal.settledRev.reverse
theorem pInit (policy:InitIncludePolicy) (p:PenExecParams):GoodPen p (PenState.init (P:=P) policy) :=
 ⟨fGoodInit _,rfl,fun _ _=>rfl⟩
theorem prefixAgree {α:Type u} {c xs ys:List α} (hx:c<+:xs) (hy:c<+:ys):
 xs.take c.length=ys.take c.length:=by
 obtain ⟨a,rfl⟩:=hx;obtain ⟨b,rfl⟩:=hy;simp
theorem pStep (p:PenExecParams) (s:PenState P) (b:Bar P) (h:GoodPen p s):GoodPen p (s.step p b):=by
 obtain ⟨fg,n,stk⟩:=h
 let t:=s.fractal.step b
 let news:=newWindows s.fractal b
 have front:t.settledRev=news.reverse++s.fractal.settledRev:=congrArg FractalState.settledRev (fChange _ _)
 have kg:t.kline=s.fractal.kline.step b:=congrArg FractalState.kline (fChange _ _)
 have ht:GoodF t:=fGoodStep _ b fg
 have rev:t.settledRev.reverse=s.fractal.settledRev.reverse++news:=by rw [front];simp
 have delta:(t.settledRev.take (t.settledRev.length-s.folded)).reverse=news:=by rw [front,n];simp
 change GoodF t ∧ t.settledRev.length=t.settledRev.length ∧ _
 refine ⟨ht,rfl,?_⟩
 intro xs hx
 change closed t.kline<+:xs at hx
 have old:closed s.fractal.kline<+:closed t.kline:=by rw [kg];exact kClosedPrefix _ _
 have agree:=prefixAgree (kVisible ht.2) hx
 change ((t.settledRev.take (t.settledRev.length-s.folded)).reverse).foldl (penPivots.stepPivots (relation p.rule t.kline.read)) s.stack = stackOf p xs t.settledRev.reverse
 rw [delta,rev,stackOf,List.foldl_append,stk xs (old.trans hx)]
 apply foldRight;intro x xm a
 apply decide_eq_decide.mpr
 apply validPenPair_congr_take p.rule _ _ _ a x agree
 have part:x∈s.fractal.settledRev.reverse++news:=List.mem_append_right _ xm
 rw [←rev,ht.1] at part
 simpa using centerBound 0 _ x part
theorem pRead (p:PenExecParams) (s:PenState P) (h:GoodPen p s):s.read p=parsePens p.rule s.fractal.kline.read p.tie:=by
 obtain ⟨fg,n,st⟩:=h
 have seen:=st s.fractal.kline.read (kVisible fg.2)
 have full:=fRead fg
 have tail:s.fractal.read.drop s.folded=endWindow s.fractal.kline.read.reverse:=by
   rw [n,readTail];simp
 have entire:((s.fractal.read.drop s.folded).foldl
       (penPivots.stepPivots (relation p.rule s.fractal.kline.read)) s.stack)=
       stackOf p s.fractal.kline.read s.fractal.read:=by
   rw [tail,seen,readTail];simp only [stackOf,List.foldl_append]
 have piv:s.pivots p=penPivots p.rule s.fractal.kline.read p.tie:=by
   let finish (l:List (LocalFractal P)) (stack:List (PenPivotCluster P)):=
     penPivots.saturatePivots p.tie (relation p.rule s.fractal.kline.read) l (2*l.length^2+1)
       ((stack.head?.map (fun c=>(c.first.1::c.first.2).reverse)).getD [])
   exact congrArg₂ finish full (entire.trans (congrArg (stackOf p s.fractal.kline.read) full))
 unfold PenState.read parsePens;rw [piv];rfl
theorem pRun (policy:InitIncludePolicy) (p:PenExecParams) (h:List (Bar P)):
 let s:=(penMachine policy p).run h
 s.fractal=(fractalMachine policy).run h ∧ GoodPen p s := by
 induction h using List.reverseRecOn with
 | nil=>exact ⟨rfl,pInit ..⟩
 | append_singleton h b ih=>
   obtain ⟨old,g⟩:=ih
   simp only [Machine.run,List.foldl_append,List.foldl_cons,List.foldl_nil] at old g ⊢
   constructor
   · exact congrArg (fun t:FractalState P=>t.step b) old
   · exact pStep p _ b g
theorem penMachine_refines (policy : InitIncludePolicy) (p : PenExecParams) :
    Refines (penMachine (P := P) policy p) (fun h => parsePens p.rule (klineNormalize policy h) p.tie) := by
 intro h
 obtain ⟨eq,g⟩:=pRun policy p h
 obtain ⟨eqk,_⟩:=fRun policy h
 have v:=pRead p _ g
 have kb:=klineMachine_refines (P:=P) policy h
 change KlineState.read ((klineMachine policy).run h)=_ at kb
 rw [eq,eqk,kb] at v;exact v
end Chan.Exec
