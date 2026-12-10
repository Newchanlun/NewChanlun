import Budget
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base R2.RowZero R2.StreamDepth
namespace FinGrid
set_option linter.unusedSimpArgs false
def walk {G:Nat} (p:Fin G→ℚ) (s:Ticker) (xs:List (Fin G)) := (xs.map p).foldl addPrice s
theorem walkAppend {G:Nat} (p:Fin G→ℚ) (s:Ticker) (xs ys:List (Fin G)):
 walk p s (xs++ys)=walk p (walk p s xs) ys := by simp [walk,List.foldl_append]
theorem monotone {G:Nat} (p:Fin G→ℚ) (s:Ticker) (xs:List (Fin G)) :
 count s ≤ count (walk p s xs) := by
 induction xs generalizing s with
 | nil=>rfl
 | cons a l ih=>exact (stepCount _ _).trans (ih _)
theorem pendingNeeded {G:Nat} (p:Fin G→ℚ) (s:Ticker) (xs:List (Fin G))
 (h:count s<count (walk p s xs)):s.row.pending≠none := by
 intro dead; have eq:=stillStopped s dead (xs.map p);unfold count walk at h
 rw [eq] at h;omega
theorem prefixLive {G:Nat} (p:Fin G→ℚ) (s:Ticker) (xs:List (Fin G))
 (h:(walk p s xs).row.pending≠none):s.row.pending≠none := by
 intro d; have e:=stillStopped s d (xs.map p);exact h ((congrArg Cursor.pending e).trans d)

theorem silenceBudget {G:Nat} {p:Fin G→ℚ} (hp:StrictMono p) (s:Ticker) (i:Fin G)
 (xs:List (Fin G)) (hr:Room s.row) (ha:arrived s (p i)) (strict:(i::xs).IsChain (·≠·))
 (hc:count (walk p s xs)=count s) (live:(walk p s xs).row.pending≠none):
 xs.length+phi s i ≤ 19*(G-1) := by
 induction xs generalizing s i with
 | nil=>simpa using maxPhi s i hr live
 | cons a l ih=>
   let t:=addPrice s (p a)
   change count (walk p t l)=count s at hc
   change (walk p t l).row.pending≠none at live
   have edge:=stepCount s (p a)
   have remains:=monotone p t l
   have same:count t=count s:=by change count s≤count t at edge;omega
   have lt:=stepPhi hp ha (List.isChain_cons_cons.mp strict).1 (prefixLive _ _ _ live) same
   have eq:count (walk p t l)=count t:=hc.trans same.symm
   have z:=ih t a (roomAfter s hr _) (arrivedAfter s _) (List.isChain_cons_cons.mp strict).2 eq live
   change phi s i<phi t a at lt
   simp only [List.length_cons];omega

/-- 如果给出的未来产生新块，那么截到预算处已经可读到新块；不要求未来无限或必活。 -/
theorem conditional {G:Nat} {p:Fin G→ℚ} (hp:StrictMono p) (s:Ticker) (i:Fin G)
 (xs:List (Fin G)) (hr:Room s.row) (ha:arrived s (p i)) (strict:(i::xs).IsChain (·≠·))
 (later:count s<count (walk p s xs)) :
 count s<count (walk p s (xs.take (19*(G-1)+1-phi s i))) := by
 let K:=19*(G-1)+1-phi s i
 let t:=walk p s (xs.take K)
 change count s < count t
 by_contra! no
 have c:=monotone p s (xs.take K)
 have eq:count t=count s:=by change count s≤count t at c;omega
 have more:walk p s xs=walk p t (xs.drop K):=by
   rw [←walkAppend,List.take_append_drop]
 have growth:count t<count (walk p t (xs.drop K)):=by rw [eq,←more];exact later
 have live:=pendingNeeded p t (xs.drop K) growth
 have use:=silenceBudget hp s i (xs.take K) hr ha (strict.take (K+1)) eq live
 by_cases short:xs.length<K
 · have taken:xs.take K=xs:=List.take_of_length_le (by omega)
   dsimp only [t] at eq;rw [taken] at eq;omega
 · simp only [List.length_take,Nat.min_eq_left (by omega:K≤xs.length)] at use
   dsimp [K] at use;omega

theorem larger {G:Nat} (p:Fin G→ℚ) (s:Ticker) (xs:List (Fin G)) {n m:Nat} (h:n≤m):
 count (walk p s (xs.take n))≤count (walk p s (xs.take m)) := by
 have pre : xs.take n <+: xs.take m := by
   have e:=List.take_prefix n (xs.take m)
   simpa [List.take_take,Nat.min_eq_left h] using e
 obtain ⟨l,hl⟩:=pre
 rw [←hl,walkAppend];exact monotone _ _ _
abbrev nblocks (h:List ℚ) := (reader.val.confirmedOn 0 h).length
theorem actualCount (h:List ℚ):nblocks h=count (fromPrices h):=sameReader h
theorem value {G:Nat} (p:Fin G→ℚ) (h:List ℚ) (xs:List (Fin G)):
 nblocks (h++xs.map p)=count (walk p (fromPrices h) xs) := by
 rw [actualCount];simp [fromPrices,walk,List.foldl_append]
/-- 任意非空已观测史，最后一笔价位 i 已知。前史允许更一般的价格，未来固定到本张价表。 -/
theorem fromPrefix {G:Nat} {p:Fin G→ℚ} (hp:StrictMono p) (h:List ℚ) (i:Fin G)
 (xs:List (Fin G)) (strict:(i::xs).IsChain (·≠·))
 (later:nblocks (h++[p i]) < nblocks ((h++[p i])++xs.map p)) :
 nblocks (h++[p i]) < nblocks ((h++[p i])++(xs.take (19*(G-1)+1)).map p) := by
 let s:=fromPrices (h++[p i])
 have hr:Room s.row:=viaRoom tickStart rootRoom _
 have ha:arrived s (p i):=by dsimp [s];rw [continued];exact arrivedAfter _ _
 rw [value,actualCount] at later ⊢
 exact (conditional hp s i xs hr ha strict later).trans_le (larger p s xs (Nat.sub_le _ _))

/-- 从零笔开始另计第一笔初始化，因此首发的总笔数界比非空前缀的剩余预算多一。 -/
theorem fromStart {G:Nat} {p:Fin G→ℚ} (hp:StrictMono p) (i:Fin G) (xs:List (Fin G))
 (strict:(i::xs).IsChain (·≠·)) (later:0<nblocks ((i::xs).map p)) :
 0<nblocks (((i::xs).take (19*(G-1)+2)).map p) := by
 exact fromPrefix hp [] i xs strict later

/-- 最近两笔是同一张价表上的严格变价：去掉初始化余量。特别适用于第 0 行刚发块的决策前缀。 -/
theorem afterStrictMove {G:Nat} {p:Fin G→ℚ} (hp:StrictMono p) (before:List ℚ)
 (i j:Fin G) (ne:i≠j) (xs:List (Fin G)) (strict:(j::xs).IsChain (·≠·))
 (later:nblocks ((before++[p i])++[p j])<nblocks (((before++[p i])++[p j])++xs.map p)):
 nblocks ((before++[p i])++[p j])<
 nblocks (((before++[p i])++[p j])++(xs.take (19*(G-1))).map p) := by
 let s:=fromPrices (before++[p i])
 let t:=addPrice s (p j)
 have hi:arrived s (p i):=by dsimp [s];rw [continued];exact arrivedAfter _ _
 have hdir:direction t=some (ord i j):=(stepShape hp hi ne).1
 have positive:0<phi t j:=by
   unfold phi;rw [hdir]
   have e:=costRise none i j ne (Or.inl rfl);change 0<_ at e;omega
 have hc : fromPrices ((before++[p i])++[p j])=t:=continued _ _
 have r0:Room s.row:=viaRoom tickStart rootRoom _
 rw [value,actualCount,hc] at later ⊢
 have r:=conditional hp t j xs (roomAfter _ r0 _) (arrivedAfter _ _) strict later
 exact r.trans_le (larger p t xs (by omega))
end FinGrid
