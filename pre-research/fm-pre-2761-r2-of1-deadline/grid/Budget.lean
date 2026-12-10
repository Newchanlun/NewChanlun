import Events
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order
open R2.RowZero R2.IncrementalTicks R2.StreamDepth Scratch.WF1M9RevLive
namespace FinGrid
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
def arrived (s:Ticker) (p:ℚ) := ∃ t, s.tail=some t ∧ t.prev.1=(point p 0).1
def direction (s:Ticker) := s.tail.bind Tail.dir
def cost {G:Nat} (d:Option Dir) (i:Fin G) := match d with
 | none=>0 | some .up=>i.val | some .down=>G-1-i.val
def used (s:Cursor ℚ) := (s.pending.map (fun c=>c.1.length)).getD 19
def count (s:Ticker) := s.row.startsRev.length
def phi {G:Nat} (s:Ticker) (i:Fin G) := used s.row * (G-1) + cost (direction s) i
theorem readlen (s:Cursor ℚ) : (readPairs s).length=s.startsRev.length := by
  rcases s with ⟨off,st,p⟩
  cases st with
  | nil=>rfl
  | cons a as=>simp [readPairs,asRow,marksOf,pairs]
theorem sameReader (h:List ℚ) : (reader.val.confirmedOn 0 h).length=count (fromPrices h) := by
 have e:=row0AtEveryPrefix h h.length
 simpa only [List.take_length,readlen,count] using (congrArg List.length e).symm

theorem arrivedAfter (s:Ticker) (v:ℚ): arrived (addPrice s v) v := by
 unfold arrived addPrice R2.RowZero.ingest
 cases ht:s.tail with
 | none=>exact ⟨_,rfl,rfl⟩
 | some t=>
   cases h:rangeStep t.prev.1 (point v s.seen).1 with
   | none=>simp [emit,h];rfl
   | some d=>cases hd:t.dir with
     | none=>simp [emit,h,hd];rfl
     | some o=>by_cases e:o=d <;> simp [emit,h,hd,e] <;> rfl

theorem feedCount (s:Cursor ℚ) (a:Seg ℚ) : s.startsRev.length ≤ (feed (some 19) s a).startsRev.length := by
 unfold feed;cases h:s.pending with
 | none=>simp
 | some cell=>rcases cell with ⟨buf,seed⟩;dsimp only;split
              · simp
              · split <;> rfl

theorem feedDebit {s:Cursor ℚ} {a:Seg ℚ}
  (hn:(feed (some 19) s a).pending≠none)
  (hc:(feed (some 19) s a).startsRev.length=s.startsRev.length) :
  used (feed (some 19) s a)=used s+1 := by
  cases h:s.pending with
  | none=>simp [feed,h] at hn
  | some cell=>
    rcases cell with ⟨buf,seed⟩
    unfold feed at hc hn ⊢
    simp only [h] at hc hn ⊢
    split
    · rename_i hit;simp [hit] at hc
    · rename_i miss;simp only [miss,ite_false] at hn
      split
      · rename_i full; simp only [full,ite_true] at hn;contradiction
      · simp [used,h]

def ord {G:Nat} (i j:Fin G) := if i<j then Dir.up else Dir.down
theorem costBound {G:Nat} (d:Option Dir) (i:Fin G) : cost d i ≤ G-1 := by
 cases d with | none=>simp [cost] | some d=>cases d <;> simp [cost]; omega
theorem costRise {G:Nat} (d:Option Dir) (i j:Fin G) (ne:i≠j)
  (h:d=none ∨ d=some (ord i j)) : cost d i < cost (some (ord i j)) j := by
 have hij : i.val≠j.val := fun e=>ne (Fin.ext e)
 by_cases lt:i<j
 · have l:i.val<j.val := lt
   rcases h with rfl|rfl <;> simp [ord,lt,cost] <;> omega
 · have l:j.val<i.val := by change ¬i.val<j.val at lt;omega
   rcases h with rfl|rfl <;> simp [ord,lt,cost] <;> omega

theorem stepShape {G:Nat} {p:Fin G→ℚ} (hp:StrictMono p) {s:Ticker} {i j:Fin G}
  (prev:arrived s (p i)) (ne:i≠j) :
 direction (addPrice s (p j))=some (ord i j) ∧
 ((direction s=none ∨ direction s=some (ord i j)) ∧ (addPrice s (p j)).row=s.row ∨
   ∃ a,(addPrice s (p j)).row=feed (some 19) s.row a) := by
 obtain ⟨t,ht,hp'⟩:=prev
 have eq : rangeStep t.prev.1 (point (p j) s.seen).1 = some (ord i j) := by
   rw [hp'];rcases lt_or_gt_of_ne ne with l|l
   · simp [point,rangeStep,Bar.strictUp,ord,l,hp l]
   · simp [point,rangeStep,Bar.strictUp,Bar.strictDown,ord,not_lt.mpr l.le,not_lt.mpr (hp l).le,hp l]
 unfold direction addPrice R2.RowZero.ingest
 cases hd:t.dir with
 | none=>simp [ht,emit,eq,hd]
 | some o=>
   by_cases h:o=ord i j
   · simp [ht,emit,eq,hd,h]
   · simp [ht,emit,eq,hd,h]

theorem stepCount (s:Ticker) (v:ℚ):count s≤count (addPrice s v) := by
 unfold count addPrice R2.RowZero.ingest
 dsimp only
 cases he:(emit s.tail (point v s.seen)).2 <;> dsimp
 · rfl
 · exact feedCount _ _
theorem stepPhi {G:Nat} {p:Fin G→ℚ} (hp:StrictMono p) {s:Ticker} {i j:Fin G}
  (prev:arrived s (p i)) (ne:i≠j)
  (hn:(addPrice s (p j)).row.pending≠none) (hc:count (addPrice s (p j))=count s) :
    phi s i < phi (addPrice s (p j)) j := by
 obtain ⟨dr,h⟩:=stepShape hp prev ne
 unfold phi;rw [dr]
 rcases h with ⟨hd,same⟩|⟨a,row⟩
 · rw [same];exact Nat.add_lt_add_left (costRise _ _ _ ne hd) _
 · unfold count at hc;rw [row] at hn hc ⊢
   rw [feedDebit hn hc,Nat.add_mul,Nat.one_mul]
   have hbound:=costBound (direction s) i
   have positive:=costRise none i j ne (Or.inl rfl)
   change 0<_ at positive
   omega

theorem roomAfter (s:Ticker) (hr:Room s.row) (v:ℚ) : Room (addPrice s v).row := by
 unfold addPrice R2.RowZero.ingest;dsimp only;cases h:(emit s.tail (point v s.seen)).2
 · exact hr
 · exact roomStep _ _
theorem rootRoom : Room tickStart.row := by
  intro v u h;change some ([],none)=some (v,u) at h;simp at h;simp [h.1]
theorem viaRoom (s:Ticker) (hr:Room s.row) (l:List ℚ) :
 Room (l.foldl addPrice s).row := by
 induction l generalizing s with | nil=>exact hr | cons a l ih=>exact ih _ (roomAfter _ hr _)
theorem maxPhi {G:Nat} (s:Ticker) (i:Fin G) (hr:Room s.row) (hl:s.row.pending≠none) :
 phi s i ≤ 19*(G-1) := by
  cases h:s.row.pending with
  | none=>contradiction
  | some cell=>
    obtain ⟨v,u⟩:=cell
    have hl:=hr v u h
    have bound:=Nat.mul_le_mul_right (G-1) (show v.length≤18 by omega)
    have c:=costBound (direction s) i
    simp only [phi,used,h,Option.map_some,Option.getD_some]
    omega
end FinGrid
