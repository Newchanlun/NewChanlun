import FractalProof
import Chan.Proofs.KlineBasics
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt Chan.Exec
namespace R2.FinitePivot
universe u
variable {P:Type u} [LinearOrder P]
def edge (a b:Bar P):Dir:=if a.hi<b.hi then .up else .down
def Along (d:Dir) (a b:Bar P):Prop:=match d with | .up=>a.strictUp b | .down=>a.strictDown b
theorem orient {a b:Bar P} (hc:¬hasInclusion a b):Along (edge a b) a b:=by
 rcases (Chan.Proofs.KlineBasics.not_hasInclusion_iff_strict _ _).mp hc with hu|hd
 · simpa [edge,hu.2,Along] using hu
 · simpa [edge,not_lt_of_gt hd.2,Along] using hd
def combine (d:Dir) (a b:Bar P):Bar P:=(mergePair d (MergedBar.singleton a 0) (MergedBar.singleton b 0)).range
theorem combVal (d:Dir) (a b:MergedBar P):(mergePair d a b).range=combine d a.range b.range:=by cases d <;> rfl
theorem keep {d:Dir} {a b:Bar P} (c:Bar P) (h:Along d a b):Along d a (combine d b c):=by
 cases d with
 | up=>exact ⟨lt_of_lt_of_le h.1 (le_max_left _ _),lt_of_lt_of_le h.2 (le_max_left _ _)⟩
 | down=>exact ⟨lt_of_le_of_lt (min_le_left _ _) h.1,lt_of_le_of_lt (min_le_left _ _) h.2⟩
def blank (xs:List (MergedBar P)):Bool:=(scanLocalFractals xs).isEmpty
def turn (n:Nat) (a b c:MergedBar P):Bool:=(window3 n a b c).isEmpty
def noBend (a b c:Bar P):Bool:=match classifyTriple a b c with | some .top|some .bottom=>false | _=>true
theorem turnBool (n:Nat) (a b c:MergedBar P):turn n a b c=noBend a.range b.range c.range:=by
 cases ec:classifyTriple a.range b.range c.range with
 | none=>simp [turn,window3,scanFractalsFrom,noBend,ec]
 | some v=>cases v <;> simp [turn,window3,scanFractalsFrom,noBend,ec] <;> split <;> simp_all
theorem turnDir (n:Nat) {d e:Dir} {a b c:MergedBar P} (h:Along d a.range b.range) (h':Along e b.range c.range):
 turn n a b c=decide (d=e):=by
 have excl:∀{x y:Bar P}, x.strictDown y→¬x.strictUp y:=by intro x y hd hu;exact not_lt_of_gt hd.2 hu.2
 rw [turnBool]
 cases d <;> cases e <;> simp only [Along] at h h' <;>
   simp [noBend,classifyTriple] <;> grind
theorem noEnd (rev:List (MergedBar P)) (b:MergedBar P):
 blank (rev.reverse++[b])= (blank rev.reverse && (endWindow (b::rev)).isEmpty):=by
 unfold blank;rw [←List.reverse_cons,scanSnoc,List.isEmpty_append]
theorem prefixNoHit {d:Dir} (rev:List (MergedBar P)) (a a':MergedBar P)
 (ho:∀prev∈rev.head?,Along d prev.range a.range)
 (hn:∀prev∈rev.head?,Along d prev.range a'.range):
 blank (rev.reverse++[a])=blank (rev.reverse++[a']):=by
 rw [noEnd,noEnd]
 cases rev with
 | nil=>rfl
 | cons b t=>
   cases t with
   | nil=>rfl
   | cons c l=>
     change (_ && turn _ c b a) = (_ && turn _ c b a')
     have hb:=ho b (by simp);have hb':=hn b (by simp)
     have exclude:∀{x y:Bar P},x.strictDown y→¬x.strictUp y:=by intro x y hd hu;exact not_lt_of_gt hd.2 hu.2
     have exclude':∀{x y:Bar P},x.strictUp y→¬x.strictDown y:=by intro x y hu hd;exact not_lt_of_gt hu.2 hd.2
     rw [turnBool,turnBool]
     have u:b.range.strictUp a.range ↔ b.range.strictUp a'.range:=by
       cases d <;> simp only [Along] at hb hb' <;> first | exact iff_of_true hb hb' | exact iff_of_false (exclude hb) (exclude hb')
     have v:b.range.strictDown a.range ↔ b.range.strictDown a'.range:=by
       cases d <;> simp only [Along] at hb hb' <;> first | exact iff_of_true hb hb' | exact iff_of_false (exclude' hb) (exclude' hb')
     simp only [noBend,classifyTriple,u,v]
end R2.FinitePivot
