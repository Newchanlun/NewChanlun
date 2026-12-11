import Margins
open Multi SectorTree
namespace CQ
abbrev NamedTree := Tree (String × Hist) ℚ
def block : NamedTree → Hist
  | .leaf (_,h) => h
  | .node w p kids => combine w p (fun i => block (kids i))
theorem blockQuote (t : NamedTree) : (block t).val = t.quote (fun p => p.2.val) := by
  induction t with
  | leaf => rfl
  | node w p kids ih => change basket _ _ = basket _ _; simp only [ih]

/-- A context is the path to one distinguished leaf. Each off-path child is a whole,
    fixed named tree. The slot may be anywhere among the ordered children. -/
inductive Ctx where
  | hole (name : String)
  | frame {n : Nat} (w : Fin (n+1) → ℚ) (p : ∀i,0<w i) (s : Fin (n+1))
      (others : (i : Fin (n+1)) → i≠s → NamedTree) (inner : Ctx)
namespace Ctx
def plug (h : Hist) : Ctx → NamedTree
  | .hole name => .leaf (name,h)
  | .frame w p s side c => .node w p (fun i => if e : i=s then plug h c else side i e)
def run (c : Ctx) (h : Hist) := block (c.plug h)
def action (m : M) : Ctx → M
  | .hole _ => m
  | .frame w _ s side c => total w (fun i => if e : i=s then action m c else code (block (side i e)))
theorem commutes (c : Ctx) (h : Hist) : code (c.run h) = c.action (code h) := by
  induction c with
  | hole => rfl
  | frame w p s side inner ih =>
    change code (combine w p _) = total w _
    rw [codeCombine]
    apply congrArg (total w)
    funext i; by_cases d : i=s
    · simpa only [Function.comp_apply,dite_eq_left d,run] using ih
    · simp only [Function.comp_apply,dite_eq_right d]
end Ctx
def halfCtx (s : Hist) : Ctx :=
  .frame (n:=1) (fun _ => 1/2) (fun _ => by decide +kernel) 0 (fun _ _ => .leaf ("同行",s)) (.hole "待填")
def half (h s : Hist) := (halfCtx s).run h
theorem halfVal (h s : Hist) (i : Tick) : (half h s).val i = (h.val i+s.val i)/2 := by
  simp [half,halfCtx,Ctx.run,Ctx.plug,block,combine,basket,Fin.sum_univ_two]; ring
theorem halfCode (h s : Hist) : code (half h s) = (( (code h).1+(code s).1)/2,((code h).2+(code s).2)/2) := by
  apply Prod.ext <;> simp only [code,margin,halfVal] <;> ring
end CQ
