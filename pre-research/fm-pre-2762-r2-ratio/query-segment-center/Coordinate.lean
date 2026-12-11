import Boundary
namespace QSC.Markets
open QCert
def involved (i : Tick) : Atom Tick → Bool
  | .lt a b | .eq a b => a==i || b==i
def info : Atom Tick → String
  | .lt a b => s!"{a.val}:{A a} < {b.val}:{A b}"
  | .eq a b => s!"{a.val}:{A a} = {b.val}:{A b}"
#eval (boundary?.map fun q => (q.2.guards.filter (involved 89)).map info)
#eval (logA.filter (fun (q,_) => q.lhs==89 || q.rhs==89)).eraseDups.map fun (q,b) =>
  (q.op,q.lhs.val,A q.lhs,q.rhs.val,A q.rhs,b)
end QSC.Markets
