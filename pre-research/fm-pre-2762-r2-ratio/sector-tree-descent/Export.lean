import Book
open QSC QSC.Markets
def main : IO Unit := do
  let some c := boundary? | throw (IO.userError "冻结分界票未就绪")
  for g in c.2.guards do
    match g with
    | .lt i j => IO.println s!"lt\t{i.val}\t{j.val}"
    | .eq i j => IO.println s!"eq\t{i.val}\t{j.val}"
