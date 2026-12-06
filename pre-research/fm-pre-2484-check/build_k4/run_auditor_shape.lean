
import Auditor.Headers
import Auditor.Shape

def main (args : List String) : IO UInt32 := do
  match args with
  | "headers" :: rest => FM.checkHeaders rest
  | "shape-plan" :: rest => FM.Shape.plan rest
  | "shape" :: rest => FM.Shape.run rest
  | _ => IO.eprintln "bad subcmd"; return 2
