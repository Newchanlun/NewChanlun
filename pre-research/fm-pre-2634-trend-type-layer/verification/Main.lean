import ChanLabTools.TrendTypeLayer
import ChanLabTools.TrendTypeKnobs

def main (args : List String) : IO Unit :=
  match args with
  | [path] => ChanLabTools.TrendTypeLayer.runFile path
  | ["knobs", path] => ChanLabTools.TrendTypeKnobs.runFile path
  | _ => throw (IO.userError "usage: trendmain [knobs] <keys-file>")
