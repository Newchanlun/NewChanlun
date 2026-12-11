import Descent
import Book
namespace Multi
open QSC QCert Chan.Defs.Base Chan.Defs.Order ChanLab.Fin.Xidx
abbrev Tick := Fin 242
abbrev Tape := Tick → ℚ
def times := List.finRange 242
def atP (i : Tick) : ℚ := (P .a).get (i.cast (sync .a).1.symm)
def atQ (i : Tick) : ℚ := (Q .a).get (i.cast (sync .a).2.1.symm)
def tape (w : ℚ) : Tape := fun i => w*atP i+(1-w)*atQ i
def program := readyQ Cases.pol oldPenRule times
def orc (v : Tape) := oracle (SectorTree.pointBar v)
def word (v : Tape) := Prog.record (orc v) program
def keys (v : Tape) := Prog.run (orc v) program
def sig (v : Tape) := signature .main 0 (pens (times.map v))
def br (v : Tape) := fullBranch (times.map v)
end Multi
