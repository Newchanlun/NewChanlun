import Chan.Proofs.InterfaceLaws
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order Chan.Defs.Path Chan.Proofs.InterfaceLaws
namespace Recheck
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def evens {α : Type _} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: t => a :: evens t

namespace Ord
abbrev Pr := Fin 4
def embA : OrderEmb Pr (Fin 8) := ⟨fun x => (⟨x.val + 1, by have := x.isLt; omega⟩ : Fin 8), by decide +kernel⟩
def embB : OrderEmb Pr (Fin 8) := ⟨fun x => (⟨2 * x.val, by have := x.isLt; omega⟩ : Fin 8), by decide +kernel⟩
def seg0 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨0, 1, by decide⟩, 1, 1, by decide, by decide⟩
def seg1 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩, 3, 1, by decide, by decide⟩
def seg2 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 1, by decide⟩, 1, 0, by decide, by decide⟩
def seg3 : Seg Pr := ⟨.down, ⟨2, 2, by decide⟩, ⟨0, 1, by decide⟩, 2, 2, by decide, by decide⟩
def seg4 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩, 2, 1, by decide, by decide⟩
def seg5 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨1, 1, by decide⟩, 1, 1, by decide, by decide⟩
def seg6 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨2, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg7 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 0, by decide⟩, 3, 3, by decide, by decide⟩
def seg8 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 2, by decide⟩, 1, 0, by decide, by decide⟩
def seg9 : Seg Pr := ⟨.down, ⟨1, 1, by decide⟩, ⟨2, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg10 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 0, by decide⟩, 0, 0, by decide, by decide⟩
def seg11 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 2, by decide⟩, 1, 2, by decide, by decide⟩
def seg12 : Seg Pr := ⟨.down, ⟨2, 2, by decide⟩, ⟨2, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg13 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 1, by decide⟩, 3, 3, by decide, by decide⟩
def seg14 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨0, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg15 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨1, 2, by decide⟩, 1, 2, by decide, by decide⟩
def seg16 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨2, 2, by decide⟩, 0, 1, by decide, by decide⟩
def seg17 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 0, by decide⟩, 1, 2, by decide, by decide⟩
def seg18 : Seg Pr := ⟨.down, ⟨1, 1, by decide⟩, ⟨1, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg19 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 2, by decide⟩, 0, 2, by decide, by decide⟩
def seg20 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 2, by decide⟩, 0, 1, by decide, by decide⟩
def seg21 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨1, 1, by decide⟩, 2, 2, by decide, by decide⟩
def seg22 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨2, 2, by decide⟩, 0, 0, by decide, by decide⟩
def seg23 : Seg Pr := ⟨.down, ⟨1, 1, by decide⟩, ⟨1, 1, by decide⟩, 1, 1, by decide, by decide⟩
def seg24 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 0, by decide⟩, 2, 3, by decide, by decide⟩
def seg25 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨2, 2, by decide⟩, 0, 2, by decide, by decide⟩
def seg26 : Seg Pr := ⟨.down, ⟨1, 1, by decide⟩, ⟨0, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg27 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨1, 2, by decide⟩, 0, 2, by decide, by decide⟩
def seg28 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 0, by decide⟩, 0, 1, by decide, by decide⟩
def seg29 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 0, by decide⟩, 2, 0, by decide, by decide⟩
def seg30 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨2, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg31 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg32 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 0, by decide⟩, 2, 1, by decide, by decide⟩
def seg33 : Seg Pr := ⟨.up, ⟨1, 2, by decide⟩, ⟨0, 1, by decide⟩, 2, 2, by decide, by decide⟩
def seg34 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩, 2, 0, by decide, by decide⟩
def seg35 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 1, by decide⟩, 0, 0, by decide, by decide⟩
def seg36 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨1, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg37 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 1, by decide⟩, 2, 3, by decide, by decide⟩
def seg38 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 1, by decide⟩, 1, 1, by decide, by decide⟩
def seg39 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩, 1, 0, by decide, by decide⟩
def seg40 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨1, 1, by decide⟩, 0, 1, by decide, by decide⟩
def seg41 : Seg Pr := ⟨.down, ⟨1, 1, by decide⟩, ⟨0, 0, by decide⟩, 1, 1, by decide, by decide⟩
def seg42 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 1, by decide⟩, 0, 1, by decide, by decide⟩
def seg43 : Seg Pr := ⟨.down, ⟨0, 0, by decide⟩, ⟨1, 2, by decide⟩, 0, 0, by decide, by decide⟩
def seg44 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨2, 2, by decide⟩, 1, 2, by decide, by decide⟩
def seg45 : Seg Pr := ⟨.up, ⟨0, 3, by decide⟩, ⟨0, 0, by decide⟩, 2, 1, by decide, by decide⟩
def seg46 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 1, by decide⟩, 2, 0, by decide, by decide⟩
def seg47 : Seg Pr := ⟨.up, ⟨1, 2, by decide⟩, ⟨1, 1, by decide⟩, 1, 2, by decide, by decide⟩
def seg48 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 0, by decide⟩, 1, 3, by decide, by decide⟩
def seg49 : Seg Pr := ⟨.up, ⟨2, 2, by decide⟩, ⟨2, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg50 : Seg Pr := ⟨.down, ⟨2, 2, by decide⟩, ⟨0, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg51 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨2, 2, by decide⟩, 2, 3, by decide, by decide⟩
def seg52 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 0, by decide⟩, 3, 2, by decide, by decide⟩
def seg53 : Seg Pr := ⟨.down, ⟨2, 3, by decide⟩, ⟨0, 0, by decide⟩, 2, 3, by decide, by decide⟩
def seg54 : Seg Pr := ⟨.down, ⟨2, 3, by decide⟩, ⟨2, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg55 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨2, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg56 : Seg Pr := ⟨.down, ⟨2, 3, by decide⟩, ⟨0, 2, by decide⟩, 3, 2, by decide, by decide⟩
def seg57 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨1, 2, by decide⟩, 0, 0, by decide, by decide⟩
def seg58 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 1, by decide⟩, 0, 1, by decide, by decide⟩
def seg59 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 0, by decide⟩, 1, 0, by decide, by decide⟩
def seg60 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨0, 0, by decide⟩, 1, 0, by decide, by decide⟩
def seg61 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 0, by decide⟩, 2, 0, by decide, by decide⟩
def seg62 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 1, by decide⟩, 2, 1, by decide, by decide⟩
def seg63 : Seg Pr := ⟨.up, ⟨0, 3, by decide⟩, ⟨0, 1, by decide⟩, 0, 3, by decide, by decide⟩
def seg64 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨0, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg65 : Seg Pr := ⟨.up, ⟨0, 1, by decide⟩, ⟨0, 0, by decide⟩, 0, 1, by decide, by decide⟩
def seg66 : Seg Pr := ⟨.down, ⟨2, 3, by decide⟩, ⟨2, 2, by decide⟩, 2, 3, by decide, by decide⟩
def seg67 : Seg Pr := ⟨.up, ⟨0, 2, by decide⟩, ⟨1, 1, by decide⟩, 2, 2, by decide, by decide⟩
def seg68 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨0, 1, by decide⟩, 2, 1, by decide, by decide⟩
def seg69 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩, 3, 2, by decide, by decide⟩
def seg70 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 1, by decide⟩, 1, 3, by decide, by decide⟩
def seg71 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 1, by decide⟩, 0, 0, by decide, by decide⟩
def seg72 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩, 0, 1, by decide, by decide⟩
def seg73 : Seg Pr := ⟨.down, ⟨2, 2, by decide⟩, ⟨1, 1, by decide⟩, 2, 2, by decide, by decide⟩
def seg74 : Seg Pr := ⟨.up, ⟨1, 3, by decide⟩, ⟨1, 2, by decide⟩, 1, 3, by decide, by decide⟩
def seg75 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨1, 1, by decide⟩, 2, 2, by decide, by decide⟩
def seg76 : Seg Pr := ⟨.up, ⟨3, 3, by decide⟩, ⟨0, 1, by decide⟩, 3, 3, by decide, by decide⟩
def seg77 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 0, by decide⟩, 1, 1, by decide, by decide⟩
def seg78 : Seg Pr := ⟨.up, ⟨1, 2, by decide⟩, ⟨0, 1, by decide⟩, 1, 1, by decide, by decide⟩
def seg79 : Seg Pr := ⟨.down, ⟨3, 3, by decide⟩, ⟨1, 2, by decide⟩, 3, 3, by decide, by decide⟩
def seg80 : Seg Pr := ⟨.down, ⟨2, 3, by decide⟩, ⟨1, 1, by decide⟩, 3, 3, by decide, by decide⟩
def seg81 : Seg Pr := ⟨.up, ⟨2, 3, by decide⟩, ⟨0, 0, by decide⟩, 2, 2, by decide, by decide⟩
def seg82 : Seg Pr := ⟨.up, ⟨1, 1, by decide⟩, ⟨1, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg83 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 1, by decide⟩, 3, 0, by decide, by decide⟩
def seg84 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨2, 2, by decide⟩, 3, 0, by decide, by decide⟩
def seg85 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨0, 0, by decide⟩, 1, 1, by decide, by decide⟩
def seg86 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨0, 1, by decide⟩, 2, 2, by decide, by decide⟩
def seg87 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨2, 2, by decide⟩, 1, 0, by decide, by decide⟩
def seg88 : Seg Pr := ⟨.down, ⟨3, 3, by decide⟩, ⟨0, 1, by decide⟩, 3, 3, by decide, by decide⟩
def seg89 : Seg Pr := ⟨.down, ⟨2, 2, by decide⟩, ⟨0, 0, by decide⟩, 2, 2, by decide, by decide⟩
def seg90 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨0, 1, by decide⟩, 2, 2, by decide, by decide⟩
def seg91 : Seg Pr := ⟨.down, ⟨0, 0, by decide⟩, ⟨0, 0, by decide⟩, 0, 0, by decide, by decide⟩
def seg92 : Seg Pr := ⟨.up, ⟨0, 1, by decide⟩, ⟨1, 1, by decide⟩, 1, 0, by decide, by decide⟩
def seg93 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg94 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨0, 0, by decide⟩, 1, 2, by decide, by decide⟩
def seg95 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨0, 0, by decide⟩, 1, 3, by decide, by decide⟩
def seg96 : Seg Pr := ⟨.down, ⟨3, 3, by decide⟩, ⟨1, 1, by decide⟩, 3, 3, by decide, by decide⟩
def seg97 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨1, 1, by decide⟩, 0, 0, by decide, by decide⟩
def seg98 : Seg Pr := ⟨.down, ⟨3, 3, by decide⟩, ⟨0, 2, by decide⟩, 3, 3, by decide, by decide⟩
def seg99 : Seg Pr := ⟨.down, ⟨2, 3, by decide⟩, ⟨1, 1, by decide⟩, 2, 3, by decide, by decide⟩
def seg100 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 1, by decide⟩, 3, 1, by decide, by decide⟩
def seg101 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩, 0, 0, by decide, by decide⟩
def seg102 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨1, 2, by decide⟩, 1, 2, by decide, by decide⟩
def seg103 : Seg Pr := ⟨.down, ⟨0, 0, by decide⟩, ⟨1, 1, by decide⟩, 0, 0, by decide, by decide⟩
def seg104 : Seg Pr := ⟨.down, ⟨3, 3, by decide⟩, ⟨2, 2, by decide⟩, 3, 3, by decide, by decide⟩
def seg105 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 1, by decide⟩, 2, 0, by decide, by decide⟩
def seg106 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨2, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg107 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨0, 2, by decide⟩, 0, 0, by decide, by decide⟩
def seg108 : Seg Pr := ⟨.down, ⟨3, 3, by decide⟩, ⟨0, 0, by decide⟩, 3, 3, by decide, by decide⟩
def seg109 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨2, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg110 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨1, 1, by decide⟩, 0, 1, by decide, by decide⟩
def seg111 : Seg Pr := ⟨.down, ⟨2, 3, by decide⟩, ⟨1, 2, by decide⟩, 2, 3, by decide, by decide⟩
def seg112 : Seg Pr := ⟨.up, ⟨1, 3, by decide⟩, ⟨0, 2, by decide⟩, 3, 3, by decide, by decide⟩
def seg113 : Seg Pr := ⟨.up, ⟨0, 2, by decide⟩, ⟨2, 2, by decide⟩, 0, 0, by decide, by decide⟩
def seg114 : Seg Pr := ⟨.up, ⟨0, 0, by decide⟩, ⟨2, 2, by decide⟩, 0, 0, by decide, by decide⟩
def seg115 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨2, 2, by decide⟩, 0, 2, by decide, by decide⟩
def seg116 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨1, 1, by decide⟩, 1, 1, by decide, by decide⟩
def seg117 : Seg Pr := ⟨.up, ⟨0, 0, by decide⟩, ⟨1, 2, by decide⟩, 0, 0, by decide, by decide⟩
def seg118 : Seg Pr := ⟨.up, ⟨2, 2, by decide⟩, ⟨0, 1, by decide⟩, 2, 2, by decide, by decide⟩
def seg119 : Seg Pr := ⟨.up, ⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩, 0, 1, by decide, by decide⟩
def seg120 : Seg Pr := ⟨.up, ⟨1, 1, by decide⟩, ⟨2, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg121 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 1, by decide⟩, 3, 0, by decide, by decide⟩
def seg122 : Seg Pr := ⟨.up, ⟨0, 2, by decide⟩, ⟨0, 0, by decide⟩, 0, 1, by decide, by decide⟩
def seg123 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩, 0, 1, by decide, by decide⟩
def seg124 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨1, 1, by decide⟩, 1, 3, by decide, by decide⟩
def seg125 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨0, 1, by decide⟩, 1, 2, by decide, by decide⟩
def seg126 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨2, 2, by decide⟩, 1, 0, by decide, by decide⟩
def seg127 : Seg Pr := ⟨.down, ⟨2, 3, by decide⟩, ⟨0, 0, by decide⟩, 3, 3, by decide, by decide⟩
def seg128 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨0, 2, by decide⟩, 1, 3, by decide, by decide⟩
def seg129 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 2, by decide⟩, 2, 1, by decide, by decide⟩
def seg130 : Seg Pr := ⟨.down, ⟨1, 1, by decide⟩, ⟨0, 1, by decide⟩, 1, 1, by decide, by decide⟩
def seg131 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨2, 2, by decide⟩, 3, 3, by decide, by decide⟩
def seg132 : Seg Pr := ⟨.down, ⟨2, 3, by decide⟩, ⟨1, 1, by decide⟩, 3, 2, by decide, by decide⟩
def seg133 : Seg Pr := ⟨.down, ⟨2, 3, by decide⟩, ⟨1, 1, by decide⟩, 2, 2, by decide, by decide⟩
def seg134 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨1, 1, by decide⟩, 2, 1, by decide, by decide⟩
def seg135 : Seg Pr := ⟨.down, ⟨2, 3, by decide⟩, ⟨0, 1, by decide⟩, 3, 2, by decide, by decide⟩
def seg136 : Seg Pr := ⟨.up, ⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩, 1, 0, by decide, by decide⟩
def seg137 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨2, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg138 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨0, 0, by decide⟩, 0, 0, by decide, by decide⟩
def seg139 : Seg Pr := ⟨.down, ⟨2, 3, by decide⟩, ⟨0, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg140 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨0, 2, by decide⟩, 3, 1, by decide, by decide⟩
def seg141 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 1, by decide⟩, 0, 2, by decide, by decide⟩
def seg142 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 1, by decide⟩, 0, 1, by decide, by decide⟩
def seg143 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨2, 2, by decide⟩, 1, 3, by decide, by decide⟩
def seg144 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 1, by decide⟩, 3, 2, by decide, by decide⟩
def seg145 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩, 2, 3, by decide, by decide⟩
def seg146 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨0, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg147 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨1, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg148 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨0, 1, by decide⟩, 1, 1, by decide, by decide⟩
def seg149 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨1, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg150 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 1, by decide⟩, 2, 2, by decide, by decide⟩
def seg151 : Seg Pr := ⟨.down, ⟨2, 3, by decide⟩, ⟨1, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg152 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩, 3, 0, by decide, by decide⟩
def seg153 : Seg Pr := ⟨.down, ⟨2, 3, by decide⟩, ⟨0, 1, by decide⟩, 2, 2, by decide, by decide⟩
def seg154 : Seg Pr := ⟨.up, ⟨3, 3, by decide⟩, ⟨0, 0, by decide⟩, 3, 3, by decide, by decide⟩
def seg155 : Seg Pr := ⟨.down, ⟨2, 2, by decide⟩, ⟨1, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg156 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨0, 0, by decide⟩, 1, 1, by decide, by decide⟩
def seg157 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 1, by decide⟩, 0, 0, by decide, by decide⟩
def seg158 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 0, by decide⟩, 0, 2, by decide, by decide⟩
def seg159 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 2, by decide⟩, 0, 0, by decide, by decide⟩
def seg160 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨2, 2, by decide⟩, 1, 2, by decide, by decide⟩
def seg161 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 0, by decide⟩, 1, 1, by decide, by decide⟩
def seg162 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 2, by decide⟩, 1, 0, by decide, by decide⟩
def seg163 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨2, 2, by decide⟩, 3, 2, by decide, by decide⟩
def seg164 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩, 0, 2, by decide, by decide⟩
def seg165 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 1, by decide⟩, 1, 1, by decide, by decide⟩
def seg166 : Seg Pr := ⟨.up, ⟨0, 0, by decide⟩, ⟨1, 1, by decide⟩, 0, 0, by decide, by decide⟩
def seg167 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨1, 2, by decide⟩, 2, 1, by decide, by decide⟩
def seg168 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨0, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg169 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨0, 0, by decide⟩, 1, 1, by decide, by decide⟩
def seg170 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 0, by decide⟩, 0, 0, by decide, by decide⟩
def seg171 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨2, 2, by decide⟩, 1, 3, by decide, by decide⟩
def seg172 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 2, by decide⟩, 2, 0, by decide, by decide⟩
def seg173 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨1, 1, by decide⟩, 0, 0, by decide, by decide⟩
def seg174 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 2, by decide⟩, 2, 1, by decide, by decide⟩
def seg175 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨1, 1, by decide⟩, 2, 1, by decide, by decide⟩
def seg176 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨0, 0, by decide⟩, 3, 3, by decide, by decide⟩
def seg177 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨1, 2, by decide⟩, 2, 1, by decide, by decide⟩
def seg178 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨2, 2, by decide⟩, 2, 3, by decide, by decide⟩
def seg179 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 2, by decide⟩, 3, 0, by decide, by decide⟩
def seg180 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨0, 1, by decide⟩, 1, 2, by decide, by decide⟩
def seg181 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨1, 2, by decide⟩, 3, 3, by decide, by decide⟩
def seg182 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 1, by decide⟩, 1, 2, by decide, by decide⟩
def seg183 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 1, by decide⟩, 1, 0, by decide, by decide⟩
def seg184 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 2, by decide⟩, 3, 3, by decide, by decide⟩
def seg185 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨0, 1, by decide⟩, 2, 3, by decide, by decide⟩
def seg186 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨1, 1, by decide⟩, 1, 0, by decide, by decide⟩
def seg187 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨1, 1, by decide⟩, 1, 1, by decide, by decide⟩
def seg188 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨0, 0, by decide⟩, 2, 2, by decide, by decide⟩
def seg189 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 2, by decide⟩, 0, 1, by decide, by decide⟩
def seg190 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨0, 1, by decide⟩, 3, 3, by decide, by decide⟩
def seg191 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 0, by decide⟩, 3, 0, by decide, by decide⟩
def seg192 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨2, 2, by decide⟩, 3, 1, by decide, by decide⟩
def seg193 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨2, 2, by decide⟩, 1, 0, by decide, by decide⟩
def seg194 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg195 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨2, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg196 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 1, by decide⟩, 0, 3, by decide, by decide⟩
def seg197 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨1, 1, by decide⟩, 0, 2, by decide, by decide⟩
def seg198 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨1, 1, by decide⟩, 1, 2, by decide, by decide⟩
def seg199 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 1, by decide⟩, 1, 3, by decide, by decide⟩
def seg200 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 1, by decide⟩, 2, 2, by decide, by decide⟩
def seg201 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨1, 2, by decide⟩, 2, 3, by decide, by decide⟩
def seg202 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨0, 1, by decide⟩, 2, 1, by decide, by decide⟩
def seg203 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩, 1, 2, by decide, by decide⟩
def seg204 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 1, by decide⟩, 2, 1, by decide, by decide⟩
def seg205 : Seg Pr := ⟨.up, ⟨0, 1, by decide⟩, ⟨2, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg206 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨0, 0, by decide⟩, 3, 2, by decide, by decide⟩
def seg207 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 2, by decide⟩, 2, 3, by decide, by decide⟩
def seg208 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 2, by decide⟩, 1, 3, by decide, by decide⟩
def seg209 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 1, by decide⟩, 1, 2, by decide, by decide⟩
def seg210 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨1, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg211 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨0, 2, by decide⟩, 1, 2, by decide, by decide⟩
def seg212 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 0, by decide⟩, 2, 2, by decide, by decide⟩
def seg213 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨2, 2, by decide⟩, 0, 1, by decide, by decide⟩
def seg214 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨0, 0, by decide⟩, 1, 2, by decide, by decide⟩
def seg215 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨2, 2, by decide⟩, 2, 0, by decide, by decide⟩
def seg216 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨2, 2, by decide⟩, 0, 0, by decide, by decide⟩
def seg217 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩, 0, 0, by decide, by decide⟩
def seg218 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨2, 2, by decide⟩, 0, 1, by decide, by decide⟩
def seg219 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 1, by decide⟩, 0, 2, by decide, by decide⟩
def seg220 : Seg Pr := ⟨.up, ⟨0, 0, by decide⟩, ⟨0, 1, by decide⟩, 0, 0, by decide, by decide⟩
def seg221 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨2, 2, by decide⟩, 1, 2, by decide, by decide⟩
def seg222 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨1, 2, by decide⟩, 1, 2, by decide, by decide⟩
namespace caseN1origembA
def z : Center Pr := ⟨0, seg0, seg1, seg2, [], by decide +kernel, by decide +kernel⟩
example : z.zone.core = z.core := by decide +kernel
end caseN1origembA
namespace caseN2origembA
def z : Center Pr := ⟨0, seg3, seg4, seg5, [], by decide +kernel, by decide +kernel⟩
example : z.zZone.core = z.core := by decide +kernel
end caseN2origembA
namespace caseN3origembA
def z : Center Pr := ⟨0, seg6, seg7, seg8, [], by decide +kernel, by decide +kernel⟩
example : z.a.range.contains z.core ∧ z.b.range.contains z.core ∧ z.c.range.contains z.core := by decide +kernel
end caseN3origembA
namespace caseN4origembA
def z : Center Pr := ⟨0, seg9, seg10, seg11, [], by decide +kernel, by decide +kernel⟩
example : ∀ s ∈ z.cover, overlaps z.core s.range := by decide +kernel
end caseN4origembA
namespace caseN5origembA
def z : Center Pr := ⟨0, seg12, seg13, seg14, [], by decide +kernel, by decide +kernel⟩
example : z.zone.hull = hullInterval z.core (z.cover.map (·.range)) := by decide +kernel
end caseN5origembA
namespace caseN6origembA
def z : Center Pr := ⟨0, seg15, seg16, seg17, [], by decide +kernel, by decide +kernel⟩
example : z.zZone.hull = hullInterval z.core (z.zSegs.map (·.range)) := by decide +kernel
end caseN6origembA
namespace caseN7origembA
def z : Center Pr := ⟨0, seg18, seg19, seg20, [], by decide +kernel, by decide +kernel⟩
example : z.zone.hull = hullInterval z.a.range ((z.b :: z.c :: z.more).map (·.range)) := by decide +kernel
end caseN7origembA
namespace caseN8origembA
def z : Center Pr := ⟨0, seg21, seg22, seg10, [], by decide +kernel, by decide +kernel⟩
example : ∀ s ∈ z.cover, z.zone.hull.contains s.range := by decide +kernel
end caseN8origembA
namespace caseN9origembA
def z : Center Pr := ⟨0, seg23, seg24, seg25, [], by decide +kernel, by decide +kernel⟩
example : ∀ s ∈ z.zSegs, z.zZone.hull.contains s.range := by decide +kernel
end caseN9origembA
namespace caseN10origembA
def z : Center Pr := ⟨0, seg26, seg27, seg28, [], by decide +kernel, by decide +kernel⟩
example : z.zZone.hull.contains z.core := by decide +kernel
end caseN10origembA
namespace caseN11origembA
def z : Center Pr := ⟨0, seg23, seg29, seg30, [], by decide +kernel, by decide +kernel⟩
example : z.zone.hull.contains z.zZone.hull := by decide +kernel
end caseN11origembA
namespace caseN12origembA
def z : Center Pr := ⟨0, seg6, seg31, seg32, [], by decide +kernel, by decide +kernel⟩
def b : Bar Pr := ⟨0, 3, by decide⟩
example : ∀ s ∈ z.cover, b.contains s.range := by decide +kernel
example : b.contains z.zone.hull := by decide +kernel
end caseN12origembA
namespace caseN13origembA
def z : Center Pr := ⟨0, seg33, seg34, seg35, [], by decide +kernel, by decide +kernel⟩
def b : Bar Pr := ⟨0, 3, by decide⟩
example : ∀ s ∈ z.zSegs, b.contains s.range := by decide +kernel
example : b.contains z.zZone.hull := by decide +kernel
end caseN13origembA
namespace caseN14origembA
def z : Center Pr := ⟨0, seg36, seg37, seg38, [], by decide +kernel, by decide +kernel⟩
example : z.a ∈ z.zSegs := by decide +kernel
end caseN14origembA
namespace caseN15origembA
def z : Center Pr := ⟨0, seg9, seg39, seg40, [], by decide +kernel, by decide +kernel⟩
example : z.zSegs.Sublist z.cover := by decide +kernel
end caseN15origembA
namespace caseN16origembA
def z : Center Pr := ⟨0, seg41, seg35, seg42, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg43
example : s ∈ z.zSegs ↔ s ∈ z.cover ∧ s.dir = z.a.dir := by decide +kernel
end caseN16origembA
namespace caseN17origembA
def z : Center Pr := ⟨0, seg44, seg45, seg46, [], by decide +kernel, by decide +kernel⟩
example : z.cover.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
example : z.zSegs = evens z.cover := by decide +kernel
end caseN17origembA
namespace caseN17altembA
def z : Center Pr := ⟨0, seg47, seg48, seg22, [seg9, seg49], by decide +kernel, by decide +kernel⟩
example : ¬ (z.cover.IsChain (fun a b => a.dir ≠ b.dir)) := by decide +kernel
example : ¬ (z.zSegs = evens z.cover) := by decide +kernel
end caseN17altembA
namespace caseN18origembA
def z : Center Pr := ⟨4, seg50, seg51, seg52, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg53, seg54, seg55, seg56, seg50, seg51, seg52]
def i : Nat := 4
def j : Nat := 7
example : window? xs i j = some z := by decide +kernel
example : z.start = i ∧ z.cover = xs.extract i j := by decide +kernel
end caseN18origembA
namespace caseN18winembA
def z : Center Pr := ⟨6, seg23, seg57, seg58, [seg59, seg60, seg61, seg62], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := []
def i : Nat := 7
def j : Nat := 0
example : ¬ (window? xs i j = some z) := by decide +kernel
example : ¬ (z.start = i ∧ z.cover = xs.extract i j) := by decide +kernel
end caseN18winembA
namespace caseN19origembA
def z : Center Pr := ⟨3, seg63, seg64, seg65, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg66, seg67, seg68, seg63, seg64, seg65]
def i : Nat := 3
def j : Nat := 6
example : xs.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
example : window? xs i j = some z := by decide +kernel
example : z.cover.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
end caseN19origembA
namespace caseN19altembA
def z : Center Pr := ⟨0, seg64, seg69, seg70, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg64, seg69, seg70]
def i : Nat := 0
def j : Nat := 3
example : ¬ (xs.IsChain (fun a b => a.dir ≠ b.dir)) := by decide +kernel
example : window? xs i j = some z := by decide +kernel
example : ¬ (z.cover.IsChain (fun a b => a.dir ≠ b.dir)) := by decide +kernel
end caseN19altembA
namespace caseN19winembA
def z : Center Pr := ⟨0, seg0, seg35, seg71, [seg72], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := []
def i : Nat := 0
def j : Nat := 0
example : xs.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
example : ¬ (window? xs i j = some z) := by decide +kernel
example : ¬ (z.cover.IsChain (fun a b => a.dir ≠ b.dir)) := by decide +kernel
end caseN19winembA
namespace caseN20origembA
def z : Center Pr := ⟨4, seg73, seg74, seg75, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg50, seg76, seg77, seg78, seg73, seg74, seg75]
def i : Nat := 4
def j : Nat := 7
example : xs.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
example : window? xs i j = some z := by decide +kernel
example : z.zSegs = evens (xs.extract i j) := by decide +kernel
end caseN20origembA
namespace caseN20altembA
def z : Center Pr := ⟨0, seg79, seg80, seg81, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg79, seg80, seg81]
def i : Nat := 0
def j : Nat := 3
example : ¬ (xs.IsChain (fun a b => a.dir ≠ b.dir)) := by decide +kernel
example : window? xs i j = some z := by decide +kernel
example : ¬ (z.zSegs = evens (xs.extract i j)) := by decide +kernel
end caseN20altembA
namespace caseN20winembA
def z : Center Pr := ⟨0, seg82, seg83, seg84, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg9]
def i : Nat := 0
def j : Nat := 0
example : xs.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
example : ¬ (window? xs i j = some z) := by decide +kernel
example : ¬ (z.zSegs = evens (xs.extract i j)) := by decide +kernel
end caseN20winembA
namespace caseN21origembA
def z : Center Pr := ⟨0, seg85, seg86, seg87, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg85, seg86, seg87, seg88, seg89]
def k : Nat := 3
example : z.thirdShapeAt .up xs k = true := by decide +kernel
example : 
      xs.extract z.start z.stop = z.cover ∧
      ( xs[k]? = some seg88 ∧ xs[k+1]? = some seg89 ∧
        (k + 1 = z.stop ∨ (k = z.stop ∧ z.leavesUp seg88)) ∧ z.thirdBuyEvent seg88 seg89) := by decide +kernel
end caseN21origembA
namespace caseN22origembA
def z : Center Pr := ⟨0, seg54, seg40, seg90, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg54, seg40, seg90, seg91, seg92]
def k : Nat := 3
example : z.thirdShapeAt .down xs k = true := by decide +kernel
example : 
      xs.extract z.start z.stop = z.cover ∧
      ( xs[k]? = some seg91 ∧ xs[k+1]? = some seg92 ∧
        (k + 1 = z.stop ∨ (k = z.stop ∧ z.leavesDown seg91)) ∧ z.thirdSellEvent seg91 seg92) := by decide +kernel
end caseN22origembA
namespace caseN23origembA
def z : Center Pr := ⟨3, seg93, seg41, seg94, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg93, seg95, seg12, seg93, seg41, seg94, seg96]
def d : Dir := .up
def k : Nat := 5
example : z.thirdShapeAt d xs k = true := by decide +kernel
example : k + 1 = z.stop ∨ k = z.stop := by decide +kernel
end caseN23origembA
namespace caseN24origembA
def z : Center Pr := ⟨0, seg44, seg32, seg97, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg44, seg32, seg97, seg98, seg99]
def d : Dir := .up
def k : Nat := 3
example : z.thirdAt d xs k = true := by decide +kernel
example : z.thirdShapeAt d xs k = true := by decide +kernel
end caseN24origembA
namespace caseN25origembA
def z : Center Pr := ⟨0, seg44, seg100, seg12, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg44, seg100, seg12, seg88, seg98]
def d : Dir := .up
def k : Nat := 3
example : z.thirdAt d xs k = true := by decide +kernel
example : z.start + 3 ≤ k := by decide +kernel
end caseN25origembA
namespace caseN26origembA
def z : Center Pr := ⟨0, seg101, seg102, seg103, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg101, seg102, seg103, seg14, seg104]
def d : Dir := .up
def k : Nat := 3
example : z.thirdAt d xs k = true := by decide +kernel
example : (List.range k).all (fun j => !z.thirdShapeAt d xs j) = true := by decide +kernel
end caseN26origembA
namespace caseN27origembA
def z : Center Pr := ⟨0, seg105, seg106, seg107, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg105, seg106, seg107, seg98, seg108]
def d : Dir := .up
def k : Nat := 3
def k' : Nat := 3
example : z.thirdAt d xs k = true := by decide +kernel
example : z.thirdAt d xs k' = true := by decide +kernel
example : k = k' := by decide +kernel
end caseN27origembA
namespace caseN28origembA
def z : Center Pr := ⟨0, seg109, seg48, seg110, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg109, seg48, seg110, seg79, seg111]
def d : Dir := .up
def k : Nat := 3
example : z.thirdAt d xs k = true ↔
      z.start + 3 ≤ k ∧ z.thirdShapeAt d xs k = true ∧
        (k + 1 = z.stop ∨ (k = z.stop ∧ z.thirdShapeAt d xs (z.stop - 1) = false)) := by decide +kernel
end caseN28origembA
namespace caseN29origembA
def z : Center Pr := ⟨0, seg112, seg97, seg113, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg112, seg97, seg113, seg103, seg114]
def d : Dir := .down
def k : Nat := 3
def k' : Nat := 3
example : xs.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
example : z.thirdShapeAt d xs k = true := by decide +kernel
example : z.thirdShapeAt d xs k' = true := by decide +kernel
example : k = k' := by decide +kernel
end caseN29origembA
namespace caseN29altembA
def z : Center Pr := ⟨0, seg115, seg116, seg93, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg115, seg116, seg93, seg117, seg117]
def d : Dir := .down
def k : Nat := 2
def k' : Nat := 3
example : ¬ (xs.IsChain (fun a b => a.dir ≠ b.dir)) := by decide +kernel
example : z.thirdShapeAt d xs k = true := by decide +kernel
example : z.thirdShapeAt d xs k' = true := by decide +kernel
example : ¬ (k = k') := by decide +kernel
end caseN29altembA
namespace caseN30origembA
def z : Center Pr := ⟨0, seg118, seg51, seg119, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg118, seg51, seg119, seg18, seg120, seg121, seg122]
def d : Dir := .down
def k : Nat := 3
example : xs.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
example : z.thirdAt d xs k = true ↔ z.start + 3 ≤ k ∧ z.thirdShapeAt d xs k = true := by decide +kernel
end caseN30origembA
namespace caseN30altembA
def z : Center Pr := ⟨0, seg89, seg123, seg124, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg89, seg123, seg124, seg98, seg104]
def d : Dir := .up
def k : Nat := 3
example : ¬ (xs.IsChain (fun a b => a.dir ≠ b.dir)) := by decide +kernel
example : ¬ (z.thirdAt d xs k = true ↔ z.start + 3 ≤ k ∧ z.thirdShapeAt d xs k = true) := by decide +kernel
end caseN30altembA
namespace caseN31origembA
def z : Center Pr := ⟨2, seg125, seg126, seg127, [seg128], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg129, seg50, seg125, seg126, seg127, seg128, seg79]
def d : Dir := .up
example : z.thirdAt d xs (z.stop - 1) = true := by decide +kernel
example : z.more ≠ [] := by decide +kernel
end caseN31origembA
namespace caseN32origembA
def z : Center Pr := ⟨0, seg130, seg131, seg37, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg130, seg131, seg37, seg132, seg133]
def d : Dir := .up
example : z.more = [] := by decide +kernel
example : z.thirdShapeAt d xs z.stop = true := by decide +kernel
example : z.thirdAt d xs z.stop = true ↔ z.thirdShapeAt d xs (z.stop - 1) = false := by decide +kernel
end caseN32origembA
namespace caseN33origembA
def z : Center Pr := ⟨0, seg36, seg13, seg12, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg36, seg13, seg12, seg104, seg104]
def d : Dir := .up
def k : Nat := 3
example : z.departureIndex? d xs = some k ↔ z.thirdAt d xs k = true := by decide +kernel
end caseN33origembA
namespace caseN34origembA
def z : Center Pr := ⟨0, seg134, seg5, seg54, [seg121], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg134, seg5, seg54, seg121, seg88]
def k : Nat := 3
example : z.thirdBuyAt xs k = true ↔ z.departureIndex? .up xs = some k := by decide +kernel
end caseN34origembA
namespace caseN35origembA
def z : Center Pr := ⟨1, seg75, seg52, seg73, [seg21], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg135, seg75, seg52, seg73, seg21, seg136]
def k : Nat := 4
example : z.thirdSellAt xs k = true ↔ z.departureIndex? .down xs = some k := by decide +kernel
end caseN35origembA
namespace caseN36origembA
def z : Center Pr := ⟨0, seg134, seg137, seg138, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg134, seg137, seg138, seg73, seg139]
example : z.destroyed xs = ([Dir.up, .down].any fun d => (List.range xs.length).any (z.thirdAt d xs)) := by decide +kernel
end caseN36origembA
namespace caseN37origembA
def z : Center Pr := ⟨0, seg73, seg140, seg141, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg88
example : ¬ (z.leavesUp s ∧ z.leavesDown s) := by decide +kernel
end caseN37origembA
namespace caseN38origembA
def z : Center Pr := ⟨0, seg23, seg142, seg143, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := seg52
def back : Seg Pr := seg73
example : ¬ (z.thirdBuyEvent leave back ∧ z.thirdSellEvent leave back) := by decide +kernel
end caseN38origembA
namespace caseN39origembA
def z : Center Pr := ⟨0, seg23, seg144, seg145, [], by decide +kernel, by decide +kernel⟩
def l₁ : Seg Pr := seg146
def l₂ : Seg Pr := seg147
def back : Seg Pr := seg3
example : ¬ (z.thirdBuyEvent l₁ back ∧ z.thirdSellEvent l₂ back) := by decide +kernel
end caseN39origembA
namespace caseN40origembA
def z : Center Pr := ⟨0, seg116, seg148, seg100, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg116, seg148, seg100, seg104, seg96]
def k : Nat := 3
example : ¬ (z.thirdShapeAt .up xs k = true ∧ z.thirdShapeAt .down xs k = true) := by decide +kernel
end caseN40origembA
namespace caseN41origembA
def z : Center Pr := ⟨0, seg149, seg150, seg80, [seg54], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg149, seg150, seg80, seg54, seg96]
def k : Nat := 3
def k' : Nat := 0
example : ¬ (z.thirdAt .up xs k = true ∧ z.thirdAt .down xs k' = true) := by decide +kernel
end caseN41origembA
namespace caseN42origembA
def z : Center Pr := ⟨0, seg21, seg137, seg151, [seg152], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg21, seg137, seg151, seg152, seg104]
def k : Nat := 3
def k' : Nat := 0
example : ¬ (z.thirdBuyAt xs k = true ∧ z.thirdSellAt xs k' = true) := by decide +kernel
end caseN42origembA
namespace caseN43origembA
def z : Center Pr := ⟨0, seg109, seg31, seg153, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg109, seg31, seg153, seg154, seg79]
example : ¬ ((z.departureIndex? .up xs).isSome = true ∧ (z.departureIndex? .down xs).isSome = true) := by decide +kernel
end caseN43origembA
namespace caseN44origembA
def z : Center Pr := ⟨0, seg155, seg68, seg156, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg103
example : ¬ z.extendsWith s ↔ z.leavesUp s ∨ z.leavesDown s := by decide +kernel
end caseN44origembA
namespace caseN45origembA
def z : Center Pr := ⟨0, seg18, seg142, seg157, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg103
example : (z.extendsWith s ∧ ¬ z.leavesUp s ∧ ¬ z.leavesDown s) ∨
    (¬ z.extendsWith s ∧ z.leavesUp s ∧ ¬ z.leavesDown s) ∨
    (¬ z.extendsWith s ∧ ¬ z.leavesUp s ∧ z.leavesDown s) := by decide +kernel
end caseN45origembA
namespace caseN46origembA
def z : Center Pr := ⟨0, seg50, seg158, seg159, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg44
example : s.range.hi = z.core.lo := by decide +kernel
example : z.extendsWith s := by decide +kernel
end caseN46origembA
namespace caseN47origembA
def z : Center Pr := ⟨0, seg9, seg126, seg160, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg6
example : s.range.lo = z.core.hi := by decide +kernel
example : z.extendsWith s := by decide +kernel
end caseN47origembA
namespace caseN48origembA
def z : Center Pr := ⟨0, seg9, seg161, seg162, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := seg163
def back : Seg Pr := seg12
example : z.thirdBuyEvent leave back := by decide +kernel
example : ¬ z.extendsWith back := by decide +kernel
end caseN48origembA
namespace caseN49origembA
def z : Center Pr := ⟨0, seg0, seg164, seg165, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := seg13
def back : Seg Pr := seg166
example : z.thirdSellEvent leave back := by decide +kernel
example : ¬ z.extendsWith back := by decide +kernel
end caseN49origembA
namespace caseN50origembA
def z : Center Pr := ⟨0, seg50, seg167, seg152, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := seg168
def back : Seg Pr := seg169
example : back.range.hi = z.core.lo := by decide +kernel
example : ¬ z.thirdSellEvent leave back := by decide +kernel
end caseN50origembA
namespace caseN51origembA
def z : Center Pr := ⟨0, seg9, seg145, seg170, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := seg25
def back : Seg Pr := seg171
example : back.range.lo = z.core.hi := by decide +kernel
example : ¬ z.thirdBuyEvent leave back := by decide +kernel
end caseN51origembA
namespace caseN52origembA
def z : Center Pr := ⟨3, seg26, seg172, seg173, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg163, seg174, seg156, seg26, seg172, seg173, seg73]
def i : Nat := 3
def j : Nat := 6
def s : Seg Pr := seg73
example : window? xs i j = some z := by decide +kernel
example : xs[j]? = some s := by decide +kernel
example : (window? xs i (j+1)).isSome = true ↔ z.extendsWith s := by decide +kernel
end caseN52origembA
namespace caseN52winembA
def z : Center Pr := ⟨0, seg89, seg175, seg176, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg170]
def i : Nat := 7
def j : Nat := 0
def s : Seg Pr := seg170
example : ¬ (window? xs i j = some z) := by decide +kernel
example : xs[j]? = some s := by decide +kernel
example : ¬ ((window? xs i (j+1)).isSome = true ↔ z.extendsWith s) := by decide +kernel
end caseN52winembA
namespace caseN53origembA
def z : Center Pr := ⟨3, seg23, seg177, seg40, [], by decide +kernel, by decide +kernel⟩
def z' : Center Pr := ⟨3, seg23, seg177, seg40, [seg178], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg19, seg75, seg179, seg23, seg177, seg40, seg178]
def i : Nat := 3
def j : Nat := 6
example : window? xs i j = some z := by decide +kernel
example : window? xs i (j+1) = some z' := by decide +kernel
example : z'.core = z.core := by decide +kernel
end caseN53origembA
namespace caseN53oldWinembA
def z : Center Pr := ⟨0, seg73, seg131, seg180, [], by decide +kernel, by decide +kernel⟩
def z' : Center Pr := ⟨4, seg181, seg182, seg183, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg183, seg184, seg123, seg27, seg181, seg182, seg183]
def i : Nat := 4
def j : Nat := 6
example : ¬ (window? xs i j = some z) := by decide +kernel
example : window? xs i (j+1) = some z' := by decide +kernel
example : ¬ (z'.core = z.core) := by decide +kernel
end caseN53oldWinembA
namespace caseN53newWinembA
def z : Center Pr := ⟨4, seg52, seg94, seg13, [], by decide +kernel, by decide +kernel⟩
def z' : Center Pr := ⟨0, seg155, seg185, seg131, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg96, seg186, seg36, seg187, seg52, seg94, seg13]
def i : Nat := 4
def j : Nat := 7
example : window? xs i j = some z := by decide +kernel
example : ¬ (window? xs i (j+1) = some z') := by decide +kernel
example : ¬ (z'.core = z.core) := by decide +kernel
end caseN53newWinembA
namespace caseN54origembA
def z : Center Pr := ⟨3, seg155, seg165, seg188, [], by decide +kernel, by decide +kernel⟩
def z' : Center Pr := ⟨3, seg155, seg165, seg188, [seg189], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg190, seg191, seg61, seg155, seg165, seg188, seg189]
def i : Nat := 3
def j : Nat := 6
def s : Seg Pr := seg189
example : window? xs i j = some z := by decide +kernel
example : xs[j]? = some s := by decide +kernel
example : window? xs i (j+1) = some z' := by decide +kernel
example : z'.cover = z.cover ++ [s] := by decide +kernel
end caseN54origembA
namespace caseN54oldWinembA
def z : Center Pr := ⟨0, seg177, seg192, seg193, [seg194, seg195, seg196, seg129], by decide +kernel, by decide +kernel⟩
def z' : Center Pr := ⟨2, seg130, seg27, seg197, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg188, seg150, seg130, seg27, seg197]
def i : Nat := 2
def j : Nat := 4
def s : Seg Pr := seg197
example : ¬ (window? xs i j = some z) := by decide +kernel
example : xs[j]? = some s := by decide +kernel
example : window? xs i (j+1) = some z' := by decide +kernel
example : ¬ (z'.cover = z.cover ++ [s]) := by decide +kernel
end caseN54oldWinembA
namespace caseN54newWinembA
def z : Center Pr := ⟨1, seg14, seg198, seg85, [], by decide +kernel, by decide +kernel⟩
def z' : Center Pr := ⟨0, seg9, seg199, seg71, [seg9, seg193], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg3, seg14, seg198, seg85, seg79]
def i : Nat := 1
def j : Nat := 4
def s : Seg Pr := seg79
example : window? xs i j = some z := by decide +kernel
example : xs[j]? = some s := by decide +kernel
example : ¬ (window? xs i (j+1) = some z') := by decide +kernel
example : ¬ (z'.cover = z.cover ++ [s]) := by decide +kernel
end caseN54newWinembA
namespace caseN55origembA
def z : Center Pr := ⟨3, seg9, seg150, seg200, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg95, seg89, seg201, seg9, seg150, seg200, seg85]
def i : Nat := 3
def j : Nat := 6
def s : Seg Pr := seg85
example : window? xs i j = some z := by decide +kernel
example : xs[j]? = some s := by decide +kernel
example : window? xs i (j+1) = none ↔ z.leavesUp s ∨ z.leavesDown s := by decide +kernel
end caseN55origembA
namespace caseN55winembA
def z : Center Pr := ⟨0, seg202, seg46, seg203, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg97]
def i : Nat := 7
def j : Nat := 0
def s : Seg Pr := seg97
example : ¬ (window? xs i j = some z) := by decide +kernel
example : xs[j]? = some s := by decide +kernel
example : ¬ (window? xs i (j+1) = none ↔ z.leavesUp s ∨ z.leavesDown s) := by decide +kernel
end caseN55winembA
namespace caseN56origembA
def z : Center Pr := ⟨1, seg116, seg204, seg80, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg175, seg116, seg204, seg80, seg120, seg205]
example : z.destroyed xs = true := by decide +kernel
example : (List.range xs.length).any (fun k => match xs[k+1]? with | none => false | some back => decide ((k+1 = z.stop ∨ k = z.stop) ∧ (z.leavesUp back ∨ z.leavesDown back))) = true := by decide +kernel
end caseN56origembA
namespace caseN57origembA
def xs : List (Seg Pr) := [seg3, seg206, seg180]
def i : Nat := 0
example : CanSeedCenter xs i = true ↔ (window? xs i (i+3)).isSome = true := by decide +kernel
end caseN57origembA
namespace caseN58origembA
def z : Center Pr := ⟨0, seg3, seg8, seg28, [], by decide +kernel, by decide +kernel⟩
abbrev f := embA
example : (centerMapEmb f z).zone = coreHullMapEmb f z.zone := by decide +kernel
end caseN58origembA
namespace caseN58origembB
def z : Center Pr := ⟨0, seg3, seg8, seg28, [], by decide +kernel, by decide +kernel⟩
abbrev f := embB
example : (centerMapEmb f z).zone = coreHullMapEmb f z.zone := by decide +kernel
end caseN58origembB
namespace caseN59origembA
def z : Center Pr := ⟨0, seg116, seg207, seg208, [], by decide +kernel, by decide +kernel⟩
example : z.dual.zone = dualCoreHull z.zone := by decide +kernel
end caseN59origembA
namespace caseN60origembA
def z : Center Pr := ⟨0, seg9, seg30, seg170, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg89
abbrev f := embA
example : (centerMapEmb f z).extendsWith (s.mapEmb f) ↔ z.extendsWith s := by decide +kernel
end caseN60origembA
namespace caseN60origembB
def z : Center Pr := ⟨0, seg9, seg30, seg170, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg89
abbrev f := embB
example : (centerMapEmb f z).extendsWith (s.mapEmb f) ↔ z.extendsWith s := by decide +kernel
end caseN60origembB
namespace caseN61origembA
def z : Center Pr := ⟨0, seg26, seg57, seg10, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg138
abbrev f := embA
example : (centerMapEmb f z).leavesUp (s.mapEmb f) ↔ z.leavesUp s := by decide +kernel
end caseN61origembA
namespace caseN61origembB
def z : Center Pr := ⟨0, seg26, seg57, seg10, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg138
abbrev f := embB
example : (centerMapEmb f z).leavesUp (s.mapEmb f) ↔ z.leavesUp s := by decide +kernel
end caseN61origembB
namespace caseN62origembA
def z : Center Pr := ⟨0, seg155, seg84, seg159, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg206
abbrev f := embA
example : (centerMapEmb f z).leavesDown (s.mapEmb f) ↔ z.leavesDown s := by decide +kernel
end caseN62origembA
namespace caseN62origembB
def z : Center Pr := ⟨0, seg155, seg84, seg159, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg206
abbrev f := embB
example : (centerMapEmb f z).leavesDown (s.mapEmb f) ↔ z.leavesDown s := by decide +kernel
end caseN62origembB
namespace caseN63origembA
def z : Center Pr := ⟨0, seg130, seg105, seg209, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := seg128
def back : Seg Pr := seg210
abbrev f := embA
example : (centerMapEmb f z).thirdBuyEvent (leave.mapEmb f) (back.mapEmb f) ↔
      z.thirdBuyEvent leave back := by decide +kernel
end caseN63origembA
namespace caseN63origembB
def z : Center Pr := ⟨0, seg130, seg105, seg209, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := seg128
def back : Seg Pr := seg210
abbrev f := embB
example : (centerMapEmb f z).thirdBuyEvent (leave.mapEmb f) (back.mapEmb f) ↔
      z.thirdBuyEvent leave back := by decide +kernel
end caseN63origembB
namespace caseN64origembA
def z : Center Pr := ⟨0, seg211, seg17, seg212, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := seg22
def back : Seg Pr := seg159
abbrev f := embA
example : (centerMapEmb f z).thirdSellEvent (leave.mapEmb f) (back.mapEmb f) ↔
      z.thirdSellEvent leave back := by decide +kernel
end caseN64origembA
namespace caseN64origembB
def z : Center Pr := ⟨0, seg211, seg17, seg212, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := seg22
def back : Seg Pr := seg159
abbrev f := embB
example : (centerMapEmb f z).thirdSellEvent (leave.mapEmb f) (back.mapEmb f) ↔
      z.thirdSellEvent leave back := by decide +kernel
end caseN64origembB
namespace caseN65origembA
def z : Center Pr := ⟨0, seg213, seg13, seg41, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg213, seg13, seg41, seg3, seg108]
abbrev f := embA
example : (centerMapEmb f z).destroyed (xs.map (Seg.mapEmb f)) = z.destroyed xs := by decide +kernel
end caseN65origembA
namespace caseN65origembB
def z : Center Pr := ⟨0, seg213, seg13, seg41, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg213, seg13, seg41, seg3, seg108]
abbrev f := embB
example : (centerMapEmb f z).destroyed (xs.map (Seg.mapEmb f)) = z.destroyed xs := by decide +kernel
end caseN65origembB
namespace caseN66origembA
def z : Center Pr := ⟨0, seg134, seg183, seg13, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg214
example : z.dual.extendsWith (dualSeg s) ↔ z.extendsWith s := by decide +kernel
end caseN66origembA
namespace caseN67origembA
def z : Center Pr := ⟨0, seg26, seg29, seg215, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg216
example : z.dual.leavesUp (dualSeg s) ↔ z.leavesDown s := by decide +kernel
end caseN67origembA
namespace caseN68origembA
def z : Center Pr := ⟨0, seg15, seg217, seg8, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg170
example : z.dual.leavesDown (dualSeg s) ↔ z.leavesUp s := by decide +kernel
end caseN68origembA
namespace caseN69origembA
def z : Center Pr := ⟨0, seg9, seg157, seg191, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := seg89
def back : Seg Pr := seg23
example : z.dual.thirdBuyEvent (dualSeg leave) (dualSeg back) ↔ z.thirdSellEvent leave back := by decide +kernel
end caseN69origembA
namespace caseN70origembA
def z : Center Pr := ⟨0, seg89, seg210, seg77, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := seg96
def back : Seg Pr := seg18
example : z.dual.thirdSellEvent (dualSeg leave) (dualSeg back) ↔ z.thirdBuyEvent leave back := by decide +kernel
end caseN70origembA
namespace caseN71origembA
def z : Center Pr := ⟨2, seg37, seg218, seg41, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg219, seg43, seg37, seg218, seg41, seg220, seg166]
def k : Nat := 0
example : z.dual.thirdBuyAt (xs.map dualSeg) k = z.thirdSellAt xs k := by decide +kernel
end caseN71origembA
namespace caseN72origembA
def z : Center Pr := ⟨0, seg55, seg221, seg23, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg55, seg221, seg23, seg3, seg3]
def k : Nat := 0
example : z.dual.thirdSellAt (xs.map dualSeg) k = z.thirdBuyAt xs k := by decide +kernel
end caseN72origembA
namespace caseN73origembA
def z : Center Pr := ⟨0, seg222, seg52, seg12, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg222, seg52, seg12, seg79, seg88]
example : z.dual.destroyed (xs.map dualSeg) = z.destroyed xs := by decide +kernel
end caseN73origembA
end Ord
namespace Rev
abbrev Pr := OrderDual (Fin 4)
local instance (n : Nat) : OfNat Pr n := ⟨OrderDual.toDual (OfNat.ofNat n : Fin 4)⟩
def embA : OrderEmb Pr (OrderDual (Fin 8)) := ⟨fun x => (⟨x.val + 3, by have := x.isLt; omega⟩ : Fin 8), by decide +kernel⟩
def embB : OrderEmb Pr (OrderDual (Fin 8)) := ⟨fun x => (⟨1 + 2*x.val, by have := x.isLt; omega⟩ : Fin 8), by decide +kernel⟩
def seg0 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨0, 1, by decide⟩, 2, 2, by decide, by decide⟩
def seg1 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 2, by decide⟩, 0, 2, by decide, by decide⟩
def seg2 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 1, by decide⟩, 2, 3, by decide, by decide⟩
def seg3 : Seg Pr := ⟨.down, ⟨1, 1, by decide⟩, ⟨0, 1, by decide⟩, 1, 1, by decide, by decide⟩
def seg4 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 2, by decide⟩, 1, 2, by decide, by decide⟩
def seg5 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨1, 1, by decide⟩, 2, 2, by decide, by decide⟩
def seg6 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨2, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg7 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 0, by decide⟩, 0, 0, by decide, by decide⟩
def seg8 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 2, by decide⟩, 2, 3, by decide, by decide⟩
def seg9 : Seg Pr := ⟨.down, ⟨2, 2, by decide⟩, ⟨2, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg10 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 0, by decide⟩, 3, 3, by decide, by decide⟩
def seg11 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 2, by decide⟩, 2, 1, by decide, by decide⟩
def seg12 : Seg Pr := ⟨.down, ⟨1, 1, by decide⟩, ⟨2, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg13 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 1, by decide⟩, 0, 0, by decide, by decide⟩
def seg14 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨0, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg15 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨1, 2, by decide⟩, 2, 1, by decide, by decide⟩
def seg16 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨2, 2, by decide⟩, 3, 2, by decide, by decide⟩
def seg17 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 0, by decide⟩, 2, 1, by decide, by decide⟩
def seg18 : Seg Pr := ⟨.down, ⟨2, 2, by decide⟩, ⟨1, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg19 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 2, by decide⟩, 3, 1, by decide, by decide⟩
def seg20 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 2, by decide⟩, 3, 2, by decide, by decide⟩
def seg21 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨1, 1, by decide⟩, 1, 1, by decide, by decide⟩
def seg22 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨2, 2, by decide⟩, 3, 3, by decide, by decide⟩
def seg23 : Seg Pr := ⟨.down, ⟨2, 2, by decide⟩, ⟨1, 1, by decide⟩, 2, 2, by decide, by decide⟩
def seg24 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 0, by decide⟩, 1, 0, by decide, by decide⟩
def seg25 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨2, 2, by decide⟩, 3, 1, by decide, by decide⟩
def seg26 : Seg Pr := ⟨.down, ⟨2, 2, by decide⟩, ⟨0, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg27 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨1, 2, by decide⟩, 3, 1, by decide, by decide⟩
def seg28 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 0, by decide⟩, 3, 2, by decide, by decide⟩
def seg29 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 0, by decide⟩, 1, 3, by decide, by decide⟩
def seg30 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨2, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg31 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg32 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 0, by decide⟩, 1, 2, by decide, by decide⟩
def seg33 : Seg Pr := ⟨.up, ⟨2, 1, by decide⟩, ⟨0, 1, by decide⟩, 1, 1, by decide, by decide⟩
def seg34 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 2, by decide⟩, 1, 3, by decide, by decide⟩
def seg35 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 1, by decide⟩, 3, 3, by decide, by decide⟩
def seg36 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨1, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg37 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 1, by decide⟩, 1, 0, by decide, by decide⟩
def seg38 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 1, by decide⟩, 2, 2, by decide, by decide⟩
def seg39 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 2, by decide⟩, 2, 3, by decide, by decide⟩
def seg40 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨1, 1, by decide⟩, 3, 2, by decide, by decide⟩
def seg41 : Seg Pr := ⟨.down, ⟨2, 2, by decide⟩, ⟨0, 0, by decide⟩, 2, 2, by decide, by decide⟩
def seg42 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 1, by decide⟩, 3, 2, by decide, by decide⟩
def seg43 : Seg Pr := ⟨.down, ⟨3, 3, by decide⟩, ⟨1, 2, by decide⟩, 3, 3, by decide, by decide⟩
def seg44 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨2, 2, by decide⟩, 2, 1, by decide, by decide⟩
def seg45 : Seg Pr := ⟨.up, ⟨3, 0, by decide⟩, ⟨0, 0, by decide⟩, 1, 2, by decide, by decide⟩
def seg46 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 1, by decide⟩, 1, 3, by decide, by decide⟩
def seg47 : Seg Pr := ⟨.up, ⟨2, 1, by decide⟩, ⟨1, 1, by decide⟩, 2, 1, by decide, by decide⟩
def seg48 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 0, by decide⟩, 2, 0, by decide, by decide⟩
def seg49 : Seg Pr := ⟨.up, ⟨1, 1, by decide⟩, ⟨2, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg50 : Seg Pr := ⟨.down, ⟨1, 1, by decide⟩, ⟨0, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg51 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨2, 2, by decide⟩, 1, 0, by decide, by decide⟩
def seg52 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 0, by decide⟩, 0, 1, by decide, by decide⟩
def seg53 : Seg Pr := ⟨.down, ⟨1, 0, by decide⟩, ⟨0, 0, by decide⟩, 1, 0, by decide, by decide⟩
def seg54 : Seg Pr := ⟨.down, ⟨1, 0, by decide⟩, ⟨2, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg55 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨2, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg56 : Seg Pr := ⟨.down, ⟨1, 0, by decide⟩, ⟨0, 2, by decide⟩, 0, 1, by decide, by decide⟩
def seg57 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨1, 2, by decide⟩, 3, 3, by decide, by decide⟩
def seg58 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 1, by decide⟩, 3, 2, by decide, by decide⟩
def seg59 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 0, by decide⟩, 2, 3, by decide, by decide⟩
def seg60 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨0, 0, by decide⟩, 2, 3, by decide, by decide⟩
def seg61 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 0, by decide⟩, 1, 3, by decide, by decide⟩
def seg62 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 1, by decide⟩, 1, 2, by decide, by decide⟩
def seg63 : Seg Pr := ⟨.up, ⟨3, 0, by decide⟩, ⟨0, 1, by decide⟩, 3, 0, by decide, by decide⟩
def seg64 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨0, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg65 : Seg Pr := ⟨.up, ⟨3, 2, by decide⟩, ⟨0, 0, by decide⟩, 3, 2, by decide, by decide⟩
def seg66 : Seg Pr := ⟨.down, ⟨1, 0, by decide⟩, ⟨2, 2, by decide⟩, 1, 0, by decide, by decide⟩
def seg67 : Seg Pr := ⟨.up, ⟨3, 1, by decide⟩, ⟨1, 1, by decide⟩, 1, 1, by decide, by decide⟩
def seg68 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨0, 1, by decide⟩, 1, 2, by decide, by decide⟩
def seg69 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 2, by decide⟩, 0, 1, by decide, by decide⟩
def seg70 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 1, by decide⟩, 2, 0, by decide, by decide⟩
def seg71 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 1, by decide⟩, 3, 3, by decide, by decide⟩
def seg72 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨1, 2, by decide⟩, 3, 2, by decide, by decide⟩
def seg73 : Seg Pr := ⟨.down, ⟨1, 1, by decide⟩, ⟨1, 1, by decide⟩, 1, 1, by decide, by decide⟩
def seg74 : Seg Pr := ⟨.up, ⟨2, 0, by decide⟩, ⟨1, 2, by decide⟩, 2, 0, by decide, by decide⟩
def seg75 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨1, 1, by decide⟩, 1, 1, by decide, by decide⟩
def seg76 : Seg Pr := ⟨.up, ⟨0, 0, by decide⟩, ⟨0, 1, by decide⟩, 0, 0, by decide, by decide⟩
def seg77 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 0, by decide⟩, 2, 2, by decide, by decide⟩
def seg78 : Seg Pr := ⟨.up, ⟨2, 1, by decide⟩, ⟨0, 1, by decide⟩, 2, 2, by decide, by decide⟩
def seg79 : Seg Pr := ⟨.down, ⟨0, 0, by decide⟩, ⟨1, 2, by decide⟩, 0, 0, by decide, by decide⟩
def seg80 : Seg Pr := ⟨.down, ⟨1, 0, by decide⟩, ⟨1, 1, by decide⟩, 0, 0, by decide, by decide⟩
def seg81 : Seg Pr := ⟨.up, ⟨1, 0, by decide⟩, ⟨0, 0, by decide⟩, 1, 1, by decide, by decide⟩
def seg82 : Seg Pr := ⟨.up, ⟨2, 2, by decide⟩, ⟨1, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg83 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 1, by decide⟩, 0, 3, by decide, by decide⟩
def seg84 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨2, 2, by decide⟩, 0, 3, by decide, by decide⟩
def seg85 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨0, 0, by decide⟩, 2, 2, by decide, by decide⟩
def seg86 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨0, 1, by decide⟩, 1, 1, by decide, by decide⟩
def seg87 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨2, 2, by decide⟩, 2, 3, by decide, by decide⟩
def seg88 : Seg Pr := ⟨.down, ⟨0, 0, by decide⟩, ⟨0, 1, by decide⟩, 0, 0, by decide, by decide⟩
def seg89 : Seg Pr := ⟨.down, ⟨1, 1, by decide⟩, ⟨0, 0, by decide⟩, 1, 1, by decide, by decide⟩
def seg90 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨0, 1, by decide⟩, 1, 1, by decide, by decide⟩
def seg91 : Seg Pr := ⟨.down, ⟨3, 3, by decide⟩, ⟨0, 0, by decide⟩, 3, 3, by decide, by decide⟩
def seg92 : Seg Pr := ⟨.up, ⟨3, 2, by decide⟩, ⟨1, 1, by decide⟩, 2, 3, by decide, by decide⟩
def seg93 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨1, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg94 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨0, 0, by decide⟩, 2, 1, by decide, by decide⟩
def seg95 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨0, 0, by decide⟩, 2, 0, by decide, by decide⟩
def seg96 : Seg Pr := ⟨.down, ⟨0, 0, by decide⟩, ⟨1, 1, by decide⟩, 0, 0, by decide, by decide⟩
def seg97 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨1, 1, by decide⟩, 3, 3, by decide, by decide⟩
def seg98 : Seg Pr := ⟨.down, ⟨0, 0, by decide⟩, ⟨0, 2, by decide⟩, 0, 0, by decide, by decide⟩
def seg99 : Seg Pr := ⟨.down, ⟨1, 0, by decide⟩, ⟨1, 1, by decide⟩, 1, 0, by decide, by decide⟩
def seg100 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 1, by decide⟩, 0, 2, by decide, by decide⟩
def seg101 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨1, 2, by decide⟩, 3, 3, by decide, by decide⟩
def seg102 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨1, 2, by decide⟩, 2, 1, by decide, by decide⟩
def seg103 : Seg Pr := ⟨.down, ⟨3, 3, by decide⟩, ⟨1, 1, by decide⟩, 3, 3, by decide, by decide⟩
def seg104 : Seg Pr := ⟨.down, ⟨0, 0, by decide⟩, ⟨2, 2, by decide⟩, 0, 0, by decide, by decide⟩
def seg105 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 1, by decide⟩, 1, 3, by decide, by decide⟩
def seg106 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨2, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg107 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨0, 2, by decide⟩, 3, 3, by decide, by decide⟩
def seg108 : Seg Pr := ⟨.down, ⟨0, 0, by decide⟩, ⟨0, 0, by decide⟩, 0, 0, by decide, by decide⟩
def seg109 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨2, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg110 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨1, 1, by decide⟩, 3, 2, by decide, by decide⟩
def seg111 : Seg Pr := ⟨.down, ⟨1, 0, by decide⟩, ⟨1, 2, by decide⟩, 1, 0, by decide, by decide⟩
def seg112 : Seg Pr := ⟨.up, ⟨2, 0, by decide⟩, ⟨0, 2, by decide⟩, 0, 0, by decide, by decide⟩
def seg113 : Seg Pr := ⟨.up, ⟨3, 1, by decide⟩, ⟨2, 2, by decide⟩, 3, 3, by decide, by decide⟩
def seg114 : Seg Pr := ⟨.up, ⟨3, 3, by decide⟩, ⟨2, 2, by decide⟩, 3, 3, by decide, by decide⟩
def seg115 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨2, 2, by decide⟩, 3, 1, by decide, by decide⟩
def seg116 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨1, 1, by decide⟩, 2, 2, by decide, by decide⟩
def seg117 : Seg Pr := ⟨.up, ⟨3, 3, by decide⟩, ⟨1, 2, by decide⟩, 3, 3, by decide, by decide⟩
def seg118 : Seg Pr := ⟨.up, ⟨1, 1, by decide⟩, ⟨0, 1, by decide⟩, 1, 1, by decide, by decide⟩
def seg119 : Seg Pr := ⟨.up, ⟨3, 0, by decide⟩, ⟨1, 2, by decide⟩, 3, 2, by decide, by decide⟩
def seg120 : Seg Pr := ⟨.up, ⟨2, 2, by decide⟩, ⟨2, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg121 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 1, by decide⟩, 0, 3, by decide, by decide⟩
def seg122 : Seg Pr := ⟨.up, ⟨3, 1, by decide⟩, ⟨0, 0, by decide⟩, 3, 2, by decide, by decide⟩
def seg123 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 2, by decide⟩, 3, 2, by decide, by decide⟩
def seg124 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨1, 1, by decide⟩, 2, 0, by decide, by decide⟩
def seg125 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨0, 1, by decide⟩, 2, 1, by decide, by decide⟩
def seg126 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨2, 2, by decide⟩, 2, 3, by decide, by decide⟩
def seg127 : Seg Pr := ⟨.down, ⟨1, 0, by decide⟩, ⟨0, 0, by decide⟩, 0, 0, by decide, by decide⟩
def seg128 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨0, 2, by decide⟩, 2, 0, by decide, by decide⟩
def seg129 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 2, by decide⟩, 1, 2, by decide, by decide⟩
def seg130 : Seg Pr := ⟨.down, ⟨2, 2, by decide⟩, ⟨0, 1, by decide⟩, 2, 2, by decide, by decide⟩
def seg131 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨2, 2, by decide⟩, 0, 0, by decide, by decide⟩
def seg132 : Seg Pr := ⟨.down, ⟨1, 0, by decide⟩, ⟨1, 1, by decide⟩, 0, 1, by decide, by decide⟩
def seg133 : Seg Pr := ⟨.down, ⟨1, 0, by decide⟩, ⟨1, 1, by decide⟩, 1, 1, by decide, by decide⟩
def seg134 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨1, 1, by decide⟩, 1, 2, by decide, by decide⟩
def seg135 : Seg Pr := ⟨.down, ⟨1, 0, by decide⟩, ⟨0, 1, by decide⟩, 0, 1, by decide, by decide⟩
def seg136 : Seg Pr := ⟨.up, ⟨3, 2, by decide⟩, ⟨1, 2, by decide⟩, 2, 3, by decide, by decide⟩
def seg137 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨2, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg138 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨0, 0, by decide⟩, 3, 3, by decide, by decide⟩
def seg139 : Seg Pr := ⟨.down, ⟨1, 0, by decide⟩, ⟨0, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg140 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨0, 2, by decide⟩, 0, 2, by decide, by decide⟩
def seg141 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 1, by decide⟩, 3, 1, by decide, by decide⟩
def seg142 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 1, by decide⟩, 3, 2, by decide, by decide⟩
def seg143 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨2, 2, by decide⟩, 2, 0, by decide, by decide⟩
def seg144 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 1, by decide⟩, 0, 1, by decide, by decide⟩
def seg145 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 2, by decide⟩, 1, 0, by decide, by decide⟩
def seg146 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨0, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg147 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨1, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg148 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨0, 1, by decide⟩, 2, 2, by decide, by decide⟩
def seg149 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨1, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg150 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 1, by decide⟩, 1, 1, by decide, by decide⟩
def seg151 : Seg Pr := ⟨.down, ⟨1, 0, by decide⟩, ⟨1, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg152 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 2, by decide⟩, 0, 3, by decide, by decide⟩
def seg153 : Seg Pr := ⟨.down, ⟨1, 0, by decide⟩, ⟨0, 1, by decide⟩, 1, 1, by decide, by decide⟩
def seg154 : Seg Pr := ⟨.up, ⟨0, 0, by decide⟩, ⟨0, 0, by decide⟩, 0, 0, by decide, by decide⟩
def seg155 : Seg Pr := ⟨.down, ⟨1, 1, by decide⟩, ⟨1, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg156 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨0, 0, by decide⟩, 2, 2, by decide, by decide⟩
def seg157 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 1, by decide⟩, 3, 3, by decide, by decide⟩
def seg158 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 0, by decide⟩, 3, 1, by decide, by decide⟩
def seg159 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 2, by decide⟩, 3, 3, by decide, by decide⟩
def seg160 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨2, 2, by decide⟩, 2, 1, by decide, by decide⟩
def seg161 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 0, by decide⟩, 2, 2, by decide, by decide⟩
def seg162 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 2, by decide⟩, 2, 3, by decide, by decide⟩
def seg163 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨2, 2, by decide⟩, 0, 1, by decide, by decide⟩
def seg164 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 2, by decide⟩, 3, 1, by decide, by decide⟩
def seg165 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 1, by decide⟩, 2, 2, by decide, by decide⟩
def seg166 : Seg Pr := ⟨.up, ⟨3, 3, by decide⟩, ⟨1, 1, by decide⟩, 3, 3, by decide, by decide⟩
def seg167 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨1, 2, by decide⟩, 1, 2, by decide, by decide⟩
def seg168 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨0, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg169 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨0, 0, by decide⟩, 2, 2, by decide, by decide⟩
def seg170 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 0, by decide⟩, 3, 3, by decide, by decide⟩
def seg171 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨2, 2, by decide⟩, 2, 0, by decide, by decide⟩
def seg172 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 2, by decide⟩, 1, 3, by decide, by decide⟩
def seg173 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨1, 1, by decide⟩, 3, 3, by decide, by decide⟩
def seg174 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 2, by decide⟩, 1, 2, by decide, by decide⟩
def seg175 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨1, 1, by decide⟩, 1, 2, by decide, by decide⟩
def seg176 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨0, 0, by decide⟩, 0, 0, by decide, by decide⟩
def seg177 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨1, 2, by decide⟩, 1, 2, by decide, by decide⟩
def seg178 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨2, 2, by decide⟩, 1, 0, by decide, by decide⟩
def seg179 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 2, by decide⟩, 0, 3, by decide, by decide⟩
def seg180 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨0, 1, by decide⟩, 2, 1, by decide, by decide⟩
def seg181 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨1, 2, by decide⟩, 0, 0, by decide, by decide⟩
def seg182 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 1, by decide⟩, 2, 1, by decide, by decide⟩
def seg183 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 1, by decide⟩, 2, 3, by decide, by decide⟩
def seg184 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 2, by decide⟩, 0, 0, by decide, by decide⟩
def seg185 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨0, 1, by decide⟩, 1, 0, by decide, by decide⟩
def seg186 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨1, 1, by decide⟩, 2, 3, by decide, by decide⟩
def seg187 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨1, 1, by decide⟩, 2, 2, by decide, by decide⟩
def seg188 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨0, 0, by decide⟩, 1, 1, by decide, by decide⟩
def seg189 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 2, by decide⟩, 3, 2, by decide, by decide⟩
def seg190 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨0, 1, by decide⟩, 0, 0, by decide, by decide⟩
def seg191 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 0, by decide⟩, 0, 3, by decide, by decide⟩
def seg192 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨2, 2, by decide⟩, 0, 2, by decide, by decide⟩
def seg193 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨2, 2, by decide⟩, 2, 3, by decide, by decide⟩
def seg194 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 2, by decide⟩, 1, 1, by decide, by decide⟩
def seg195 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨2, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg196 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 1, by decide⟩, 3, 0, by decide, by decide⟩
def seg197 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨1, 1, by decide⟩, 3, 1, by decide, by decide⟩
def seg198 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨1, 1, by decide⟩, 2, 1, by decide, by decide⟩
def seg199 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 1, by decide⟩, 2, 0, by decide, by decide⟩
def seg200 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 1, by decide⟩, 1, 1, by decide, by decide⟩
def seg201 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨1, 2, by decide⟩, 1, 0, by decide, by decide⟩
def seg202 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨0, 1, by decide⟩, 1, 2, by decide, by decide⟩
def seg203 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 2, by decide⟩, 2, 1, by decide, by decide⟩
def seg204 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 1, by decide⟩, 1, 2, by decide, by decide⟩
def seg205 : Seg Pr := ⟨.up, ⟨3, 2, by decide⟩, ⟨2, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg206 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨0, 0, by decide⟩, 0, 1, by decide, by decide⟩
def seg207 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 2, by decide⟩, 1, 0, by decide, by decide⟩
def seg208 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 2, by decide⟩, 2, 0, by decide, by decide⟩
def seg209 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 1, by decide⟩, 2, 1, by decide, by decide⟩
def seg210 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨1, 2, by decide⟩, 2, 2, by decide, by decide⟩
def seg211 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨0, 2, by decide⟩, 2, 1, by decide, by decide⟩
def seg212 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 0, by decide⟩, 1, 1, by decide, by decide⟩
def seg213 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨2, 2, by decide⟩, 3, 2, by decide, by decide⟩
def seg214 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨0, 0, by decide⟩, 2, 1, by decide, by decide⟩
def seg215 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨2, 2, by decide⟩, 1, 3, by decide, by decide⟩
def seg216 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨2, 2, by decide⟩, 3, 3, by decide, by decide⟩
def seg217 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 2, by decide⟩, 3, 3, by decide, by decide⟩
def seg218 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨2, 2, by decide⟩, 3, 2, by decide, by decide⟩
def seg219 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 1, by decide⟩, 3, 1, by decide, by decide⟩
def seg220 : Seg Pr := ⟨.up, ⟨3, 3, by decide⟩, ⟨0, 1, by decide⟩, 3, 3, by decide, by decide⟩
def seg221 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨2, 2, by decide⟩, 2, 1, by decide, by decide⟩
def seg222 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨1, 2, by decide⟩, 2, 1, by decide, by decide⟩
namespace caseN1origembA
def z : Center Pr := ⟨0, seg0, seg1, seg2, [], by decide +kernel, by decide +kernel⟩
example : z.zone.core = z.core := by decide +kernel
end caseN1origembA
namespace caseN2origembA
def z : Center Pr := ⟨0, seg3, seg4, seg5, [], by decide +kernel, by decide +kernel⟩
example : z.zZone.core = z.core := by decide +kernel
end caseN2origembA
namespace caseN3origembA
def z : Center Pr := ⟨0, seg6, seg7, seg8, [], by decide +kernel, by decide +kernel⟩
example : z.a.range.contains z.core ∧ z.b.range.contains z.core ∧ z.c.range.contains z.core := by decide +kernel
end caseN3origembA
namespace caseN4origembA
def z : Center Pr := ⟨0, seg9, seg10, seg11, [], by decide +kernel, by decide +kernel⟩
example : ∀ s ∈ z.cover, overlaps z.core s.range := by decide +kernel
end caseN4origembA
namespace caseN5origembA
def z : Center Pr := ⟨0, seg12, seg13, seg14, [], by decide +kernel, by decide +kernel⟩
example : z.zone.hull = hullInterval z.core (z.cover.map (·.range)) := by decide +kernel
end caseN5origembA
namespace caseN6origembA
def z : Center Pr := ⟨0, seg15, seg16, seg17, [], by decide +kernel, by decide +kernel⟩
example : z.zZone.hull = hullInterval z.core (z.zSegs.map (·.range)) := by decide +kernel
end caseN6origembA
namespace caseN7origembA
def z : Center Pr := ⟨0, seg18, seg19, seg20, [], by decide +kernel, by decide +kernel⟩
example : z.zone.hull = hullInterval z.a.range ((z.b :: z.c :: z.more).map (·.range)) := by decide +kernel
end caseN7origembA
namespace caseN8origembA
def z : Center Pr := ⟨0, seg21, seg22, seg10, [], by decide +kernel, by decide +kernel⟩
example : ∀ s ∈ z.cover, z.zone.hull.contains s.range := by decide +kernel
end caseN8origembA
namespace caseN9origembA
def z : Center Pr := ⟨0, seg23, seg24, seg25, [], by decide +kernel, by decide +kernel⟩
example : ∀ s ∈ z.zSegs, z.zZone.hull.contains s.range := by decide +kernel
end caseN9origembA
namespace caseN10origembA
def z : Center Pr := ⟨0, seg26, seg27, seg28, [], by decide +kernel, by decide +kernel⟩
example : z.zZone.hull.contains z.core := by decide +kernel
end caseN10origembA
namespace caseN11origembA
def z : Center Pr := ⟨0, seg23, seg29, seg30, [], by decide +kernel, by decide +kernel⟩
example : z.zone.hull.contains z.zZone.hull := by decide +kernel
end caseN11origembA
namespace caseN12origembA
def z : Center Pr := ⟨0, seg6, seg31, seg32, [], by decide +kernel, by decide +kernel⟩
def b : Bar Pr := ⟨3, 0, by decide⟩
example : ∀ s ∈ z.cover, b.contains s.range := by decide +kernel
example : b.contains z.zone.hull := by decide +kernel
end caseN12origembA
namespace caseN13origembA
def z : Center Pr := ⟨0, seg33, seg34, seg35, [], by decide +kernel, by decide +kernel⟩
def b : Bar Pr := ⟨3, 0, by decide⟩
example : ∀ s ∈ z.zSegs, b.contains s.range := by decide +kernel
example : b.contains z.zZone.hull := by decide +kernel
end caseN13origembA
namespace caseN14origembA
def z : Center Pr := ⟨0, seg36, seg37, seg38, [], by decide +kernel, by decide +kernel⟩
example : z.a ∈ z.zSegs := by decide +kernel
end caseN14origembA
namespace caseN15origembA
def z : Center Pr := ⟨0, seg9, seg39, seg40, [], by decide +kernel, by decide +kernel⟩
example : z.zSegs.Sublist z.cover := by decide +kernel
end caseN15origembA
namespace caseN16origembA
def z : Center Pr := ⟨0, seg41, seg35, seg42, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg43
example : s ∈ z.zSegs ↔ s ∈ z.cover ∧ s.dir = z.a.dir := by decide +kernel
end caseN16origembA
namespace caseN17origembA
def z : Center Pr := ⟨0, seg44, seg45, seg46, [], by decide +kernel, by decide +kernel⟩
example : z.cover.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
example : z.zSegs = evens z.cover := by decide +kernel
end caseN17origembA
namespace caseN17altembA
def z : Center Pr := ⟨0, seg47, seg48, seg22, [seg9, seg49], by decide +kernel, by decide +kernel⟩
example : ¬ (z.cover.IsChain (fun a b => a.dir ≠ b.dir)) := by decide +kernel
example : ¬ (z.zSegs = evens z.cover) := by decide +kernel
end caseN17altembA
namespace caseN18origembA
def z : Center Pr := ⟨4, seg50, seg51, seg52, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg53, seg54, seg55, seg56, seg50, seg51, seg52]
def i : Nat := 4
def j : Nat := 7
example : window? xs i j = some z := by decide +kernel
example : z.start = i ∧ z.cover = xs.extract i j := by decide +kernel
end caseN18origembA
namespace caseN18winembA
def z : Center Pr := ⟨6, seg23, seg57, seg58, [seg59, seg60, seg61, seg62], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := []
def i : Nat := 7
def j : Nat := 0
example : ¬ (window? xs i j = some z) := by decide +kernel
example : ¬ (z.start = i ∧ z.cover = xs.extract i j) := by decide +kernel
end caseN18winembA
namespace caseN19origembA
def z : Center Pr := ⟨3, seg63, seg64, seg65, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg66, seg67, seg68, seg63, seg64, seg65]
def i : Nat := 3
def j : Nat := 6
example : xs.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
example : window? xs i j = some z := by decide +kernel
example : z.cover.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
end caseN19origembA
namespace caseN19altembA
def z : Center Pr := ⟨0, seg64, seg69, seg70, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg64, seg69, seg70]
def i : Nat := 0
def j : Nat := 3
example : ¬ (xs.IsChain (fun a b => a.dir ≠ b.dir)) := by decide +kernel
example : window? xs i j = some z := by decide +kernel
example : ¬ (z.cover.IsChain (fun a b => a.dir ≠ b.dir)) := by decide +kernel
end caseN19altembA
namespace caseN19winembA
def z : Center Pr := ⟨0, seg0, seg35, seg71, [seg72], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := []
def i : Nat := 0
def j : Nat := 0
example : xs.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
example : ¬ (window? xs i j = some z) := by decide +kernel
example : ¬ (z.cover.IsChain (fun a b => a.dir ≠ b.dir)) := by decide +kernel
end caseN19winembA
namespace caseN20origembA
def z : Center Pr := ⟨4, seg73, seg74, seg75, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg50, seg76, seg77, seg78, seg73, seg74, seg75]
def i : Nat := 4
def j : Nat := 7
example : xs.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
example : window? xs i j = some z := by decide +kernel
example : z.zSegs = evens (xs.extract i j) := by decide +kernel
end caseN20origembA
namespace caseN20altembA
def z : Center Pr := ⟨0, seg79, seg80, seg81, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg79, seg80, seg81]
def i : Nat := 0
def j : Nat := 3
example : ¬ (xs.IsChain (fun a b => a.dir ≠ b.dir)) := by decide +kernel
example : window? xs i j = some z := by decide +kernel
example : ¬ (z.zSegs = evens (xs.extract i j)) := by decide +kernel
end caseN20altembA
namespace caseN20winembA
def z : Center Pr := ⟨0, seg82, seg83, seg84, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg9]
def i : Nat := 0
def j : Nat := 0
example : xs.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
example : ¬ (window? xs i j = some z) := by decide +kernel
example : ¬ (z.zSegs = evens (xs.extract i j)) := by decide +kernel
end caseN20winembA
namespace caseN21origembA
def z : Center Pr := ⟨0, seg85, seg86, seg87, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg85, seg86, seg87, seg88, seg89]
def k : Nat := 3
example : z.thirdShapeAt .up xs k = true := by decide +kernel
example : 
      xs.extract z.start z.stop = z.cover ∧
      ( xs[k]? = some seg88 ∧ xs[k+1]? = some seg89 ∧
        (k + 1 = z.stop ∨ (k = z.stop ∧ z.leavesUp seg88)) ∧ z.thirdBuyEvent seg88 seg89) := by decide +kernel
end caseN21origembA
namespace caseN22origembA
def z : Center Pr := ⟨0, seg54, seg40, seg90, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg54, seg40, seg90, seg91, seg92]
def k : Nat := 3
example : z.thirdShapeAt .down xs k = true := by decide +kernel
example : 
      xs.extract z.start z.stop = z.cover ∧
      ( xs[k]? = some seg91 ∧ xs[k+1]? = some seg92 ∧
        (k + 1 = z.stop ∨ (k = z.stop ∧ z.leavesDown seg91)) ∧ z.thirdSellEvent seg91 seg92) := by decide +kernel
end caseN22origembA
namespace caseN23origembA
def z : Center Pr := ⟨3, seg93, seg41, seg94, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg93, seg95, seg12, seg93, seg41, seg94, seg96]
def d : Dir := .up
def k : Nat := 5
example : z.thirdShapeAt d xs k = true := by decide +kernel
example : k + 1 = z.stop ∨ k = z.stop := by decide +kernel
end caseN23origembA
namespace caseN24origembA
def z : Center Pr := ⟨0, seg44, seg32, seg97, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg44, seg32, seg97, seg98, seg99]
def d : Dir := .up
def k : Nat := 3
example : z.thirdAt d xs k = true := by decide +kernel
example : z.thirdShapeAt d xs k = true := by decide +kernel
end caseN24origembA
namespace caseN25origembA
def z : Center Pr := ⟨0, seg44, seg100, seg12, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg44, seg100, seg12, seg88, seg98]
def d : Dir := .up
def k : Nat := 3
example : z.thirdAt d xs k = true := by decide +kernel
example : z.start + 3 ≤ k := by decide +kernel
end caseN25origembA
namespace caseN26origembA
def z : Center Pr := ⟨0, seg101, seg102, seg103, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg101, seg102, seg103, seg14, seg104]
def d : Dir := .up
def k : Nat := 3
example : z.thirdAt d xs k = true := by decide +kernel
example : (List.range k).all (fun j => !z.thirdShapeAt d xs j) = true := by decide +kernel
end caseN26origembA
namespace caseN27origembA
def z : Center Pr := ⟨0, seg105, seg106, seg107, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg105, seg106, seg107, seg98, seg108]
def d : Dir := .up
def k : Nat := 3
def k' : Nat := 3
example : z.thirdAt d xs k = true := by decide +kernel
example : z.thirdAt d xs k' = true := by decide +kernel
example : k = k' := by decide +kernel
end caseN27origembA
namespace caseN28origembA
def z : Center Pr := ⟨0, seg109, seg48, seg110, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg109, seg48, seg110, seg79, seg111]
def d : Dir := .up
def k : Nat := 3
example : z.thirdAt d xs k = true ↔
      z.start + 3 ≤ k ∧ z.thirdShapeAt d xs k = true ∧
        (k + 1 = z.stop ∨ (k = z.stop ∧ z.thirdShapeAt d xs (z.stop - 1) = false)) := by decide +kernel
end caseN28origembA
namespace caseN29origembA
def z : Center Pr := ⟨0, seg112, seg97, seg113, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg112, seg97, seg113, seg103, seg114]
def d : Dir := .down
def k : Nat := 3
def k' : Nat := 3
example : xs.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
example : z.thirdShapeAt d xs k = true := by decide +kernel
example : z.thirdShapeAt d xs k' = true := by decide +kernel
example : k = k' := by decide +kernel
end caseN29origembA
namespace caseN29altembA
def z : Center Pr := ⟨0, seg115, seg116, seg93, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg115, seg116, seg93, seg117, seg117]
def d : Dir := .down
def k : Nat := 2
def k' : Nat := 3
example : ¬ (xs.IsChain (fun a b => a.dir ≠ b.dir)) := by decide +kernel
example : z.thirdShapeAt d xs k = true := by decide +kernel
example : z.thirdShapeAt d xs k' = true := by decide +kernel
example : ¬ (k = k') := by decide +kernel
end caseN29altembA
namespace caseN30origembA
def z : Center Pr := ⟨0, seg118, seg51, seg119, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg118, seg51, seg119, seg18, seg120, seg121, seg122]
def d : Dir := .down
def k : Nat := 3
example : xs.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
example : z.thirdAt d xs k = true ↔ z.start + 3 ≤ k ∧ z.thirdShapeAt d xs k = true := by decide +kernel
end caseN30origembA
namespace caseN30altembA
def z : Center Pr := ⟨0, seg89, seg123, seg124, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg89, seg123, seg124, seg98, seg104]
def d : Dir := .up
def k : Nat := 3
example : ¬ (xs.IsChain (fun a b => a.dir ≠ b.dir)) := by decide +kernel
example : ¬ (z.thirdAt d xs k = true ↔ z.start + 3 ≤ k ∧ z.thirdShapeAt d xs k = true) := by decide +kernel
end caseN30altembA
namespace caseN31origembA
def z : Center Pr := ⟨2, seg125, seg126, seg127, [seg128], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg129, seg50, seg125, seg126, seg127, seg128, seg79]
def d : Dir := .up
example : z.thirdAt d xs (z.stop - 1) = true := by decide +kernel
example : z.more ≠ [] := by decide +kernel
end caseN31origembA
namespace caseN32origembA
def z : Center Pr := ⟨0, seg130, seg131, seg37, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg130, seg131, seg37, seg132, seg133]
def d : Dir := .up
example : z.more = [] := by decide +kernel
example : z.thirdShapeAt d xs z.stop = true := by decide +kernel
example : z.thirdAt d xs z.stop = true ↔ z.thirdShapeAt d xs (z.stop - 1) = false := by decide +kernel
end caseN32origembA
namespace caseN33origembA
def z : Center Pr := ⟨0, seg36, seg13, seg12, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg36, seg13, seg12, seg104, seg104]
def d : Dir := .up
def k : Nat := 3
example : z.departureIndex? d xs = some k ↔ z.thirdAt d xs k = true := by decide +kernel
end caseN33origembA
namespace caseN34origembA
def z : Center Pr := ⟨0, seg134, seg5, seg54, [seg121], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg134, seg5, seg54, seg121, seg88]
def k : Nat := 3
example : z.thirdBuyAt xs k = true ↔ z.departureIndex? .up xs = some k := by decide +kernel
end caseN34origembA
namespace caseN35origembA
def z : Center Pr := ⟨1, seg75, seg52, seg73, [seg21], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg135, seg75, seg52, seg73, seg21, seg136]
def k : Nat := 4
example : z.thirdSellAt xs k = true ↔ z.departureIndex? .down xs = some k := by decide +kernel
end caseN35origembA
namespace caseN36origembA
def z : Center Pr := ⟨0, seg134, seg137, seg138, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg134, seg137, seg138, seg73, seg139]
example : z.destroyed xs = ([Dir.up, .down].any fun d => (List.range xs.length).any (z.thirdAt d xs)) := by decide +kernel
end caseN36origembA
namespace caseN37origembA
def z : Center Pr := ⟨0, seg73, seg140, seg141, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg88
example : ¬ (z.leavesUp s ∧ z.leavesDown s) := by decide +kernel
end caseN37origembA
namespace caseN38origembA
def z : Center Pr := ⟨0, seg23, seg142, seg143, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := seg52
def back : Seg Pr := seg73
example : ¬ (z.thirdBuyEvent leave back ∧ z.thirdSellEvent leave back) := by decide +kernel
end caseN38origembA
namespace caseN39origembA
def z : Center Pr := ⟨0, seg23, seg144, seg145, [], by decide +kernel, by decide +kernel⟩
def l₁ : Seg Pr := seg146
def l₂ : Seg Pr := seg147
def back : Seg Pr := seg3
example : ¬ (z.thirdBuyEvent l₁ back ∧ z.thirdSellEvent l₂ back) := by decide +kernel
end caseN39origembA
namespace caseN40origembA
def z : Center Pr := ⟨0, seg116, seg148, seg100, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg116, seg148, seg100, seg104, seg96]
def k : Nat := 3
example : ¬ (z.thirdShapeAt .up xs k = true ∧ z.thirdShapeAt .down xs k = true) := by decide +kernel
end caseN40origembA
namespace caseN41origembA
def z : Center Pr := ⟨0, seg149, seg150, seg80, [seg54], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg149, seg150, seg80, seg54, seg96]
def k : Nat := 3
def k' : Nat := 0
example : ¬ (z.thirdAt .up xs k = true ∧ z.thirdAt .down xs k' = true) := by decide +kernel
end caseN41origembA
namespace caseN42origembA
def z : Center Pr := ⟨0, seg21, seg137, seg151, [seg152], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg21, seg137, seg151, seg152, seg104]
def k : Nat := 3
def k' : Nat := 0
example : ¬ (z.thirdBuyAt xs k = true ∧ z.thirdSellAt xs k' = true) := by decide +kernel
end caseN42origembA
namespace caseN43origembA
def z : Center Pr := ⟨0, seg109, seg31, seg153, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg109, seg31, seg153, seg154, seg79]
example : ¬ ((z.departureIndex? .up xs).isSome = true ∧ (z.departureIndex? .down xs).isSome = true) := by decide +kernel
end caseN43origembA
namespace caseN44origembA
def z : Center Pr := ⟨0, seg155, seg68, seg156, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg103
example : ¬ z.extendsWith s ↔ z.leavesUp s ∨ z.leavesDown s := by decide +kernel
end caseN44origembA
namespace caseN45origembA
def z : Center Pr := ⟨0, seg18, seg142, seg157, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg103
example : (z.extendsWith s ∧ ¬ z.leavesUp s ∧ ¬ z.leavesDown s) ∨
    (¬ z.extendsWith s ∧ z.leavesUp s ∧ ¬ z.leavesDown s) ∨
    (¬ z.extendsWith s ∧ ¬ z.leavesUp s ∧ z.leavesDown s) := by decide +kernel
end caseN45origembA
namespace caseN46origembA
def z : Center Pr := ⟨0, seg50, seg158, seg159, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg44
example : s.range.hi = z.core.lo := by decide +kernel
example : z.extendsWith s := by decide +kernel
end caseN46origembA
namespace caseN47origembA
def z : Center Pr := ⟨0, seg9, seg126, seg160, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg6
example : s.range.lo = z.core.hi := by decide +kernel
example : z.extendsWith s := by decide +kernel
end caseN47origembA
namespace caseN48origembA
def z : Center Pr := ⟨0, seg9, seg161, seg162, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := seg163
def back : Seg Pr := seg12
example : z.thirdBuyEvent leave back := by decide +kernel
example : ¬ z.extendsWith back := by decide +kernel
end caseN48origembA
namespace caseN49origembA
def z : Center Pr := ⟨0, seg0, seg164, seg165, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := seg13
def back : Seg Pr := seg166
example : z.thirdSellEvent leave back := by decide +kernel
example : ¬ z.extendsWith back := by decide +kernel
end caseN49origembA
namespace caseN50origembA
def z : Center Pr := ⟨0, seg50, seg167, seg152, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := seg168
def back : Seg Pr := seg169
example : back.range.hi = z.core.lo := by decide +kernel
example : ¬ z.thirdSellEvent leave back := by decide +kernel
end caseN50origembA
namespace caseN51origembA
def z : Center Pr := ⟨0, seg9, seg145, seg170, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := seg25
def back : Seg Pr := seg171
example : back.range.lo = z.core.hi := by decide +kernel
example : ¬ z.thirdBuyEvent leave back := by decide +kernel
end caseN51origembA
namespace caseN52origembA
def z : Center Pr := ⟨3, seg26, seg172, seg173, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg163, seg174, seg156, seg26, seg172, seg173, seg73]
def i : Nat := 3
def j : Nat := 6
def s : Seg Pr := seg73
example : window? xs i j = some z := by decide +kernel
example : xs[j]? = some s := by decide +kernel
example : (window? xs i (j+1)).isSome = true ↔ z.extendsWith s := by decide +kernel
end caseN52origembA
namespace caseN52winembA
def z : Center Pr := ⟨0, seg89, seg175, seg176, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg170]
def i : Nat := 7
def j : Nat := 0
def s : Seg Pr := seg170
example : ¬ (window? xs i j = some z) := by decide +kernel
example : xs[j]? = some s := by decide +kernel
example : ¬ ((window? xs i (j+1)).isSome = true ↔ z.extendsWith s) := by decide +kernel
end caseN52winembA
namespace caseN53origembA
def z : Center Pr := ⟨3, seg23, seg177, seg40, [], by decide +kernel, by decide +kernel⟩
def z' : Center Pr := ⟨3, seg23, seg177, seg40, [seg178], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg19, seg75, seg179, seg23, seg177, seg40, seg178]
def i : Nat := 3
def j : Nat := 6
example : window? xs i j = some z := by decide +kernel
example : window? xs i (j+1) = some z' := by decide +kernel
example : z'.core = z.core := by decide +kernel
end caseN53origembA
namespace caseN53oldWinembA
def z : Center Pr := ⟨0, seg73, seg131, seg180, [], by decide +kernel, by decide +kernel⟩
def z' : Center Pr := ⟨4, seg181, seg182, seg183, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg183, seg184, seg123, seg27, seg181, seg182, seg183]
def i : Nat := 4
def j : Nat := 6
example : ¬ (window? xs i j = some z) := by decide +kernel
example : window? xs i (j+1) = some z' := by decide +kernel
example : ¬ (z'.core = z.core) := by decide +kernel
end caseN53oldWinembA
namespace caseN53newWinembA
def z : Center Pr := ⟨4, seg52, seg94, seg13, [], by decide +kernel, by decide +kernel⟩
def z' : Center Pr := ⟨0, seg155, seg185, seg131, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg96, seg186, seg36, seg187, seg52, seg94, seg13]
def i : Nat := 4
def j : Nat := 7
example : window? xs i j = some z := by decide +kernel
example : ¬ (window? xs i (j+1) = some z') := by decide +kernel
example : ¬ (z'.core = z.core) := by decide +kernel
end caseN53newWinembA
namespace caseN54origembA
def z : Center Pr := ⟨3, seg155, seg165, seg188, [], by decide +kernel, by decide +kernel⟩
def z' : Center Pr := ⟨3, seg155, seg165, seg188, [seg189], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg190, seg191, seg61, seg155, seg165, seg188, seg189]
def i : Nat := 3
def j : Nat := 6
def s : Seg Pr := seg189
example : window? xs i j = some z := by decide +kernel
example : xs[j]? = some s := by decide +kernel
example : window? xs i (j+1) = some z' := by decide +kernel
example : z'.cover = z.cover ++ [s] := by decide +kernel
end caseN54origembA
namespace caseN54oldWinembA
def z : Center Pr := ⟨0, seg177, seg192, seg193, [seg194, seg195, seg196, seg129], by decide +kernel, by decide +kernel⟩
def z' : Center Pr := ⟨2, seg130, seg27, seg197, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg188, seg150, seg130, seg27, seg197]
def i : Nat := 2
def j : Nat := 4
def s : Seg Pr := seg197
example : ¬ (window? xs i j = some z) := by decide +kernel
example : xs[j]? = some s := by decide +kernel
example : window? xs i (j+1) = some z' := by decide +kernel
example : ¬ (z'.cover = z.cover ++ [s]) := by decide +kernel
end caseN54oldWinembA
namespace caseN54newWinembA
def z : Center Pr := ⟨1, seg14, seg198, seg85, [], by decide +kernel, by decide +kernel⟩
def z' : Center Pr := ⟨0, seg9, seg199, seg71, [seg9, seg193], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg3, seg14, seg198, seg85, seg79]
def i : Nat := 1
def j : Nat := 4
def s : Seg Pr := seg79
example : window? xs i j = some z := by decide +kernel
example : xs[j]? = some s := by decide +kernel
example : ¬ (window? xs i (j+1) = some z') := by decide +kernel
example : ¬ (z'.cover = z.cover ++ [s]) := by decide +kernel
end caseN54newWinembA
namespace caseN55origembA
def z : Center Pr := ⟨3, seg9, seg150, seg200, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg95, seg89, seg201, seg9, seg150, seg200, seg85]
def i : Nat := 3
def j : Nat := 6
def s : Seg Pr := seg85
example : window? xs i j = some z := by decide +kernel
example : xs[j]? = some s := by decide +kernel
example : window? xs i (j+1) = none ↔ z.leavesUp s ∨ z.leavesDown s := by decide +kernel
end caseN55origembA
namespace caseN55winembA
def z : Center Pr := ⟨0, seg202, seg46, seg203, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg97]
def i : Nat := 7
def j : Nat := 0
def s : Seg Pr := seg97
example : ¬ (window? xs i j = some z) := by decide +kernel
example : xs[j]? = some s := by decide +kernel
example : ¬ (window? xs i (j+1) = none ↔ z.leavesUp s ∨ z.leavesDown s) := by decide +kernel
end caseN55winembA
namespace caseN56origembA
def z : Center Pr := ⟨1, seg116, seg204, seg80, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg175, seg116, seg204, seg80, seg120, seg205]
example : z.destroyed xs = true := by decide +kernel
example : (List.range xs.length).any (fun k => match xs[k+1]? with | none => false | some back => decide ((k+1 = z.stop ∨ k = z.stop) ∧ (z.leavesUp back ∨ z.leavesDown back))) = true := by decide +kernel
end caseN56origembA
namespace caseN57origembA
def xs : List (Seg Pr) := [seg3, seg206, seg180]
def i : Nat := 0
example : CanSeedCenter xs i = true ↔ (window? xs i (i+3)).isSome = true := by decide +kernel
end caseN57origembA
namespace caseN58origembA
def z : Center Pr := ⟨0, seg3, seg8, seg28, [], by decide +kernel, by decide +kernel⟩
abbrev f := embA
example : (centerMapEmb f z).zone = coreHullMapEmb f z.zone := by decide +kernel
end caseN58origembA
namespace caseN58origembB
def z : Center Pr := ⟨0, seg3, seg8, seg28, [], by decide +kernel, by decide +kernel⟩
abbrev f := embB
example : (centerMapEmb f z).zone = coreHullMapEmb f z.zone := by decide +kernel
end caseN58origembB
namespace caseN59origembA
def z : Center Pr := ⟨0, seg116, seg207, seg208, [], by decide +kernel, by decide +kernel⟩
example : z.dual.zone = dualCoreHull z.zone := by decide +kernel
end caseN59origembA
namespace caseN60origembA
def z : Center Pr := ⟨0, seg9, seg30, seg170, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg89
abbrev f := embA
example : (centerMapEmb f z).extendsWith (s.mapEmb f) ↔ z.extendsWith s := by decide +kernel
end caseN60origembA
namespace caseN60origembB
def z : Center Pr := ⟨0, seg9, seg30, seg170, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg89
abbrev f := embB
example : (centerMapEmb f z).extendsWith (s.mapEmb f) ↔ z.extendsWith s := by decide +kernel
end caseN60origembB
namespace caseN61origembA
def z : Center Pr := ⟨0, seg26, seg57, seg10, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg138
abbrev f := embA
example : (centerMapEmb f z).leavesUp (s.mapEmb f) ↔ z.leavesUp s := by decide +kernel
end caseN61origembA
namespace caseN61origembB
def z : Center Pr := ⟨0, seg26, seg57, seg10, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg138
abbrev f := embB
example : (centerMapEmb f z).leavesUp (s.mapEmb f) ↔ z.leavesUp s := by decide +kernel
end caseN61origembB
namespace caseN62origembA
def z : Center Pr := ⟨0, seg155, seg84, seg159, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg206
abbrev f := embA
example : (centerMapEmb f z).leavesDown (s.mapEmb f) ↔ z.leavesDown s := by decide +kernel
end caseN62origembA
namespace caseN62origembB
def z : Center Pr := ⟨0, seg155, seg84, seg159, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg206
abbrev f := embB
example : (centerMapEmb f z).leavesDown (s.mapEmb f) ↔ z.leavesDown s := by decide +kernel
end caseN62origembB
namespace caseN63origembA
def z : Center Pr := ⟨0, seg130, seg105, seg209, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := seg128
def back : Seg Pr := seg210
abbrev f := embA
example : (centerMapEmb f z).thirdBuyEvent (leave.mapEmb f) (back.mapEmb f) ↔
      z.thirdBuyEvent leave back := by decide +kernel
end caseN63origembA
namespace caseN63origembB
def z : Center Pr := ⟨0, seg130, seg105, seg209, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := seg128
def back : Seg Pr := seg210
abbrev f := embB
example : (centerMapEmb f z).thirdBuyEvent (leave.mapEmb f) (back.mapEmb f) ↔
      z.thirdBuyEvent leave back := by decide +kernel
end caseN63origembB
namespace caseN64origembA
def z : Center Pr := ⟨0, seg211, seg17, seg212, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := seg22
def back : Seg Pr := seg159
abbrev f := embA
example : (centerMapEmb f z).thirdSellEvent (leave.mapEmb f) (back.mapEmb f) ↔
      z.thirdSellEvent leave back := by decide +kernel
end caseN64origembA
namespace caseN64origembB
def z : Center Pr := ⟨0, seg211, seg17, seg212, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := seg22
def back : Seg Pr := seg159
abbrev f := embB
example : (centerMapEmb f z).thirdSellEvent (leave.mapEmb f) (back.mapEmb f) ↔
      z.thirdSellEvent leave back := by decide +kernel
end caseN64origembB
namespace caseN65origembA
def z : Center Pr := ⟨0, seg213, seg13, seg41, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg213, seg13, seg41, seg3, seg108]
abbrev f := embA
example : (centerMapEmb f z).destroyed (xs.map (Seg.mapEmb f)) = z.destroyed xs := by decide +kernel
end caseN65origembA
namespace caseN65origembB
def z : Center Pr := ⟨0, seg213, seg13, seg41, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg213, seg13, seg41, seg3, seg108]
abbrev f := embB
example : (centerMapEmb f z).destroyed (xs.map (Seg.mapEmb f)) = z.destroyed xs := by decide +kernel
end caseN65origembB
namespace caseN66origembA
def z : Center Pr := ⟨0, seg134, seg183, seg13, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg214
example : z.dual.extendsWith (dualSeg s) ↔ z.extendsWith s := by decide +kernel
end caseN66origembA
namespace caseN67origembA
def z : Center Pr := ⟨0, seg26, seg29, seg215, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg216
example : z.dual.leavesUp (dualSeg s) ↔ z.leavesDown s := by decide +kernel
end caseN67origembA
namespace caseN68origembA
def z : Center Pr := ⟨0, seg15, seg217, seg8, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := seg170
example : z.dual.leavesDown (dualSeg s) ↔ z.leavesUp s := by decide +kernel
end caseN68origembA
namespace caseN69origembA
def z : Center Pr := ⟨0, seg9, seg157, seg191, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := seg89
def back : Seg Pr := seg23
example : z.dual.thirdBuyEvent (dualSeg leave) (dualSeg back) ↔ z.thirdSellEvent leave back := by decide +kernel
end caseN69origembA
namespace caseN70origembA
def z : Center Pr := ⟨0, seg89, seg210, seg77, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := seg96
def back : Seg Pr := seg18
example : z.dual.thirdSellEvent (dualSeg leave) (dualSeg back) ↔ z.thirdBuyEvent leave back := by decide +kernel
end caseN70origembA
namespace caseN71origembA
def z : Center Pr := ⟨2, seg37, seg218, seg41, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg219, seg43, seg37, seg218, seg41, seg220, seg166]
def k : Nat := 0
example : z.dual.thirdBuyAt (xs.map dualSeg) k = z.thirdSellAt xs k := by decide +kernel
end caseN71origembA
namespace caseN72origembA
def z : Center Pr := ⟨0, seg55, seg221, seg23, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg55, seg221, seg23, seg3, seg3]
def k : Nat := 0
example : z.dual.thirdSellAt (xs.map dualSeg) k = z.thirdBuyAt xs k := by decide +kernel
end caseN72origembA
namespace caseN73origembA
def z : Center Pr := ⟨0, seg222, seg52, seg12, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [seg222, seg52, seg12, seg79, seg88]
example : z.dual.destroyed (xs.map dualSeg) = z.destroyed xs := by decide +kernel
end caseN73origembA
end Rev
end Recheck
