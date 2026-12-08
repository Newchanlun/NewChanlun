import Chan.Proofs.InterfaceLaws
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order Chan.Defs.Path Chan.Proofs.InterfaceLaws
namespace Recheck
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def evens {α : Type _} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: t => a :: evens t

namespace 正序
abbrev Pr := Fin 4
def 嵌一 : OrderEmb Pr (Fin 8) := ⟨fun x => (⟨x.val + 1, by have := x.isLt; omega⟩ : Fin 8), by decide +kernel⟩
def 嵌二 : OrderEmb Pr (Fin 8) := ⟨fun x => (⟨2 * x.val, by have := x.isLt; omega⟩ : Fin 8), by decide +kernel⟩
def 段0 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨0, 1, by decide⟩, 1, 1, by decide, by decide⟩
def 段1 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩, 3, 1, by decide, by decide⟩
def 段2 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 1, by decide⟩, 1, 0, by decide, by decide⟩
def 段3 : Seg Pr := ⟨.down, ⟨2, 2, by decide⟩, ⟨0, 1, by decide⟩, 2, 2, by decide, by decide⟩
def 段4 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩, 2, 1, by decide, by decide⟩
def 段5 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨1, 1, by decide⟩, 1, 1, by decide, by decide⟩
def 段6 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨2, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段7 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 0, by decide⟩, 3, 3, by decide, by decide⟩
def 段8 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 2, by decide⟩, 1, 0, by decide, by decide⟩
def 段9 : Seg Pr := ⟨.down, ⟨1, 1, by decide⟩, ⟨2, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段10 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 0, by decide⟩, 0, 0, by decide, by decide⟩
def 段11 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 2, by decide⟩, 1, 2, by decide, by decide⟩
def 段12 : Seg Pr := ⟨.down, ⟨2, 2, by decide⟩, ⟨2, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段13 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 1, by decide⟩, 3, 3, by decide, by decide⟩
def 段14 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨0, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段15 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨1, 2, by decide⟩, 1, 2, by decide, by decide⟩
def 段16 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨2, 2, by decide⟩, 0, 1, by decide, by decide⟩
def 段17 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 0, by decide⟩, 1, 2, by decide, by decide⟩
def 段18 : Seg Pr := ⟨.down, ⟨1, 1, by decide⟩, ⟨1, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段19 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 2, by decide⟩, 0, 2, by decide, by decide⟩
def 段20 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 2, by decide⟩, 0, 1, by decide, by decide⟩
def 段21 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨1, 1, by decide⟩, 2, 2, by decide, by decide⟩
def 段22 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨2, 2, by decide⟩, 0, 0, by decide, by decide⟩
def 段23 : Seg Pr := ⟨.down, ⟨1, 1, by decide⟩, ⟨1, 1, by decide⟩, 1, 1, by decide, by decide⟩
def 段24 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 0, by decide⟩, 2, 3, by decide, by decide⟩
def 段25 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨2, 2, by decide⟩, 0, 2, by decide, by decide⟩
def 段26 : Seg Pr := ⟨.down, ⟨1, 1, by decide⟩, ⟨0, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段27 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨1, 2, by decide⟩, 0, 2, by decide, by decide⟩
def 段28 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 0, by decide⟩, 0, 1, by decide, by decide⟩
def 段29 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 0, by decide⟩, 2, 0, by decide, by decide⟩
def 段30 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨2, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段31 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段32 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 0, by decide⟩, 2, 1, by decide, by decide⟩
def 段33 : Seg Pr := ⟨.up, ⟨1, 2, by decide⟩, ⟨0, 1, by decide⟩, 2, 2, by decide, by decide⟩
def 段34 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩, 2, 0, by decide, by decide⟩
def 段35 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 1, by decide⟩, 0, 0, by decide, by decide⟩
def 段36 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨1, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段37 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 1, by decide⟩, 2, 3, by decide, by decide⟩
def 段38 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 1, by decide⟩, 1, 1, by decide, by decide⟩
def 段39 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩, 1, 0, by decide, by decide⟩
def 段40 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨1, 1, by decide⟩, 0, 1, by decide, by decide⟩
def 段41 : Seg Pr := ⟨.down, ⟨1, 1, by decide⟩, ⟨0, 0, by decide⟩, 1, 1, by decide, by decide⟩
def 段42 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 1, by decide⟩, 0, 1, by decide, by decide⟩
def 段43 : Seg Pr := ⟨.down, ⟨0, 0, by decide⟩, ⟨1, 2, by decide⟩, 0, 0, by decide, by decide⟩
def 段44 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨2, 2, by decide⟩, 1, 2, by decide, by decide⟩
def 段45 : Seg Pr := ⟨.up, ⟨0, 3, by decide⟩, ⟨0, 0, by decide⟩, 2, 1, by decide, by decide⟩
def 段46 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 1, by decide⟩, 2, 0, by decide, by decide⟩
def 段47 : Seg Pr := ⟨.up, ⟨1, 2, by decide⟩, ⟨1, 1, by decide⟩, 1, 2, by decide, by decide⟩
def 段48 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 0, by decide⟩, 1, 3, by decide, by decide⟩
def 段49 : Seg Pr := ⟨.up, ⟨2, 2, by decide⟩, ⟨2, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段50 : Seg Pr := ⟨.down, ⟨2, 2, by decide⟩, ⟨0, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段51 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨2, 2, by decide⟩, 2, 3, by decide, by decide⟩
def 段52 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 0, by decide⟩, 3, 2, by decide, by decide⟩
def 段53 : Seg Pr := ⟨.down, ⟨2, 3, by decide⟩, ⟨0, 0, by decide⟩, 2, 3, by decide, by decide⟩
def 段54 : Seg Pr := ⟨.down, ⟨2, 3, by decide⟩, ⟨2, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段55 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨2, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段56 : Seg Pr := ⟨.down, ⟨2, 3, by decide⟩, ⟨0, 2, by decide⟩, 3, 2, by decide, by decide⟩
def 段57 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨1, 2, by decide⟩, 0, 0, by decide, by decide⟩
def 段58 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 1, by decide⟩, 0, 1, by decide, by decide⟩
def 段59 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 0, by decide⟩, 1, 0, by decide, by decide⟩
def 段60 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨0, 0, by decide⟩, 1, 0, by decide, by decide⟩
def 段61 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 0, by decide⟩, 2, 0, by decide, by decide⟩
def 段62 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 1, by decide⟩, 2, 1, by decide, by decide⟩
def 段63 : Seg Pr := ⟨.up, ⟨0, 3, by decide⟩, ⟨0, 1, by decide⟩, 0, 3, by decide, by decide⟩
def 段64 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨0, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段65 : Seg Pr := ⟨.up, ⟨0, 1, by decide⟩, ⟨0, 0, by decide⟩, 0, 1, by decide, by decide⟩
def 段66 : Seg Pr := ⟨.down, ⟨2, 3, by decide⟩, ⟨2, 2, by decide⟩, 2, 3, by decide, by decide⟩
def 段67 : Seg Pr := ⟨.up, ⟨0, 2, by decide⟩, ⟨1, 1, by decide⟩, 2, 2, by decide, by decide⟩
def 段68 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨0, 1, by decide⟩, 2, 1, by decide, by decide⟩
def 段69 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩, 3, 2, by decide, by decide⟩
def 段70 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 1, by decide⟩, 1, 3, by decide, by decide⟩
def 段71 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 1, by decide⟩, 0, 0, by decide, by decide⟩
def 段72 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩, 0, 1, by decide, by decide⟩
def 段73 : Seg Pr := ⟨.down, ⟨2, 2, by decide⟩, ⟨1, 1, by decide⟩, 2, 2, by decide, by decide⟩
def 段74 : Seg Pr := ⟨.up, ⟨1, 3, by decide⟩, ⟨1, 2, by decide⟩, 1, 3, by decide, by decide⟩
def 段75 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨1, 1, by decide⟩, 2, 2, by decide, by decide⟩
def 段76 : Seg Pr := ⟨.up, ⟨3, 3, by decide⟩, ⟨0, 1, by decide⟩, 3, 3, by decide, by decide⟩
def 段77 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 0, by decide⟩, 1, 1, by decide, by decide⟩
def 段78 : Seg Pr := ⟨.up, ⟨1, 2, by decide⟩, ⟨0, 1, by decide⟩, 1, 1, by decide, by decide⟩
def 段79 : Seg Pr := ⟨.down, ⟨3, 3, by decide⟩, ⟨1, 2, by decide⟩, 3, 3, by decide, by decide⟩
def 段80 : Seg Pr := ⟨.down, ⟨2, 3, by decide⟩, ⟨1, 1, by decide⟩, 3, 3, by decide, by decide⟩
def 段81 : Seg Pr := ⟨.up, ⟨2, 3, by decide⟩, ⟨0, 0, by decide⟩, 2, 2, by decide, by decide⟩
def 段82 : Seg Pr := ⟨.up, ⟨1, 1, by decide⟩, ⟨1, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段83 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 1, by decide⟩, 3, 0, by decide, by decide⟩
def 段84 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨2, 2, by decide⟩, 3, 0, by decide, by decide⟩
def 段85 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨0, 0, by decide⟩, 1, 1, by decide, by decide⟩
def 段86 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨0, 1, by decide⟩, 2, 2, by decide, by decide⟩
def 段87 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨2, 2, by decide⟩, 1, 0, by decide, by decide⟩
def 段88 : Seg Pr := ⟨.down, ⟨3, 3, by decide⟩, ⟨0, 1, by decide⟩, 3, 3, by decide, by decide⟩
def 段89 : Seg Pr := ⟨.down, ⟨2, 2, by decide⟩, ⟨0, 0, by decide⟩, 2, 2, by decide, by decide⟩
def 段90 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨0, 1, by decide⟩, 2, 2, by decide, by decide⟩
def 段91 : Seg Pr := ⟨.down, ⟨0, 0, by decide⟩, ⟨0, 0, by decide⟩, 0, 0, by decide, by decide⟩
def 段92 : Seg Pr := ⟨.up, ⟨0, 1, by decide⟩, ⟨1, 1, by decide⟩, 1, 0, by decide, by decide⟩
def 段93 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段94 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨0, 0, by decide⟩, 1, 2, by decide, by decide⟩
def 段95 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨0, 0, by decide⟩, 1, 3, by decide, by decide⟩
def 段96 : Seg Pr := ⟨.down, ⟨3, 3, by decide⟩, ⟨1, 1, by decide⟩, 3, 3, by decide, by decide⟩
def 段97 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨1, 1, by decide⟩, 0, 0, by decide, by decide⟩
def 段98 : Seg Pr := ⟨.down, ⟨3, 3, by decide⟩, ⟨0, 2, by decide⟩, 3, 3, by decide, by decide⟩
def 段99 : Seg Pr := ⟨.down, ⟨2, 3, by decide⟩, ⟨1, 1, by decide⟩, 2, 3, by decide, by decide⟩
def 段100 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 1, by decide⟩, 3, 1, by decide, by decide⟩
def 段101 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩, 0, 0, by decide, by decide⟩
def 段102 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨1, 2, by decide⟩, 1, 2, by decide, by decide⟩
def 段103 : Seg Pr := ⟨.down, ⟨0, 0, by decide⟩, ⟨1, 1, by decide⟩, 0, 0, by decide, by decide⟩
def 段104 : Seg Pr := ⟨.down, ⟨3, 3, by decide⟩, ⟨2, 2, by decide⟩, 3, 3, by decide, by decide⟩
def 段105 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 1, by decide⟩, 2, 0, by decide, by decide⟩
def 段106 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨2, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段107 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨0, 2, by decide⟩, 0, 0, by decide, by decide⟩
def 段108 : Seg Pr := ⟨.down, ⟨3, 3, by decide⟩, ⟨0, 0, by decide⟩, 3, 3, by decide, by decide⟩
def 段109 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨2, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段110 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨1, 1, by decide⟩, 0, 1, by decide, by decide⟩
def 段111 : Seg Pr := ⟨.down, ⟨2, 3, by decide⟩, ⟨1, 2, by decide⟩, 2, 3, by decide, by decide⟩
def 段112 : Seg Pr := ⟨.up, ⟨1, 3, by decide⟩, ⟨0, 2, by decide⟩, 3, 3, by decide, by decide⟩
def 段113 : Seg Pr := ⟨.up, ⟨0, 2, by decide⟩, ⟨2, 2, by decide⟩, 0, 0, by decide, by decide⟩
def 段114 : Seg Pr := ⟨.up, ⟨0, 0, by decide⟩, ⟨2, 2, by decide⟩, 0, 0, by decide, by decide⟩
def 段115 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨2, 2, by decide⟩, 0, 2, by decide, by decide⟩
def 段116 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨1, 1, by decide⟩, 1, 1, by decide, by decide⟩
def 段117 : Seg Pr := ⟨.up, ⟨0, 0, by decide⟩, ⟨1, 2, by decide⟩, 0, 0, by decide, by decide⟩
def 段118 : Seg Pr := ⟨.up, ⟨2, 2, by decide⟩, ⟨0, 1, by decide⟩, 2, 2, by decide, by decide⟩
def 段119 : Seg Pr := ⟨.up, ⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩, 0, 1, by decide, by decide⟩
def 段120 : Seg Pr := ⟨.up, ⟨1, 1, by decide⟩, ⟨2, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段121 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 1, by decide⟩, 3, 0, by decide, by decide⟩
def 段122 : Seg Pr := ⟨.up, ⟨0, 2, by decide⟩, ⟨0, 0, by decide⟩, 0, 1, by decide, by decide⟩
def 段123 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩, 0, 1, by decide, by decide⟩
def 段124 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨1, 1, by decide⟩, 1, 3, by decide, by decide⟩
def 段125 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨0, 1, by decide⟩, 1, 2, by decide, by decide⟩
def 段126 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨2, 2, by decide⟩, 1, 0, by decide, by decide⟩
def 段127 : Seg Pr := ⟨.down, ⟨2, 3, by decide⟩, ⟨0, 0, by decide⟩, 3, 3, by decide, by decide⟩
def 段128 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨0, 2, by decide⟩, 1, 3, by decide, by decide⟩
def 段129 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 2, by decide⟩, 2, 1, by decide, by decide⟩
def 段130 : Seg Pr := ⟨.down, ⟨1, 1, by decide⟩, ⟨0, 1, by decide⟩, 1, 1, by decide, by decide⟩
def 段131 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨2, 2, by decide⟩, 3, 3, by decide, by decide⟩
def 段132 : Seg Pr := ⟨.down, ⟨2, 3, by decide⟩, ⟨1, 1, by decide⟩, 3, 2, by decide, by decide⟩
def 段133 : Seg Pr := ⟨.down, ⟨2, 3, by decide⟩, ⟨1, 1, by decide⟩, 2, 2, by decide, by decide⟩
def 段134 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨1, 1, by decide⟩, 2, 1, by decide, by decide⟩
def 段135 : Seg Pr := ⟨.down, ⟨2, 3, by decide⟩, ⟨0, 1, by decide⟩, 3, 2, by decide, by decide⟩
def 段136 : Seg Pr := ⟨.up, ⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩, 1, 0, by decide, by decide⟩
def 段137 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨2, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段138 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨0, 0, by decide⟩, 0, 0, by decide, by decide⟩
def 段139 : Seg Pr := ⟨.down, ⟨2, 3, by decide⟩, ⟨0, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段140 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨0, 2, by decide⟩, 3, 1, by decide, by decide⟩
def 段141 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 1, by decide⟩, 0, 2, by decide, by decide⟩
def 段142 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 1, by decide⟩, 0, 1, by decide, by decide⟩
def 段143 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨2, 2, by decide⟩, 1, 3, by decide, by decide⟩
def 段144 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 1, by decide⟩, 3, 2, by decide, by decide⟩
def 段145 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩, 2, 3, by decide, by decide⟩
def 段146 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨0, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段147 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨1, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段148 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨0, 1, by decide⟩, 1, 1, by decide, by decide⟩
def 段149 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨1, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段150 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 1, by decide⟩, 2, 2, by decide, by decide⟩
def 段151 : Seg Pr := ⟨.down, ⟨2, 3, by decide⟩, ⟨1, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段152 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩, 3, 0, by decide, by decide⟩
def 段153 : Seg Pr := ⟨.down, ⟨2, 3, by decide⟩, ⟨0, 1, by decide⟩, 2, 2, by decide, by decide⟩
def 段154 : Seg Pr := ⟨.up, ⟨3, 3, by decide⟩, ⟨0, 0, by decide⟩, 3, 3, by decide, by decide⟩
def 段155 : Seg Pr := ⟨.down, ⟨2, 2, by decide⟩, ⟨1, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段156 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨0, 0, by decide⟩, 1, 1, by decide, by decide⟩
def 段157 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 1, by decide⟩, 0, 0, by decide, by decide⟩
def 段158 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 0, by decide⟩, 0, 2, by decide, by decide⟩
def 段159 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 2, by decide⟩, 0, 0, by decide, by decide⟩
def 段160 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨2, 2, by decide⟩, 1, 2, by decide, by decide⟩
def 段161 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 0, by decide⟩, 1, 1, by decide, by decide⟩
def 段162 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 2, by decide⟩, 1, 0, by decide, by decide⟩
def 段163 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨2, 2, by decide⟩, 3, 2, by decide, by decide⟩
def 段164 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩, 0, 2, by decide, by decide⟩
def 段165 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 1, by decide⟩, 1, 1, by decide, by decide⟩
def 段166 : Seg Pr := ⟨.up, ⟨0, 0, by decide⟩, ⟨1, 1, by decide⟩, 0, 0, by decide, by decide⟩
def 段167 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨1, 2, by decide⟩, 2, 1, by decide, by decide⟩
def 段168 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨0, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段169 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨0, 0, by decide⟩, 1, 1, by decide, by decide⟩
def 段170 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 0, by decide⟩, 0, 0, by decide, by decide⟩
def 段171 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨2, 2, by decide⟩, 1, 3, by decide, by decide⟩
def 段172 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 2, by decide⟩, 2, 0, by decide, by decide⟩
def 段173 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨1, 1, by decide⟩, 0, 0, by decide, by decide⟩
def 段174 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 2, by decide⟩, 2, 1, by decide, by decide⟩
def 段175 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨1, 1, by decide⟩, 2, 1, by decide, by decide⟩
def 段176 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨0, 0, by decide⟩, 3, 3, by decide, by decide⟩
def 段177 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨1, 2, by decide⟩, 2, 1, by decide, by decide⟩
def 段178 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨2, 2, by decide⟩, 2, 3, by decide, by decide⟩
def 段179 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 2, by decide⟩, 3, 0, by decide, by decide⟩
def 段180 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨0, 1, by decide⟩, 1, 2, by decide, by decide⟩
def 段181 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨1, 2, by decide⟩, 3, 3, by decide, by decide⟩
def 段182 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 1, by decide⟩, 1, 2, by decide, by decide⟩
def 段183 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 1, by decide⟩, 1, 0, by decide, by decide⟩
def 段184 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 2, by decide⟩, 3, 3, by decide, by decide⟩
def 段185 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨0, 1, by decide⟩, 2, 3, by decide, by decide⟩
def 段186 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨1, 1, by decide⟩, 1, 0, by decide, by decide⟩
def 段187 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨1, 1, by decide⟩, 1, 1, by decide, by decide⟩
def 段188 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨0, 0, by decide⟩, 2, 2, by decide, by decide⟩
def 段189 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 2, by decide⟩, 0, 1, by decide, by decide⟩
def 段190 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨0, 1, by decide⟩, 3, 3, by decide, by decide⟩
def 段191 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 0, by decide⟩, 3, 0, by decide, by decide⟩
def 段192 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨2, 2, by decide⟩, 3, 1, by decide, by decide⟩
def 段193 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨2, 2, by decide⟩, 1, 0, by decide, by decide⟩
def 段194 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段195 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨2, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段196 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 1, by decide⟩, 0, 3, by decide, by decide⟩
def 段197 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨1, 1, by decide⟩, 0, 2, by decide, by decide⟩
def 段198 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨1, 1, by decide⟩, 1, 2, by decide, by decide⟩
def 段199 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 1, by decide⟩, 1, 3, by decide, by decide⟩
def 段200 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 1, by decide⟩, 2, 2, by decide, by decide⟩
def 段201 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨1, 2, by decide⟩, 2, 3, by decide, by decide⟩
def 段202 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨0, 1, by decide⟩, 2, 1, by decide, by decide⟩
def 段203 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩, 1, 2, by decide, by decide⟩
def 段204 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 1, by decide⟩, 2, 1, by decide, by decide⟩
def 段205 : Seg Pr := ⟨.up, ⟨0, 1, by decide⟩, ⟨2, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段206 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨0, 0, by decide⟩, 3, 2, by decide, by decide⟩
def 段207 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 2, by decide⟩, 2, 3, by decide, by decide⟩
def 段208 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 2, by decide⟩, 1, 3, by decide, by decide⟩
def 段209 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 1, by decide⟩, 1, 2, by decide, by decide⟩
def 段210 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨1, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段211 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨0, 2, by decide⟩, 1, 2, by decide, by decide⟩
def 段212 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨0, 0, by decide⟩, 2, 2, by decide, by decide⟩
def 段213 : Seg Pr := ⟨.down, ⟨0, 1, by decide⟩, ⟨2, 2, by decide⟩, 0, 1, by decide, by decide⟩
def 段214 : Seg Pr := ⟨.down, ⟨1, 2, by decide⟩, ⟨0, 0, by decide⟩, 1, 2, by decide, by decide⟩
def 段215 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨2, 2, by decide⟩, 2, 0, by decide, by decide⟩
def 段216 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨2, 2, by decide⟩, 0, 0, by decide, by decide⟩
def 段217 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩, 0, 0, by decide, by decide⟩
def 段218 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨2, 2, by decide⟩, 0, 1, by decide, by decide⟩
def 段219 : Seg Pr := ⟨.down, ⟨0, 2, by decide⟩, ⟨0, 1, by decide⟩, 0, 2, by decide, by decide⟩
def 段220 : Seg Pr := ⟨.up, ⟨0, 0, by decide⟩, ⟨0, 1, by decide⟩, 0, 0, by decide, by decide⟩
def 段221 : Seg Pr := ⟨.down, ⟨0, 3, by decide⟩, ⟨2, 2, by decide⟩, 1, 2, by decide, by decide⟩
def 段222 : Seg Pr := ⟨.down, ⟨1, 3, by decide⟩, ⟨1, 2, by decide⟩, 1, 2, by decide, by decide⟩
namespace 检1原嵌一
def z : Center Pr := ⟨0, 段0, 段1, 段2, [], by decide +kernel, by decide +kernel⟩
example : z.zone.core = z.core := by decide +kernel
end 检1原嵌一
namespace 检2原嵌一
def z : Center Pr := ⟨0, 段3, 段4, 段5, [], by decide +kernel, by decide +kernel⟩
example : z.zZone.core = z.core := by decide +kernel
end 检2原嵌一
namespace 检3原嵌一
def z : Center Pr := ⟨0, 段6, 段7, 段8, [], by decide +kernel, by decide +kernel⟩
example : z.a.range.contains z.core ∧ z.b.range.contains z.core ∧ z.c.range.contains z.core := by decide +kernel
end 检3原嵌一
namespace 检4原嵌一
def z : Center Pr := ⟨0, 段9, 段10, 段11, [], by decide +kernel, by decide +kernel⟩
example : ∀ s ∈ z.cover, overlaps z.core s.range := by decide +kernel
end 检4原嵌一
namespace 检5原嵌一
def z : Center Pr := ⟨0, 段12, 段13, 段14, [], by decide +kernel, by decide +kernel⟩
example : z.zone.hull = hullInterval z.core (z.cover.map (·.range)) := by decide +kernel
end 检5原嵌一
namespace 检6原嵌一
def z : Center Pr := ⟨0, 段15, 段16, 段17, [], by decide +kernel, by decide +kernel⟩
example : z.zZone.hull = hullInterval z.core (z.zSegs.map (·.range)) := by decide +kernel
end 检6原嵌一
namespace 检7原嵌一
def z : Center Pr := ⟨0, 段18, 段19, 段20, [], by decide +kernel, by decide +kernel⟩
example : z.zone.hull = hullInterval z.a.range ((z.b :: z.c :: z.more).map (·.range)) := by decide +kernel
end 检7原嵌一
namespace 检8原嵌一
def z : Center Pr := ⟨0, 段21, 段22, 段10, [], by decide +kernel, by decide +kernel⟩
example : ∀ s ∈ z.cover, z.zone.hull.contains s.range := by decide +kernel
end 检8原嵌一
namespace 检9原嵌一
def z : Center Pr := ⟨0, 段23, 段24, 段25, [], by decide +kernel, by decide +kernel⟩
example : ∀ s ∈ z.zSegs, z.zZone.hull.contains s.range := by decide +kernel
end 检9原嵌一
namespace 检10原嵌一
def z : Center Pr := ⟨0, 段26, 段27, 段28, [], by decide +kernel, by decide +kernel⟩
example : z.zZone.hull.contains z.core := by decide +kernel
end 检10原嵌一
namespace 检11原嵌一
def z : Center Pr := ⟨0, 段23, 段29, 段30, [], by decide +kernel, by decide +kernel⟩
example : z.zone.hull.contains z.zZone.hull := by decide +kernel
end 检11原嵌一
namespace 检12原嵌一
def z : Center Pr := ⟨0, 段6, 段31, 段32, [], by decide +kernel, by decide +kernel⟩
def b : Bar Pr := ⟨0, 3, by decide⟩
example : ∀ s ∈ z.cover, b.contains s.range := by decide +kernel
example : b.contains z.zone.hull := by decide +kernel
end 检12原嵌一
namespace 检13原嵌一
def z : Center Pr := ⟨0, 段33, 段34, 段35, [], by decide +kernel, by decide +kernel⟩
def b : Bar Pr := ⟨0, 3, by decide⟩
example : ∀ s ∈ z.zSegs, b.contains s.range := by decide +kernel
example : b.contains z.zZone.hull := by decide +kernel
end 检13原嵌一
namespace 检14原嵌一
def z : Center Pr := ⟨0, 段36, 段37, 段38, [], by decide +kernel, by decide +kernel⟩
example : z.a ∈ z.zSegs := by decide +kernel
end 检14原嵌一
namespace 检15原嵌一
def z : Center Pr := ⟨0, 段9, 段39, 段40, [], by decide +kernel, by decide +kernel⟩
example : z.zSegs.Sublist z.cover := by decide +kernel
end 检15原嵌一
namespace 检16原嵌一
def z : Center Pr := ⟨0, 段41, 段35, 段42, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段43
example : s ∈ z.zSegs ↔ s ∈ z.cover ∧ s.dir = z.a.dir := by decide +kernel
end 检16原嵌一
namespace 检17原嵌一
def z : Center Pr := ⟨0, 段44, 段45, 段46, [], by decide +kernel, by decide +kernel⟩
example : z.cover.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
example : z.zSegs = evens z.cover := by decide +kernel
end 检17原嵌一
namespace 检17交替嵌一
def z : Center Pr := ⟨0, 段47, 段48, 段22, [段9, 段49], by decide +kernel, by decide +kernel⟩
example : ¬ (z.cover.IsChain (fun a b => a.dir ≠ b.dir)) := by decide +kernel
example : ¬ (z.zSegs = evens z.cover) := by decide +kernel
end 检17交替嵌一
namespace 检18原嵌一
def z : Center Pr := ⟨4, 段50, 段51, 段52, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段53, 段54, 段55, 段56, 段50, 段51, 段52]
def i : Nat := 4
def j : Nat := 7
example : window? xs i j = some z := by decide +kernel
example : z.start = i ∧ z.cover = xs.extract i j := by decide +kernel
end 检18原嵌一
namespace 检18窗口嵌一
def z : Center Pr := ⟨6, 段23, 段57, 段58, [段59, 段60, 段61, 段62], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := []
def i : Nat := 7
def j : Nat := 0
example : ¬ (window? xs i j = some z) := by decide +kernel
example : ¬ (z.start = i ∧ z.cover = xs.extract i j) := by decide +kernel
end 检18窗口嵌一
namespace 检19原嵌一
def z : Center Pr := ⟨3, 段63, 段64, 段65, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段66, 段67, 段68, 段63, 段64, 段65]
def i : Nat := 3
def j : Nat := 6
example : xs.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
example : window? xs i j = some z := by decide +kernel
example : z.cover.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
end 检19原嵌一
namespace 检19交替嵌一
def z : Center Pr := ⟨0, 段64, 段69, 段70, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段64, 段69, 段70]
def i : Nat := 0
def j : Nat := 3
example : ¬ (xs.IsChain (fun a b => a.dir ≠ b.dir)) := by decide +kernel
example : window? xs i j = some z := by decide +kernel
example : ¬ (z.cover.IsChain (fun a b => a.dir ≠ b.dir)) := by decide +kernel
end 检19交替嵌一
namespace 检19窗口嵌一
def z : Center Pr := ⟨0, 段0, 段35, 段71, [段72], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := []
def i : Nat := 0
def j : Nat := 0
example : xs.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
example : ¬ (window? xs i j = some z) := by decide +kernel
example : ¬ (z.cover.IsChain (fun a b => a.dir ≠ b.dir)) := by decide +kernel
end 检19窗口嵌一
namespace 检20原嵌一
def z : Center Pr := ⟨4, 段73, 段74, 段75, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段50, 段76, 段77, 段78, 段73, 段74, 段75]
def i : Nat := 4
def j : Nat := 7
example : xs.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
example : window? xs i j = some z := by decide +kernel
example : z.zSegs = evens (xs.extract i j) := by decide +kernel
end 检20原嵌一
namespace 检20交替嵌一
def z : Center Pr := ⟨0, 段79, 段80, 段81, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段79, 段80, 段81]
def i : Nat := 0
def j : Nat := 3
example : ¬ (xs.IsChain (fun a b => a.dir ≠ b.dir)) := by decide +kernel
example : window? xs i j = some z := by decide +kernel
example : ¬ (z.zSegs = evens (xs.extract i j)) := by decide +kernel
end 检20交替嵌一
namespace 检20窗口嵌一
def z : Center Pr := ⟨0, 段82, 段83, 段84, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段9]
def i : Nat := 0
def j : Nat := 0
example : xs.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
example : ¬ (window? xs i j = some z) := by decide +kernel
example : ¬ (z.zSegs = evens (xs.extract i j)) := by decide +kernel
end 检20窗口嵌一
namespace 检21原嵌一
def z : Center Pr := ⟨0, 段85, 段86, 段87, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段85, 段86, 段87, 段88, 段89]
def k : Nat := 3
example : z.thirdShapeAt .up xs k = true := by decide +kernel
example : 
      xs.extract z.start z.stop = z.cover ∧
      ( xs[k]? = some 段88 ∧ xs[k+1]? = some 段89 ∧
        (k + 1 = z.stop ∨ (k = z.stop ∧ z.leavesUp 段88)) ∧ z.thirdBuyEvent 段88 段89) := by decide +kernel
end 检21原嵌一
namespace 检22原嵌一
def z : Center Pr := ⟨0, 段54, 段40, 段90, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段54, 段40, 段90, 段91, 段92]
def k : Nat := 3
example : z.thirdShapeAt .down xs k = true := by decide +kernel
example : 
      xs.extract z.start z.stop = z.cover ∧
      ( xs[k]? = some 段91 ∧ xs[k+1]? = some 段92 ∧
        (k + 1 = z.stop ∨ (k = z.stop ∧ z.leavesDown 段91)) ∧ z.thirdSellEvent 段91 段92) := by decide +kernel
end 检22原嵌一
namespace 检23原嵌一
def z : Center Pr := ⟨3, 段93, 段41, 段94, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段93, 段95, 段12, 段93, 段41, 段94, 段96]
def d : Dir := .up
def k : Nat := 5
example : z.thirdShapeAt d xs k = true := by decide +kernel
example : k + 1 = z.stop ∨ k = z.stop := by decide +kernel
end 检23原嵌一
namespace 检24原嵌一
def z : Center Pr := ⟨0, 段44, 段32, 段97, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段44, 段32, 段97, 段98, 段99]
def d : Dir := .up
def k : Nat := 3
example : z.thirdAt d xs k = true := by decide +kernel
example : z.thirdShapeAt d xs k = true := by decide +kernel
end 检24原嵌一
namespace 检25原嵌一
def z : Center Pr := ⟨0, 段44, 段100, 段12, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段44, 段100, 段12, 段88, 段98]
def d : Dir := .up
def k : Nat := 3
example : z.thirdAt d xs k = true := by decide +kernel
example : z.start + 3 ≤ k := by decide +kernel
end 检25原嵌一
namespace 检26原嵌一
def z : Center Pr := ⟨0, 段101, 段102, 段103, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段101, 段102, 段103, 段14, 段104]
def d : Dir := .up
def k : Nat := 3
example : z.thirdAt d xs k = true := by decide +kernel
example : (List.range k).all (fun j => !z.thirdShapeAt d xs j) = true := by decide +kernel
end 检26原嵌一
namespace 检27原嵌一
def z : Center Pr := ⟨0, 段105, 段106, 段107, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段105, 段106, 段107, 段98, 段108]
def d : Dir := .up
def k : Nat := 3
def k' : Nat := 3
example : z.thirdAt d xs k = true := by decide +kernel
example : z.thirdAt d xs k' = true := by decide +kernel
example : k = k' := by decide +kernel
end 检27原嵌一
namespace 检28原嵌一
def z : Center Pr := ⟨0, 段109, 段48, 段110, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段109, 段48, 段110, 段79, 段111]
def d : Dir := .up
def k : Nat := 3
example : z.thirdAt d xs k = true ↔
      z.start + 3 ≤ k ∧ z.thirdShapeAt d xs k = true ∧
        (k + 1 = z.stop ∨ (k = z.stop ∧ z.thirdShapeAt d xs (z.stop - 1) = false)) := by decide +kernel
end 检28原嵌一
namespace 检29原嵌一
def z : Center Pr := ⟨0, 段112, 段97, 段113, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段112, 段97, 段113, 段103, 段114]
def d : Dir := .down
def k : Nat := 3
def k' : Nat := 3
example : xs.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
example : z.thirdShapeAt d xs k = true := by decide +kernel
example : z.thirdShapeAt d xs k' = true := by decide +kernel
example : k = k' := by decide +kernel
end 检29原嵌一
namespace 检29交替嵌一
def z : Center Pr := ⟨0, 段115, 段116, 段93, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段115, 段116, 段93, 段117, 段117]
def d : Dir := .down
def k : Nat := 2
def k' : Nat := 3
example : ¬ (xs.IsChain (fun a b => a.dir ≠ b.dir)) := by decide +kernel
example : z.thirdShapeAt d xs k = true := by decide +kernel
example : z.thirdShapeAt d xs k' = true := by decide +kernel
example : ¬ (k = k') := by decide +kernel
end 检29交替嵌一
namespace 检30原嵌一
def z : Center Pr := ⟨0, 段118, 段51, 段119, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段118, 段51, 段119, 段18, 段120, 段121, 段122]
def d : Dir := .down
def k : Nat := 3
example : xs.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
example : z.thirdAt d xs k = true ↔ z.start + 3 ≤ k ∧ z.thirdShapeAt d xs k = true := by decide +kernel
end 检30原嵌一
namespace 检30交替嵌一
def z : Center Pr := ⟨0, 段89, 段123, 段124, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段89, 段123, 段124, 段98, 段104]
def d : Dir := .up
def k : Nat := 3
example : ¬ (xs.IsChain (fun a b => a.dir ≠ b.dir)) := by decide +kernel
example : ¬ (z.thirdAt d xs k = true ↔ z.start + 3 ≤ k ∧ z.thirdShapeAt d xs k = true) := by decide +kernel
end 检30交替嵌一
namespace 检31原嵌一
def z : Center Pr := ⟨2, 段125, 段126, 段127, [段128], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段129, 段50, 段125, 段126, 段127, 段128, 段79]
def d : Dir := .up
example : z.thirdAt d xs (z.stop - 1) = true := by decide +kernel
example : z.more ≠ [] := by decide +kernel
end 检31原嵌一
namespace 检32原嵌一
def z : Center Pr := ⟨0, 段130, 段131, 段37, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段130, 段131, 段37, 段132, 段133]
def d : Dir := .up
example : z.more = [] := by decide +kernel
example : z.thirdShapeAt d xs z.stop = true := by decide +kernel
example : z.thirdAt d xs z.stop = true ↔ z.thirdShapeAt d xs (z.stop - 1) = false := by decide +kernel
end 检32原嵌一
namespace 检33原嵌一
def z : Center Pr := ⟨0, 段36, 段13, 段12, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段36, 段13, 段12, 段104, 段104]
def d : Dir := .up
def k : Nat := 3
example : z.departureIndex? d xs = some k ↔ z.thirdAt d xs k = true := by decide +kernel
end 检33原嵌一
namespace 检34原嵌一
def z : Center Pr := ⟨0, 段134, 段5, 段54, [段121], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段134, 段5, 段54, 段121, 段88]
def k : Nat := 3
example : z.thirdBuyAt xs k = true ↔ z.departureIndex? .up xs = some k := by decide +kernel
end 检34原嵌一
namespace 检35原嵌一
def z : Center Pr := ⟨1, 段75, 段52, 段73, [段21], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段135, 段75, 段52, 段73, 段21, 段136]
def k : Nat := 4
example : z.thirdSellAt xs k = true ↔ z.departureIndex? .down xs = some k := by decide +kernel
end 检35原嵌一
namespace 检36原嵌一
def z : Center Pr := ⟨0, 段134, 段137, 段138, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段134, 段137, 段138, 段73, 段139]
example : z.destroyed xs = ([Dir.up, .down].any fun d => (List.range xs.length).any (z.thirdAt d xs)) := by decide +kernel
end 检36原嵌一
namespace 检37原嵌一
def z : Center Pr := ⟨0, 段73, 段140, 段141, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段88
example : ¬ (z.leavesUp s ∧ z.leavesDown s) := by decide +kernel
end 检37原嵌一
namespace 检38原嵌一
def z : Center Pr := ⟨0, 段23, 段142, 段143, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := 段52
def back : Seg Pr := 段73
example : ¬ (z.thirdBuyEvent leave back ∧ z.thirdSellEvent leave back) := by decide +kernel
end 检38原嵌一
namespace 检39原嵌一
def z : Center Pr := ⟨0, 段23, 段144, 段145, [], by decide +kernel, by decide +kernel⟩
def l₁ : Seg Pr := 段146
def l₂ : Seg Pr := 段147
def back : Seg Pr := 段3
example : ¬ (z.thirdBuyEvent l₁ back ∧ z.thirdSellEvent l₂ back) := by decide +kernel
end 检39原嵌一
namespace 检40原嵌一
def z : Center Pr := ⟨0, 段116, 段148, 段100, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段116, 段148, 段100, 段104, 段96]
def k : Nat := 3
example : ¬ (z.thirdShapeAt .up xs k = true ∧ z.thirdShapeAt .down xs k = true) := by decide +kernel
end 检40原嵌一
namespace 检41原嵌一
def z : Center Pr := ⟨0, 段149, 段150, 段80, [段54], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段149, 段150, 段80, 段54, 段96]
def k : Nat := 3
def k' : Nat := 0
example : ¬ (z.thirdAt .up xs k = true ∧ z.thirdAt .down xs k' = true) := by decide +kernel
end 检41原嵌一
namespace 检42原嵌一
def z : Center Pr := ⟨0, 段21, 段137, 段151, [段152], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段21, 段137, 段151, 段152, 段104]
def k : Nat := 3
def k' : Nat := 0
example : ¬ (z.thirdBuyAt xs k = true ∧ z.thirdSellAt xs k' = true) := by decide +kernel
end 检42原嵌一
namespace 检43原嵌一
def z : Center Pr := ⟨0, 段109, 段31, 段153, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段109, 段31, 段153, 段154, 段79]
example : ¬ ((z.departureIndex? .up xs).isSome = true ∧ (z.departureIndex? .down xs).isSome = true) := by decide +kernel
end 检43原嵌一
namespace 检44原嵌一
def z : Center Pr := ⟨0, 段155, 段68, 段156, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段103
example : ¬ z.extendsWith s ↔ z.leavesUp s ∨ z.leavesDown s := by decide +kernel
end 检44原嵌一
namespace 检45原嵌一
def z : Center Pr := ⟨0, 段18, 段142, 段157, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段103
example : (z.extendsWith s ∧ ¬ z.leavesUp s ∧ ¬ z.leavesDown s) ∨
    (¬ z.extendsWith s ∧ z.leavesUp s ∧ ¬ z.leavesDown s) ∨
    (¬ z.extendsWith s ∧ ¬ z.leavesUp s ∧ z.leavesDown s) := by decide +kernel
end 检45原嵌一
namespace 检46原嵌一
def z : Center Pr := ⟨0, 段50, 段158, 段159, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段44
example : s.range.hi = z.core.lo := by decide +kernel
example : z.extendsWith s := by decide +kernel
end 检46原嵌一
namespace 检47原嵌一
def z : Center Pr := ⟨0, 段9, 段126, 段160, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段6
example : s.range.lo = z.core.hi := by decide +kernel
example : z.extendsWith s := by decide +kernel
end 检47原嵌一
namespace 检48原嵌一
def z : Center Pr := ⟨0, 段9, 段161, 段162, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := 段163
def back : Seg Pr := 段12
example : z.thirdBuyEvent leave back := by decide +kernel
example : ¬ z.extendsWith back := by decide +kernel
end 检48原嵌一
namespace 检49原嵌一
def z : Center Pr := ⟨0, 段0, 段164, 段165, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := 段13
def back : Seg Pr := 段166
example : z.thirdSellEvent leave back := by decide +kernel
example : ¬ z.extendsWith back := by decide +kernel
end 检49原嵌一
namespace 检50原嵌一
def z : Center Pr := ⟨0, 段50, 段167, 段152, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := 段168
def back : Seg Pr := 段169
example : back.range.hi = z.core.lo := by decide +kernel
example : ¬ z.thirdSellEvent leave back := by decide +kernel
end 检50原嵌一
namespace 检51原嵌一
def z : Center Pr := ⟨0, 段9, 段145, 段170, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := 段25
def back : Seg Pr := 段171
example : back.range.lo = z.core.hi := by decide +kernel
example : ¬ z.thirdBuyEvent leave back := by decide +kernel
end 检51原嵌一
namespace 检52原嵌一
def z : Center Pr := ⟨3, 段26, 段172, 段173, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段163, 段174, 段156, 段26, 段172, 段173, 段73]
def i : Nat := 3
def j : Nat := 6
def s : Seg Pr := 段73
example : window? xs i j = some z := by decide +kernel
example : xs[j]? = some s := by decide +kernel
example : (window? xs i (j+1)).isSome = true ↔ z.extendsWith s := by decide +kernel
end 检52原嵌一
namespace 检52窗口嵌一
def z : Center Pr := ⟨0, 段89, 段175, 段176, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段170]
def i : Nat := 7
def j : Nat := 0
def s : Seg Pr := 段170
example : ¬ (window? xs i j = some z) := by decide +kernel
example : xs[j]? = some s := by decide +kernel
example : ¬ ((window? xs i (j+1)).isSome = true ↔ z.extendsWith s) := by decide +kernel
end 检52窗口嵌一
namespace 检53原嵌一
def z : Center Pr := ⟨3, 段23, 段177, 段40, [], by decide +kernel, by decide +kernel⟩
def z' : Center Pr := ⟨3, 段23, 段177, 段40, [段178], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段19, 段75, 段179, 段23, 段177, 段40, 段178]
def i : Nat := 3
def j : Nat := 6
example : window? xs i j = some z := by decide +kernel
example : window? xs i (j+1) = some z' := by decide +kernel
example : z'.core = z.core := by decide +kernel
end 检53原嵌一
namespace 检53原窗嵌一
def z : Center Pr := ⟨0, 段73, 段131, 段180, [], by decide +kernel, by decide +kernel⟩
def z' : Center Pr := ⟨4, 段181, 段182, 段183, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段183, 段184, 段123, 段27, 段181, 段182, 段183]
def i : Nat := 4
def j : Nat := 6
example : ¬ (window? xs i j = some z) := by decide +kernel
example : window? xs i (j+1) = some z' := by decide +kernel
example : ¬ (z'.core = z.core) := by decide +kernel
end 检53原窗嵌一
namespace 检53后窗嵌一
def z : Center Pr := ⟨4, 段52, 段94, 段13, [], by decide +kernel, by decide +kernel⟩
def z' : Center Pr := ⟨0, 段155, 段185, 段131, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段96, 段186, 段36, 段187, 段52, 段94, 段13]
def i : Nat := 4
def j : Nat := 7
example : window? xs i j = some z := by decide +kernel
example : ¬ (window? xs i (j+1) = some z') := by decide +kernel
example : ¬ (z'.core = z.core) := by decide +kernel
end 检53后窗嵌一
namespace 检54原嵌一
def z : Center Pr := ⟨3, 段155, 段165, 段188, [], by decide +kernel, by decide +kernel⟩
def z' : Center Pr := ⟨3, 段155, 段165, 段188, [段189], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段190, 段191, 段61, 段155, 段165, 段188, 段189]
def i : Nat := 3
def j : Nat := 6
def s : Seg Pr := 段189
example : window? xs i j = some z := by decide +kernel
example : xs[j]? = some s := by decide +kernel
example : window? xs i (j+1) = some z' := by decide +kernel
example : z'.cover = z.cover ++ [s] := by decide +kernel
end 检54原嵌一
namespace 检54原窗嵌一
def z : Center Pr := ⟨0, 段177, 段192, 段193, [段194, 段195, 段196, 段129], by decide +kernel, by decide +kernel⟩
def z' : Center Pr := ⟨2, 段130, 段27, 段197, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段188, 段150, 段130, 段27, 段197]
def i : Nat := 2
def j : Nat := 4
def s : Seg Pr := 段197
example : ¬ (window? xs i j = some z) := by decide +kernel
example : xs[j]? = some s := by decide +kernel
example : window? xs i (j+1) = some z' := by decide +kernel
example : ¬ (z'.cover = z.cover ++ [s]) := by decide +kernel
end 检54原窗嵌一
namespace 检54后窗嵌一
def z : Center Pr := ⟨1, 段14, 段198, 段85, [], by decide +kernel, by decide +kernel⟩
def z' : Center Pr := ⟨0, 段9, 段199, 段71, [段9, 段193], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段3, 段14, 段198, 段85, 段79]
def i : Nat := 1
def j : Nat := 4
def s : Seg Pr := 段79
example : window? xs i j = some z := by decide +kernel
example : xs[j]? = some s := by decide +kernel
example : ¬ (window? xs i (j+1) = some z') := by decide +kernel
example : ¬ (z'.cover = z.cover ++ [s]) := by decide +kernel
end 检54后窗嵌一
namespace 检55原嵌一
def z : Center Pr := ⟨3, 段9, 段150, 段200, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段95, 段89, 段201, 段9, 段150, 段200, 段85]
def i : Nat := 3
def j : Nat := 6
def s : Seg Pr := 段85
example : window? xs i j = some z := by decide +kernel
example : xs[j]? = some s := by decide +kernel
example : window? xs i (j+1) = none ↔ z.leavesUp s ∨ z.leavesDown s := by decide +kernel
end 检55原嵌一
namespace 检55窗口嵌一
def z : Center Pr := ⟨0, 段202, 段46, 段203, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段97]
def i : Nat := 7
def j : Nat := 0
def s : Seg Pr := 段97
example : ¬ (window? xs i j = some z) := by decide +kernel
example : xs[j]? = some s := by decide +kernel
example : ¬ (window? xs i (j+1) = none ↔ z.leavesUp s ∨ z.leavesDown s) := by decide +kernel
end 检55窗口嵌一
namespace 检56原嵌一
def z : Center Pr := ⟨1, 段116, 段204, 段80, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段175, 段116, 段204, 段80, 段120, 段205]
example : z.destroyed xs = true := by decide +kernel
example : (List.range xs.length).any (fun k => match xs[k+1]? with | none => false | some back => decide ((k+1 = z.stop ∨ k = z.stop) ∧ (z.leavesUp back ∨ z.leavesDown back))) = true := by decide +kernel
end 检56原嵌一
namespace 检57原嵌一
def xs : List (Seg Pr) := [段3, 段206, 段180]
def i : Nat := 0
example : CanSeedCenter xs i = true ↔ (window? xs i (i+3)).isSome = true := by decide +kernel
end 检57原嵌一
namespace 检58原嵌一
def z : Center Pr := ⟨0, 段3, 段8, 段28, [], by decide +kernel, by decide +kernel⟩
abbrev f := 嵌一
example : (centerMapEmb f z).zone = coreHullMapEmb f z.zone := by decide +kernel
end 检58原嵌一
namespace 检58原嵌二
def z : Center Pr := ⟨0, 段3, 段8, 段28, [], by decide +kernel, by decide +kernel⟩
abbrev f := 嵌二
example : (centerMapEmb f z).zone = coreHullMapEmb f z.zone := by decide +kernel
end 检58原嵌二
namespace 检59原嵌一
def z : Center Pr := ⟨0, 段116, 段207, 段208, [], by decide +kernel, by decide +kernel⟩
example : z.dual.zone = dualCoreHull z.zone := by decide +kernel
end 检59原嵌一
namespace 检60原嵌一
def z : Center Pr := ⟨0, 段9, 段30, 段170, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段89
abbrev f := 嵌一
example : (centerMapEmb f z).extendsWith (s.mapEmb f) ↔ z.extendsWith s := by decide +kernel
end 检60原嵌一
namespace 检60原嵌二
def z : Center Pr := ⟨0, 段9, 段30, 段170, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段89
abbrev f := 嵌二
example : (centerMapEmb f z).extendsWith (s.mapEmb f) ↔ z.extendsWith s := by decide +kernel
end 检60原嵌二
namespace 检61原嵌一
def z : Center Pr := ⟨0, 段26, 段57, 段10, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段138
abbrev f := 嵌一
example : (centerMapEmb f z).leavesUp (s.mapEmb f) ↔ z.leavesUp s := by decide +kernel
end 检61原嵌一
namespace 检61原嵌二
def z : Center Pr := ⟨0, 段26, 段57, 段10, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段138
abbrev f := 嵌二
example : (centerMapEmb f z).leavesUp (s.mapEmb f) ↔ z.leavesUp s := by decide +kernel
end 检61原嵌二
namespace 检62原嵌一
def z : Center Pr := ⟨0, 段155, 段84, 段159, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段206
abbrev f := 嵌一
example : (centerMapEmb f z).leavesDown (s.mapEmb f) ↔ z.leavesDown s := by decide +kernel
end 检62原嵌一
namespace 检62原嵌二
def z : Center Pr := ⟨0, 段155, 段84, 段159, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段206
abbrev f := 嵌二
example : (centerMapEmb f z).leavesDown (s.mapEmb f) ↔ z.leavesDown s := by decide +kernel
end 检62原嵌二
namespace 检63原嵌一
def z : Center Pr := ⟨0, 段130, 段105, 段209, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := 段128
def back : Seg Pr := 段210
abbrev f := 嵌一
example : (centerMapEmb f z).thirdBuyEvent (leave.mapEmb f) (back.mapEmb f) ↔
      z.thirdBuyEvent leave back := by decide +kernel
end 检63原嵌一
namespace 检63原嵌二
def z : Center Pr := ⟨0, 段130, 段105, 段209, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := 段128
def back : Seg Pr := 段210
abbrev f := 嵌二
example : (centerMapEmb f z).thirdBuyEvent (leave.mapEmb f) (back.mapEmb f) ↔
      z.thirdBuyEvent leave back := by decide +kernel
end 检63原嵌二
namespace 检64原嵌一
def z : Center Pr := ⟨0, 段211, 段17, 段212, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := 段22
def back : Seg Pr := 段159
abbrev f := 嵌一
example : (centerMapEmb f z).thirdSellEvent (leave.mapEmb f) (back.mapEmb f) ↔
      z.thirdSellEvent leave back := by decide +kernel
end 检64原嵌一
namespace 检64原嵌二
def z : Center Pr := ⟨0, 段211, 段17, 段212, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := 段22
def back : Seg Pr := 段159
abbrev f := 嵌二
example : (centerMapEmb f z).thirdSellEvent (leave.mapEmb f) (back.mapEmb f) ↔
      z.thirdSellEvent leave back := by decide +kernel
end 检64原嵌二
namespace 检65原嵌一
def z : Center Pr := ⟨0, 段213, 段13, 段41, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段213, 段13, 段41, 段3, 段108]
abbrev f := 嵌一
example : (centerMapEmb f z).destroyed (xs.map (Seg.mapEmb f)) = z.destroyed xs := by decide +kernel
end 检65原嵌一
namespace 检65原嵌二
def z : Center Pr := ⟨0, 段213, 段13, 段41, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段213, 段13, 段41, 段3, 段108]
abbrev f := 嵌二
example : (centerMapEmb f z).destroyed (xs.map (Seg.mapEmb f)) = z.destroyed xs := by decide +kernel
end 检65原嵌二
namespace 检66原嵌一
def z : Center Pr := ⟨0, 段134, 段183, 段13, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段214
example : z.dual.extendsWith (dualSeg s) ↔ z.extendsWith s := by decide +kernel
end 检66原嵌一
namespace 检67原嵌一
def z : Center Pr := ⟨0, 段26, 段29, 段215, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段216
example : z.dual.leavesUp (dualSeg s) ↔ z.leavesDown s := by decide +kernel
end 检67原嵌一
namespace 检68原嵌一
def z : Center Pr := ⟨0, 段15, 段217, 段8, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段170
example : z.dual.leavesDown (dualSeg s) ↔ z.leavesUp s := by decide +kernel
end 检68原嵌一
namespace 检69原嵌一
def z : Center Pr := ⟨0, 段9, 段157, 段191, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := 段89
def back : Seg Pr := 段23
example : z.dual.thirdBuyEvent (dualSeg leave) (dualSeg back) ↔ z.thirdSellEvent leave back := by decide +kernel
end 检69原嵌一
namespace 检70原嵌一
def z : Center Pr := ⟨0, 段89, 段210, 段77, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := 段96
def back : Seg Pr := 段18
example : z.dual.thirdSellEvent (dualSeg leave) (dualSeg back) ↔ z.thirdBuyEvent leave back := by decide +kernel
end 检70原嵌一
namespace 检71原嵌一
def z : Center Pr := ⟨2, 段37, 段218, 段41, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段219, 段43, 段37, 段218, 段41, 段220, 段166]
def k : Nat := 0
example : z.dual.thirdBuyAt (xs.map dualSeg) k = z.thirdSellAt xs k := by decide +kernel
end 检71原嵌一
namespace 检72原嵌一
def z : Center Pr := ⟨0, 段55, 段221, 段23, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段55, 段221, 段23, 段3, 段3]
def k : Nat := 0
example : z.dual.thirdSellAt (xs.map dualSeg) k = z.thirdBuyAt xs k := by decide +kernel
end 检72原嵌一
namespace 检73原嵌一
def z : Center Pr := ⟨0, 段222, 段52, 段12, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段222, 段52, 段12, 段79, 段88]
example : z.dual.destroyed (xs.map dualSeg) = z.destroyed xs := by decide +kernel
end 检73原嵌一
end 正序
namespace 反序
abbrev Pr := OrderDual (Fin 4)
def 嵌一 : OrderEmb Pr (OrderDual (Fin 8)) := ⟨fun x => (⟨x.val + 1, by have := x.isLt; omega⟩ : Fin 8), by decide +kernel⟩
def 嵌二 : OrderEmb Pr (OrderDual (Fin 8)) := ⟨fun x => (⟨2 * x.val, by have := x.isLt; omega⟩ : Fin 8), by decide +kernel⟩
def 段0 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨0, 1, by decide⟩, 2, 2, by decide, by decide⟩
def 段1 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 2, by decide⟩, 0, 2, by decide, by decide⟩
def 段2 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 1, by decide⟩, 2, 3, by decide, by decide⟩
def 段3 : Seg Pr := ⟨.down, ⟨1, 1, by decide⟩, ⟨0, 1, by decide⟩, 1, 1, by decide, by decide⟩
def 段4 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 2, by decide⟩, 1, 2, by decide, by decide⟩
def 段5 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨1, 1, by decide⟩, 2, 2, by decide, by decide⟩
def 段6 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨2, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段7 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 0, by decide⟩, 0, 0, by decide, by decide⟩
def 段8 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 2, by decide⟩, 2, 3, by decide, by decide⟩
def 段9 : Seg Pr := ⟨.down, ⟨2, 2, by decide⟩, ⟨2, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段10 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 0, by decide⟩, 3, 3, by decide, by decide⟩
def 段11 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 2, by decide⟩, 2, 1, by decide, by decide⟩
def 段12 : Seg Pr := ⟨.down, ⟨1, 1, by decide⟩, ⟨2, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段13 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 1, by decide⟩, 0, 0, by decide, by decide⟩
def 段14 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨0, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段15 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨1, 2, by decide⟩, 2, 1, by decide, by decide⟩
def 段16 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨2, 2, by decide⟩, 3, 2, by decide, by decide⟩
def 段17 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 0, by decide⟩, 2, 1, by decide, by decide⟩
def 段18 : Seg Pr := ⟨.down, ⟨2, 2, by decide⟩, ⟨1, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段19 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 2, by decide⟩, 3, 1, by decide, by decide⟩
def 段20 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 2, by decide⟩, 3, 2, by decide, by decide⟩
def 段21 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨1, 1, by decide⟩, 1, 1, by decide, by decide⟩
def 段22 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨2, 2, by decide⟩, 3, 3, by decide, by decide⟩
def 段23 : Seg Pr := ⟨.down, ⟨2, 2, by decide⟩, ⟨1, 1, by decide⟩, 2, 2, by decide, by decide⟩
def 段24 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 0, by decide⟩, 1, 0, by decide, by decide⟩
def 段25 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨2, 2, by decide⟩, 3, 1, by decide, by decide⟩
def 段26 : Seg Pr := ⟨.down, ⟨2, 2, by decide⟩, ⟨0, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段27 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨1, 2, by decide⟩, 3, 1, by decide, by decide⟩
def 段28 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 0, by decide⟩, 3, 2, by decide, by decide⟩
def 段29 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 0, by decide⟩, 1, 3, by decide, by decide⟩
def 段30 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨2, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段31 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段32 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 0, by decide⟩, 1, 2, by decide, by decide⟩
def 段33 : Seg Pr := ⟨.up, ⟨2, 1, by decide⟩, ⟨0, 1, by decide⟩, 1, 1, by decide, by decide⟩
def 段34 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 2, by decide⟩, 1, 3, by decide, by decide⟩
def 段35 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 1, by decide⟩, 3, 3, by decide, by decide⟩
def 段36 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨1, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段37 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 1, by decide⟩, 1, 0, by decide, by decide⟩
def 段38 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 1, by decide⟩, 2, 2, by decide, by decide⟩
def 段39 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 2, by decide⟩, 2, 3, by decide, by decide⟩
def 段40 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨1, 1, by decide⟩, 3, 2, by decide, by decide⟩
def 段41 : Seg Pr := ⟨.down, ⟨2, 2, by decide⟩, ⟨0, 0, by decide⟩, 2, 2, by decide, by decide⟩
def 段42 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 1, by decide⟩, 3, 2, by decide, by decide⟩
def 段43 : Seg Pr := ⟨.down, ⟨3, 3, by decide⟩, ⟨1, 2, by decide⟩, 3, 3, by decide, by decide⟩
def 段44 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨2, 2, by decide⟩, 2, 1, by decide, by decide⟩
def 段45 : Seg Pr := ⟨.up, ⟨3, 0, by decide⟩, ⟨0, 0, by decide⟩, 1, 2, by decide, by decide⟩
def 段46 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 1, by decide⟩, 1, 3, by decide, by decide⟩
def 段47 : Seg Pr := ⟨.up, ⟨2, 1, by decide⟩, ⟨1, 1, by decide⟩, 2, 1, by decide, by decide⟩
def 段48 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 0, by decide⟩, 2, 0, by decide, by decide⟩
def 段49 : Seg Pr := ⟨.up, ⟨1, 1, by decide⟩, ⟨2, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段50 : Seg Pr := ⟨.down, ⟨1, 1, by decide⟩, ⟨0, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段51 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨2, 2, by decide⟩, 1, 0, by decide, by decide⟩
def 段52 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 0, by decide⟩, 0, 1, by decide, by decide⟩
def 段53 : Seg Pr := ⟨.down, ⟨1, 0, by decide⟩, ⟨0, 0, by decide⟩, 1, 0, by decide, by decide⟩
def 段54 : Seg Pr := ⟨.down, ⟨1, 0, by decide⟩, ⟨2, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段55 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨2, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段56 : Seg Pr := ⟨.down, ⟨1, 0, by decide⟩, ⟨0, 2, by decide⟩, 0, 1, by decide, by decide⟩
def 段57 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨1, 2, by decide⟩, 3, 3, by decide, by decide⟩
def 段58 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 1, by decide⟩, 3, 2, by decide, by decide⟩
def 段59 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 0, by decide⟩, 2, 3, by decide, by decide⟩
def 段60 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨0, 0, by decide⟩, 2, 3, by decide, by decide⟩
def 段61 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 0, by decide⟩, 1, 3, by decide, by decide⟩
def 段62 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 1, by decide⟩, 1, 2, by decide, by decide⟩
def 段63 : Seg Pr := ⟨.up, ⟨3, 0, by decide⟩, ⟨0, 1, by decide⟩, 3, 0, by decide, by decide⟩
def 段64 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨0, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段65 : Seg Pr := ⟨.up, ⟨3, 2, by decide⟩, ⟨0, 0, by decide⟩, 3, 2, by decide, by decide⟩
def 段66 : Seg Pr := ⟨.down, ⟨1, 0, by decide⟩, ⟨2, 2, by decide⟩, 1, 0, by decide, by decide⟩
def 段67 : Seg Pr := ⟨.up, ⟨3, 1, by decide⟩, ⟨1, 1, by decide⟩, 1, 1, by decide, by decide⟩
def 段68 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨0, 1, by decide⟩, 1, 2, by decide, by decide⟩
def 段69 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 2, by decide⟩, 0, 1, by decide, by decide⟩
def 段70 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 1, by decide⟩, 2, 0, by decide, by decide⟩
def 段71 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 1, by decide⟩, 3, 3, by decide, by decide⟩
def 段72 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨1, 2, by decide⟩, 3, 2, by decide, by decide⟩
def 段73 : Seg Pr := ⟨.down, ⟨1, 1, by decide⟩, ⟨1, 1, by decide⟩, 1, 1, by decide, by decide⟩
def 段74 : Seg Pr := ⟨.up, ⟨2, 0, by decide⟩, ⟨1, 2, by decide⟩, 2, 0, by decide, by decide⟩
def 段75 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨1, 1, by decide⟩, 1, 1, by decide, by decide⟩
def 段76 : Seg Pr := ⟨.up, ⟨0, 0, by decide⟩, ⟨0, 1, by decide⟩, 0, 0, by decide, by decide⟩
def 段77 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 0, by decide⟩, 2, 2, by decide, by decide⟩
def 段78 : Seg Pr := ⟨.up, ⟨2, 1, by decide⟩, ⟨0, 1, by decide⟩, 2, 2, by decide, by decide⟩
def 段79 : Seg Pr := ⟨.down, ⟨0, 0, by decide⟩, ⟨1, 2, by decide⟩, 0, 0, by decide, by decide⟩
def 段80 : Seg Pr := ⟨.down, ⟨1, 0, by decide⟩, ⟨1, 1, by decide⟩, 0, 0, by decide, by decide⟩
def 段81 : Seg Pr := ⟨.up, ⟨1, 0, by decide⟩, ⟨0, 0, by decide⟩, 1, 1, by decide, by decide⟩
def 段82 : Seg Pr := ⟨.up, ⟨2, 2, by decide⟩, ⟨1, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段83 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 1, by decide⟩, 0, 3, by decide, by decide⟩
def 段84 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨2, 2, by decide⟩, 0, 3, by decide, by decide⟩
def 段85 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨0, 0, by decide⟩, 2, 2, by decide, by decide⟩
def 段86 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨0, 1, by decide⟩, 1, 1, by decide, by decide⟩
def 段87 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨2, 2, by decide⟩, 2, 3, by decide, by decide⟩
def 段88 : Seg Pr := ⟨.down, ⟨0, 0, by decide⟩, ⟨0, 1, by decide⟩, 0, 0, by decide, by decide⟩
def 段89 : Seg Pr := ⟨.down, ⟨1, 1, by decide⟩, ⟨0, 0, by decide⟩, 1, 1, by decide, by decide⟩
def 段90 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨0, 1, by decide⟩, 1, 1, by decide, by decide⟩
def 段91 : Seg Pr := ⟨.down, ⟨3, 3, by decide⟩, ⟨0, 0, by decide⟩, 3, 3, by decide, by decide⟩
def 段92 : Seg Pr := ⟨.up, ⟨3, 2, by decide⟩, ⟨1, 1, by decide⟩, 2, 3, by decide, by decide⟩
def 段93 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨1, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段94 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨0, 0, by decide⟩, 2, 1, by decide, by decide⟩
def 段95 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨0, 0, by decide⟩, 2, 0, by decide, by decide⟩
def 段96 : Seg Pr := ⟨.down, ⟨0, 0, by decide⟩, ⟨1, 1, by decide⟩, 0, 0, by decide, by decide⟩
def 段97 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨1, 1, by decide⟩, 3, 3, by decide, by decide⟩
def 段98 : Seg Pr := ⟨.down, ⟨0, 0, by decide⟩, ⟨0, 2, by decide⟩, 0, 0, by decide, by decide⟩
def 段99 : Seg Pr := ⟨.down, ⟨1, 0, by decide⟩, ⟨1, 1, by decide⟩, 1, 0, by decide, by decide⟩
def 段100 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 1, by decide⟩, 0, 2, by decide, by decide⟩
def 段101 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨1, 2, by decide⟩, 3, 3, by decide, by decide⟩
def 段102 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨1, 2, by decide⟩, 2, 1, by decide, by decide⟩
def 段103 : Seg Pr := ⟨.down, ⟨3, 3, by decide⟩, ⟨1, 1, by decide⟩, 3, 3, by decide, by decide⟩
def 段104 : Seg Pr := ⟨.down, ⟨0, 0, by decide⟩, ⟨2, 2, by decide⟩, 0, 0, by decide, by decide⟩
def 段105 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 1, by decide⟩, 1, 3, by decide, by decide⟩
def 段106 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨2, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段107 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨0, 2, by decide⟩, 3, 3, by decide, by decide⟩
def 段108 : Seg Pr := ⟨.down, ⟨0, 0, by decide⟩, ⟨0, 0, by decide⟩, 0, 0, by decide, by decide⟩
def 段109 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨2, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段110 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨1, 1, by decide⟩, 3, 2, by decide, by decide⟩
def 段111 : Seg Pr := ⟨.down, ⟨1, 0, by decide⟩, ⟨1, 2, by decide⟩, 1, 0, by decide, by decide⟩
def 段112 : Seg Pr := ⟨.up, ⟨2, 0, by decide⟩, ⟨0, 2, by decide⟩, 0, 0, by decide, by decide⟩
def 段113 : Seg Pr := ⟨.up, ⟨3, 1, by decide⟩, ⟨2, 2, by decide⟩, 3, 3, by decide, by decide⟩
def 段114 : Seg Pr := ⟨.up, ⟨3, 3, by decide⟩, ⟨2, 2, by decide⟩, 3, 3, by decide, by decide⟩
def 段115 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨2, 2, by decide⟩, 3, 1, by decide, by decide⟩
def 段116 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨1, 1, by decide⟩, 2, 2, by decide, by decide⟩
def 段117 : Seg Pr := ⟨.up, ⟨3, 3, by decide⟩, ⟨1, 2, by decide⟩, 3, 3, by decide, by decide⟩
def 段118 : Seg Pr := ⟨.up, ⟨1, 1, by decide⟩, ⟨0, 1, by decide⟩, 1, 1, by decide, by decide⟩
def 段119 : Seg Pr := ⟨.up, ⟨3, 0, by decide⟩, ⟨1, 2, by decide⟩, 3, 2, by decide, by decide⟩
def 段120 : Seg Pr := ⟨.up, ⟨2, 2, by decide⟩, ⟨2, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段121 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 1, by decide⟩, 0, 3, by decide, by decide⟩
def 段122 : Seg Pr := ⟨.up, ⟨3, 1, by decide⟩, ⟨0, 0, by decide⟩, 3, 2, by decide, by decide⟩
def 段123 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 2, by decide⟩, 3, 2, by decide, by decide⟩
def 段124 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨1, 1, by decide⟩, 2, 0, by decide, by decide⟩
def 段125 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨0, 1, by decide⟩, 2, 1, by decide, by decide⟩
def 段126 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨2, 2, by decide⟩, 2, 3, by decide, by decide⟩
def 段127 : Seg Pr := ⟨.down, ⟨1, 0, by decide⟩, ⟨0, 0, by decide⟩, 0, 0, by decide, by decide⟩
def 段128 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨0, 2, by decide⟩, 2, 0, by decide, by decide⟩
def 段129 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 2, by decide⟩, 1, 2, by decide, by decide⟩
def 段130 : Seg Pr := ⟨.down, ⟨2, 2, by decide⟩, ⟨0, 1, by decide⟩, 2, 2, by decide, by decide⟩
def 段131 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨2, 2, by decide⟩, 0, 0, by decide, by decide⟩
def 段132 : Seg Pr := ⟨.down, ⟨1, 0, by decide⟩, ⟨1, 1, by decide⟩, 0, 1, by decide, by decide⟩
def 段133 : Seg Pr := ⟨.down, ⟨1, 0, by decide⟩, ⟨1, 1, by decide⟩, 1, 1, by decide, by decide⟩
def 段134 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨1, 1, by decide⟩, 1, 2, by decide, by decide⟩
def 段135 : Seg Pr := ⟨.down, ⟨1, 0, by decide⟩, ⟨0, 1, by decide⟩, 0, 1, by decide, by decide⟩
def 段136 : Seg Pr := ⟨.up, ⟨3, 2, by decide⟩, ⟨1, 2, by decide⟩, 2, 3, by decide, by decide⟩
def 段137 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨2, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段138 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨0, 0, by decide⟩, 3, 3, by decide, by decide⟩
def 段139 : Seg Pr := ⟨.down, ⟨1, 0, by decide⟩, ⟨0, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段140 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨0, 2, by decide⟩, 0, 2, by decide, by decide⟩
def 段141 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 1, by decide⟩, 3, 1, by decide, by decide⟩
def 段142 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 1, by decide⟩, 3, 2, by decide, by decide⟩
def 段143 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨2, 2, by decide⟩, 2, 0, by decide, by decide⟩
def 段144 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 1, by decide⟩, 0, 1, by decide, by decide⟩
def 段145 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 2, by decide⟩, 1, 0, by decide, by decide⟩
def 段146 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨0, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段147 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨1, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段148 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨0, 1, by decide⟩, 2, 2, by decide, by decide⟩
def 段149 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨1, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段150 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 1, by decide⟩, 1, 1, by decide, by decide⟩
def 段151 : Seg Pr := ⟨.down, ⟨1, 0, by decide⟩, ⟨1, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段152 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 2, by decide⟩, 0, 3, by decide, by decide⟩
def 段153 : Seg Pr := ⟨.down, ⟨1, 0, by decide⟩, ⟨0, 1, by decide⟩, 1, 1, by decide, by decide⟩
def 段154 : Seg Pr := ⟨.up, ⟨0, 0, by decide⟩, ⟨0, 0, by decide⟩, 0, 0, by decide, by decide⟩
def 段155 : Seg Pr := ⟨.down, ⟨1, 1, by decide⟩, ⟨1, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段156 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨0, 0, by decide⟩, 2, 2, by decide, by decide⟩
def 段157 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 1, by decide⟩, 3, 3, by decide, by decide⟩
def 段158 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 0, by decide⟩, 3, 1, by decide, by decide⟩
def 段159 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 2, by decide⟩, 3, 3, by decide, by decide⟩
def 段160 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨2, 2, by decide⟩, 2, 1, by decide, by decide⟩
def 段161 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 0, by decide⟩, 2, 2, by decide, by decide⟩
def 段162 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 2, by decide⟩, 2, 3, by decide, by decide⟩
def 段163 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨2, 2, by decide⟩, 0, 1, by decide, by decide⟩
def 段164 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 2, by decide⟩, 3, 1, by decide, by decide⟩
def 段165 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 1, by decide⟩, 2, 2, by decide, by decide⟩
def 段166 : Seg Pr := ⟨.up, ⟨3, 3, by decide⟩, ⟨1, 1, by decide⟩, 3, 3, by decide, by decide⟩
def 段167 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨1, 2, by decide⟩, 1, 2, by decide, by decide⟩
def 段168 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨0, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段169 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨0, 0, by decide⟩, 2, 2, by decide, by decide⟩
def 段170 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 0, by decide⟩, 3, 3, by decide, by decide⟩
def 段171 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨2, 2, by decide⟩, 2, 0, by decide, by decide⟩
def 段172 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 2, by decide⟩, 1, 3, by decide, by decide⟩
def 段173 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨1, 1, by decide⟩, 3, 3, by decide, by decide⟩
def 段174 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 2, by decide⟩, 1, 2, by decide, by decide⟩
def 段175 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨1, 1, by decide⟩, 1, 2, by decide, by decide⟩
def 段176 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨0, 0, by decide⟩, 0, 0, by decide, by decide⟩
def 段177 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨1, 2, by decide⟩, 1, 2, by decide, by decide⟩
def 段178 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨2, 2, by decide⟩, 1, 0, by decide, by decide⟩
def 段179 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 2, by decide⟩, 0, 3, by decide, by decide⟩
def 段180 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨0, 1, by decide⟩, 2, 1, by decide, by decide⟩
def 段181 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨1, 2, by decide⟩, 0, 0, by decide, by decide⟩
def 段182 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 1, by decide⟩, 2, 1, by decide, by decide⟩
def 段183 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 1, by decide⟩, 2, 3, by decide, by decide⟩
def 段184 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 2, by decide⟩, 0, 0, by decide, by decide⟩
def 段185 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨0, 1, by decide⟩, 1, 0, by decide, by decide⟩
def 段186 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨1, 1, by decide⟩, 2, 3, by decide, by decide⟩
def 段187 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨1, 1, by decide⟩, 2, 2, by decide, by decide⟩
def 段188 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨0, 0, by decide⟩, 1, 1, by decide, by decide⟩
def 段189 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 2, by decide⟩, 3, 2, by decide, by decide⟩
def 段190 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨0, 1, by decide⟩, 0, 0, by decide, by decide⟩
def 段191 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 0, by decide⟩, 0, 3, by decide, by decide⟩
def 段192 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨2, 2, by decide⟩, 0, 2, by decide, by decide⟩
def 段193 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨2, 2, by decide⟩, 2, 3, by decide, by decide⟩
def 段194 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 2, by decide⟩, 1, 1, by decide, by decide⟩
def 段195 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨2, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段196 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 1, by decide⟩, 3, 0, by decide, by decide⟩
def 段197 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨1, 1, by decide⟩, 3, 1, by decide, by decide⟩
def 段198 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨1, 1, by decide⟩, 2, 1, by decide, by decide⟩
def 段199 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 1, by decide⟩, 2, 0, by decide, by decide⟩
def 段200 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 1, by decide⟩, 1, 1, by decide, by decide⟩
def 段201 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨1, 2, by decide⟩, 1, 0, by decide, by decide⟩
def 段202 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨0, 1, by decide⟩, 1, 2, by decide, by decide⟩
def 段203 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 2, by decide⟩, 2, 1, by decide, by decide⟩
def 段204 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 1, by decide⟩, 1, 2, by decide, by decide⟩
def 段205 : Seg Pr := ⟨.up, ⟨3, 2, by decide⟩, ⟨2, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段206 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨0, 0, by decide⟩, 0, 1, by decide, by decide⟩
def 段207 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 2, by decide⟩, 1, 0, by decide, by decide⟩
def 段208 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 2, by decide⟩, 2, 0, by decide, by decide⟩
def 段209 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 1, by decide⟩, 2, 1, by decide, by decide⟩
def 段210 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨1, 2, by decide⟩, 2, 2, by decide, by decide⟩
def 段211 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨0, 2, by decide⟩, 2, 1, by decide, by decide⟩
def 段212 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨0, 0, by decide⟩, 1, 1, by decide, by decide⟩
def 段213 : Seg Pr := ⟨.down, ⟨3, 2, by decide⟩, ⟨2, 2, by decide⟩, 3, 2, by decide, by decide⟩
def 段214 : Seg Pr := ⟨.down, ⟨2, 1, by decide⟩, ⟨0, 0, by decide⟩, 2, 1, by decide, by decide⟩
def 段215 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨2, 2, by decide⟩, 1, 3, by decide, by decide⟩
def 段216 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨2, 2, by decide⟩, 3, 3, by decide, by decide⟩
def 段217 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨1, 2, by decide⟩, 3, 3, by decide, by decide⟩
def 段218 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨2, 2, by decide⟩, 3, 2, by decide, by decide⟩
def 段219 : Seg Pr := ⟨.down, ⟨3, 1, by decide⟩, ⟨0, 1, by decide⟩, 3, 1, by decide, by decide⟩
def 段220 : Seg Pr := ⟨.up, ⟨3, 3, by decide⟩, ⟨0, 1, by decide⟩, 3, 3, by decide, by decide⟩
def 段221 : Seg Pr := ⟨.down, ⟨3, 0, by decide⟩, ⟨2, 2, by decide⟩, 2, 1, by decide, by decide⟩
def 段222 : Seg Pr := ⟨.down, ⟨2, 0, by decide⟩, ⟨1, 2, by decide⟩, 2, 1, by decide, by decide⟩
namespace 检1原嵌一
def z : Center Pr := ⟨0, 段0, 段1, 段2, [], by decide +kernel, by decide +kernel⟩
example : z.zone.core = z.core := by decide +kernel
end 检1原嵌一
namespace 检2原嵌一
def z : Center Pr := ⟨0, 段3, 段4, 段5, [], by decide +kernel, by decide +kernel⟩
example : z.zZone.core = z.core := by decide +kernel
end 检2原嵌一
namespace 检3原嵌一
def z : Center Pr := ⟨0, 段6, 段7, 段8, [], by decide +kernel, by decide +kernel⟩
example : z.a.range.contains z.core ∧ z.b.range.contains z.core ∧ z.c.range.contains z.core := by decide +kernel
end 检3原嵌一
namespace 检4原嵌一
def z : Center Pr := ⟨0, 段9, 段10, 段11, [], by decide +kernel, by decide +kernel⟩
example : ∀ s ∈ z.cover, overlaps z.core s.range := by decide +kernel
end 检4原嵌一
namespace 检5原嵌一
def z : Center Pr := ⟨0, 段12, 段13, 段14, [], by decide +kernel, by decide +kernel⟩
example : z.zone.hull = hullInterval z.core (z.cover.map (·.range)) := by decide +kernel
end 检5原嵌一
namespace 检6原嵌一
def z : Center Pr := ⟨0, 段15, 段16, 段17, [], by decide +kernel, by decide +kernel⟩
example : z.zZone.hull = hullInterval z.core (z.zSegs.map (·.range)) := by decide +kernel
end 检6原嵌一
namespace 检7原嵌一
def z : Center Pr := ⟨0, 段18, 段19, 段20, [], by decide +kernel, by decide +kernel⟩
example : z.zone.hull = hullInterval z.a.range ((z.b :: z.c :: z.more).map (·.range)) := by decide +kernel
end 检7原嵌一
namespace 检8原嵌一
def z : Center Pr := ⟨0, 段21, 段22, 段10, [], by decide +kernel, by decide +kernel⟩
example : ∀ s ∈ z.cover, z.zone.hull.contains s.range := by decide +kernel
end 检8原嵌一
namespace 检9原嵌一
def z : Center Pr := ⟨0, 段23, 段24, 段25, [], by decide +kernel, by decide +kernel⟩
example : ∀ s ∈ z.zSegs, z.zZone.hull.contains s.range := by decide +kernel
end 检9原嵌一
namespace 检10原嵌一
def z : Center Pr := ⟨0, 段26, 段27, 段28, [], by decide +kernel, by decide +kernel⟩
example : z.zZone.hull.contains z.core := by decide +kernel
end 检10原嵌一
namespace 检11原嵌一
def z : Center Pr := ⟨0, 段23, 段29, 段30, [], by decide +kernel, by decide +kernel⟩
example : z.zone.hull.contains z.zZone.hull := by decide +kernel
end 检11原嵌一
namespace 检12原嵌一
def z : Center Pr := ⟨0, 段6, 段31, 段32, [], by decide +kernel, by decide +kernel⟩
def b : Bar Pr := ⟨3, 0, by decide⟩
example : ∀ s ∈ z.cover, b.contains s.range := by decide +kernel
example : b.contains z.zone.hull := by decide +kernel
end 检12原嵌一
namespace 检13原嵌一
def z : Center Pr := ⟨0, 段33, 段34, 段35, [], by decide +kernel, by decide +kernel⟩
def b : Bar Pr := ⟨3, 0, by decide⟩
example : ∀ s ∈ z.zSegs, b.contains s.range := by decide +kernel
example : b.contains z.zZone.hull := by decide +kernel
end 检13原嵌一
namespace 检14原嵌一
def z : Center Pr := ⟨0, 段36, 段37, 段38, [], by decide +kernel, by decide +kernel⟩
example : z.a ∈ z.zSegs := by decide +kernel
end 检14原嵌一
namespace 检15原嵌一
def z : Center Pr := ⟨0, 段9, 段39, 段40, [], by decide +kernel, by decide +kernel⟩
example : z.zSegs.Sublist z.cover := by decide +kernel
end 检15原嵌一
namespace 检16原嵌一
def z : Center Pr := ⟨0, 段41, 段35, 段42, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段43
example : s ∈ z.zSegs ↔ s ∈ z.cover ∧ s.dir = z.a.dir := by decide +kernel
end 检16原嵌一
namespace 检17原嵌一
def z : Center Pr := ⟨0, 段44, 段45, 段46, [], by decide +kernel, by decide +kernel⟩
example : z.cover.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
example : z.zSegs = evens z.cover := by decide +kernel
end 检17原嵌一
namespace 检17交替嵌一
def z : Center Pr := ⟨0, 段47, 段48, 段22, [段9, 段49], by decide +kernel, by decide +kernel⟩
example : ¬ (z.cover.IsChain (fun a b => a.dir ≠ b.dir)) := by decide +kernel
example : ¬ (z.zSegs = evens z.cover) := by decide +kernel
end 检17交替嵌一
namespace 检18原嵌一
def z : Center Pr := ⟨4, 段50, 段51, 段52, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段53, 段54, 段55, 段56, 段50, 段51, 段52]
def i : Nat := 4
def j : Nat := 7
example : window? xs i j = some z := by decide +kernel
example : z.start = i ∧ z.cover = xs.extract i j := by decide +kernel
end 检18原嵌一
namespace 检18窗口嵌一
def z : Center Pr := ⟨6, 段23, 段57, 段58, [段59, 段60, 段61, 段62], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := []
def i : Nat := 7
def j : Nat := 0
example : ¬ (window? xs i j = some z) := by decide +kernel
example : ¬ (z.start = i ∧ z.cover = xs.extract i j) := by decide +kernel
end 检18窗口嵌一
namespace 检19原嵌一
def z : Center Pr := ⟨3, 段63, 段64, 段65, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段66, 段67, 段68, 段63, 段64, 段65]
def i : Nat := 3
def j : Nat := 6
example : xs.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
example : window? xs i j = some z := by decide +kernel
example : z.cover.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
end 检19原嵌一
namespace 检19交替嵌一
def z : Center Pr := ⟨0, 段64, 段69, 段70, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段64, 段69, 段70]
def i : Nat := 0
def j : Nat := 3
example : ¬ (xs.IsChain (fun a b => a.dir ≠ b.dir)) := by decide +kernel
example : window? xs i j = some z := by decide +kernel
example : ¬ (z.cover.IsChain (fun a b => a.dir ≠ b.dir)) := by decide +kernel
end 检19交替嵌一
namespace 检19窗口嵌一
def z : Center Pr := ⟨0, 段0, 段35, 段71, [段72], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := []
def i : Nat := 0
def j : Nat := 0
example : xs.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
example : ¬ (window? xs i j = some z) := by decide +kernel
example : ¬ (z.cover.IsChain (fun a b => a.dir ≠ b.dir)) := by decide +kernel
end 检19窗口嵌一
namespace 检20原嵌一
def z : Center Pr := ⟨4, 段73, 段74, 段75, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段50, 段76, 段77, 段78, 段73, 段74, 段75]
def i : Nat := 4
def j : Nat := 7
example : xs.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
example : window? xs i j = some z := by decide +kernel
example : z.zSegs = evens (xs.extract i j) := by decide +kernel
end 检20原嵌一
namespace 检20交替嵌一
def z : Center Pr := ⟨0, 段79, 段80, 段81, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段79, 段80, 段81]
def i : Nat := 0
def j : Nat := 3
example : ¬ (xs.IsChain (fun a b => a.dir ≠ b.dir)) := by decide +kernel
example : window? xs i j = some z := by decide +kernel
example : ¬ (z.zSegs = evens (xs.extract i j)) := by decide +kernel
end 检20交替嵌一
namespace 检20窗口嵌一
def z : Center Pr := ⟨0, 段82, 段83, 段84, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段9]
def i : Nat := 0
def j : Nat := 0
example : xs.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
example : ¬ (window? xs i j = some z) := by decide +kernel
example : ¬ (z.zSegs = evens (xs.extract i j)) := by decide +kernel
end 检20窗口嵌一
namespace 检21原嵌一
def z : Center Pr := ⟨0, 段85, 段86, 段87, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段85, 段86, 段87, 段88, 段89]
def k : Nat := 3
example : z.thirdShapeAt .up xs k = true := by decide +kernel
example : 
      xs.extract z.start z.stop = z.cover ∧
      ( xs[k]? = some 段88 ∧ xs[k+1]? = some 段89 ∧
        (k + 1 = z.stop ∨ (k = z.stop ∧ z.leavesUp 段88)) ∧ z.thirdBuyEvent 段88 段89) := by decide +kernel
end 检21原嵌一
namespace 检22原嵌一
def z : Center Pr := ⟨0, 段54, 段40, 段90, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段54, 段40, 段90, 段91, 段92]
def k : Nat := 3
example : z.thirdShapeAt .down xs k = true := by decide +kernel
example : 
      xs.extract z.start z.stop = z.cover ∧
      ( xs[k]? = some 段91 ∧ xs[k+1]? = some 段92 ∧
        (k + 1 = z.stop ∨ (k = z.stop ∧ z.leavesDown 段91)) ∧ z.thirdSellEvent 段91 段92) := by decide +kernel
end 检22原嵌一
namespace 检23原嵌一
def z : Center Pr := ⟨3, 段93, 段41, 段94, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段93, 段95, 段12, 段93, 段41, 段94, 段96]
def d : Dir := .up
def k : Nat := 5
example : z.thirdShapeAt d xs k = true := by decide +kernel
example : k + 1 = z.stop ∨ k = z.stop := by decide +kernel
end 检23原嵌一
namespace 检24原嵌一
def z : Center Pr := ⟨0, 段44, 段32, 段97, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段44, 段32, 段97, 段98, 段99]
def d : Dir := .up
def k : Nat := 3
example : z.thirdAt d xs k = true := by decide +kernel
example : z.thirdShapeAt d xs k = true := by decide +kernel
end 检24原嵌一
namespace 检25原嵌一
def z : Center Pr := ⟨0, 段44, 段100, 段12, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段44, 段100, 段12, 段88, 段98]
def d : Dir := .up
def k : Nat := 3
example : z.thirdAt d xs k = true := by decide +kernel
example : z.start + 3 ≤ k := by decide +kernel
end 检25原嵌一
namespace 检26原嵌一
def z : Center Pr := ⟨0, 段101, 段102, 段103, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段101, 段102, 段103, 段14, 段104]
def d : Dir := .up
def k : Nat := 3
example : z.thirdAt d xs k = true := by decide +kernel
example : (List.range k).all (fun j => !z.thirdShapeAt d xs j) = true := by decide +kernel
end 检26原嵌一
namespace 检27原嵌一
def z : Center Pr := ⟨0, 段105, 段106, 段107, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段105, 段106, 段107, 段98, 段108]
def d : Dir := .up
def k : Nat := 3
def k' : Nat := 3
example : z.thirdAt d xs k = true := by decide +kernel
example : z.thirdAt d xs k' = true := by decide +kernel
example : k = k' := by decide +kernel
end 检27原嵌一
namespace 检28原嵌一
def z : Center Pr := ⟨0, 段109, 段48, 段110, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段109, 段48, 段110, 段79, 段111]
def d : Dir := .up
def k : Nat := 3
example : z.thirdAt d xs k = true ↔
      z.start + 3 ≤ k ∧ z.thirdShapeAt d xs k = true ∧
        (k + 1 = z.stop ∨ (k = z.stop ∧ z.thirdShapeAt d xs (z.stop - 1) = false)) := by decide +kernel
end 检28原嵌一
namespace 检29原嵌一
def z : Center Pr := ⟨0, 段112, 段97, 段113, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段112, 段97, 段113, 段103, 段114]
def d : Dir := .down
def k : Nat := 3
def k' : Nat := 3
example : xs.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
example : z.thirdShapeAt d xs k = true := by decide +kernel
example : z.thirdShapeAt d xs k' = true := by decide +kernel
example : k = k' := by decide +kernel
end 检29原嵌一
namespace 检29交替嵌一
def z : Center Pr := ⟨0, 段115, 段116, 段93, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段115, 段116, 段93, 段117, 段117]
def d : Dir := .down
def k : Nat := 2
def k' : Nat := 3
example : ¬ (xs.IsChain (fun a b => a.dir ≠ b.dir)) := by decide +kernel
example : z.thirdShapeAt d xs k = true := by decide +kernel
example : z.thirdShapeAt d xs k' = true := by decide +kernel
example : ¬ (k = k') := by decide +kernel
end 检29交替嵌一
namespace 检30原嵌一
def z : Center Pr := ⟨0, 段118, 段51, 段119, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段118, 段51, 段119, 段18, 段120, 段121, 段122]
def d : Dir := .down
def k : Nat := 3
example : xs.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
example : z.thirdAt d xs k = true ↔ z.start + 3 ≤ k ∧ z.thirdShapeAt d xs k = true := by decide +kernel
end 检30原嵌一
namespace 检30交替嵌一
def z : Center Pr := ⟨0, 段89, 段123, 段124, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段89, 段123, 段124, 段98, 段104]
def d : Dir := .up
def k : Nat := 3
example : ¬ (xs.IsChain (fun a b => a.dir ≠ b.dir)) := by decide +kernel
example : ¬ (z.thirdAt d xs k = true ↔ z.start + 3 ≤ k ∧ z.thirdShapeAt d xs k = true) := by decide +kernel
end 检30交替嵌一
namespace 检31原嵌一
def z : Center Pr := ⟨2, 段125, 段126, 段127, [段128], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段129, 段50, 段125, 段126, 段127, 段128, 段79]
def d : Dir := .up
example : z.thirdAt d xs (z.stop - 1) = true := by decide +kernel
example : z.more ≠ [] := by decide +kernel
end 检31原嵌一
namespace 检32原嵌一
def z : Center Pr := ⟨0, 段130, 段131, 段37, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段130, 段131, 段37, 段132, 段133]
def d : Dir := .up
example : z.more = [] := by decide +kernel
example : z.thirdShapeAt d xs z.stop = true := by decide +kernel
example : z.thirdAt d xs z.stop = true ↔ z.thirdShapeAt d xs (z.stop - 1) = false := by decide +kernel
end 检32原嵌一
namespace 检33原嵌一
def z : Center Pr := ⟨0, 段36, 段13, 段12, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段36, 段13, 段12, 段104, 段104]
def d : Dir := .up
def k : Nat := 3
example : z.departureIndex? d xs = some k ↔ z.thirdAt d xs k = true := by decide +kernel
end 检33原嵌一
namespace 检34原嵌一
def z : Center Pr := ⟨0, 段134, 段5, 段54, [段121], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段134, 段5, 段54, 段121, 段88]
def k : Nat := 3
example : z.thirdBuyAt xs k = true ↔ z.departureIndex? .up xs = some k := by decide +kernel
end 检34原嵌一
namespace 检35原嵌一
def z : Center Pr := ⟨1, 段75, 段52, 段73, [段21], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段135, 段75, 段52, 段73, 段21, 段136]
def k : Nat := 4
example : z.thirdSellAt xs k = true ↔ z.departureIndex? .down xs = some k := by decide +kernel
end 检35原嵌一
namespace 检36原嵌一
def z : Center Pr := ⟨0, 段134, 段137, 段138, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段134, 段137, 段138, 段73, 段139]
example : z.destroyed xs = ([Dir.up, .down].any fun d => (List.range xs.length).any (z.thirdAt d xs)) := by decide +kernel
end 检36原嵌一
namespace 检37原嵌一
def z : Center Pr := ⟨0, 段73, 段140, 段141, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段88
example : ¬ (z.leavesUp s ∧ z.leavesDown s) := by decide +kernel
end 检37原嵌一
namespace 检38原嵌一
def z : Center Pr := ⟨0, 段23, 段142, 段143, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := 段52
def back : Seg Pr := 段73
example : ¬ (z.thirdBuyEvent leave back ∧ z.thirdSellEvent leave back) := by decide +kernel
end 检38原嵌一
namespace 检39原嵌一
def z : Center Pr := ⟨0, 段23, 段144, 段145, [], by decide +kernel, by decide +kernel⟩
def l₁ : Seg Pr := 段146
def l₂ : Seg Pr := 段147
def back : Seg Pr := 段3
example : ¬ (z.thirdBuyEvent l₁ back ∧ z.thirdSellEvent l₂ back) := by decide +kernel
end 检39原嵌一
namespace 检40原嵌一
def z : Center Pr := ⟨0, 段116, 段148, 段100, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段116, 段148, 段100, 段104, 段96]
def k : Nat := 3
example : ¬ (z.thirdShapeAt .up xs k = true ∧ z.thirdShapeAt .down xs k = true) := by decide +kernel
end 检40原嵌一
namespace 检41原嵌一
def z : Center Pr := ⟨0, 段149, 段150, 段80, [段54], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段149, 段150, 段80, 段54, 段96]
def k : Nat := 3
def k' : Nat := 0
example : ¬ (z.thirdAt .up xs k = true ∧ z.thirdAt .down xs k' = true) := by decide +kernel
end 检41原嵌一
namespace 检42原嵌一
def z : Center Pr := ⟨0, 段21, 段137, 段151, [段152], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段21, 段137, 段151, 段152, 段104]
def k : Nat := 3
def k' : Nat := 0
example : ¬ (z.thirdBuyAt xs k = true ∧ z.thirdSellAt xs k' = true) := by decide +kernel
end 检42原嵌一
namespace 检43原嵌一
def z : Center Pr := ⟨0, 段109, 段31, 段153, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段109, 段31, 段153, 段154, 段79]
example : ¬ ((z.departureIndex? .up xs).isSome = true ∧ (z.departureIndex? .down xs).isSome = true) := by decide +kernel
end 检43原嵌一
namespace 检44原嵌一
def z : Center Pr := ⟨0, 段155, 段68, 段156, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段103
example : ¬ z.extendsWith s ↔ z.leavesUp s ∨ z.leavesDown s := by decide +kernel
end 检44原嵌一
namespace 检45原嵌一
def z : Center Pr := ⟨0, 段18, 段142, 段157, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段103
example : (z.extendsWith s ∧ ¬ z.leavesUp s ∧ ¬ z.leavesDown s) ∨
    (¬ z.extendsWith s ∧ z.leavesUp s ∧ ¬ z.leavesDown s) ∨
    (¬ z.extendsWith s ∧ ¬ z.leavesUp s ∧ z.leavesDown s) := by decide +kernel
end 检45原嵌一
namespace 检46原嵌一
def z : Center Pr := ⟨0, 段50, 段158, 段159, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段44
example : s.range.hi = z.core.lo := by decide +kernel
example : z.extendsWith s := by decide +kernel
end 检46原嵌一
namespace 检47原嵌一
def z : Center Pr := ⟨0, 段9, 段126, 段160, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段6
example : s.range.lo = z.core.hi := by decide +kernel
example : z.extendsWith s := by decide +kernel
end 检47原嵌一
namespace 检48原嵌一
def z : Center Pr := ⟨0, 段9, 段161, 段162, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := 段163
def back : Seg Pr := 段12
example : z.thirdBuyEvent leave back := by decide +kernel
example : ¬ z.extendsWith back := by decide +kernel
end 检48原嵌一
namespace 检49原嵌一
def z : Center Pr := ⟨0, 段0, 段164, 段165, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := 段13
def back : Seg Pr := 段166
example : z.thirdSellEvent leave back := by decide +kernel
example : ¬ z.extendsWith back := by decide +kernel
end 检49原嵌一
namespace 检50原嵌一
def z : Center Pr := ⟨0, 段50, 段167, 段152, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := 段168
def back : Seg Pr := 段169
example : back.range.hi = z.core.lo := by decide +kernel
example : ¬ z.thirdSellEvent leave back := by decide +kernel
end 检50原嵌一
namespace 检51原嵌一
def z : Center Pr := ⟨0, 段9, 段145, 段170, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := 段25
def back : Seg Pr := 段171
example : back.range.lo = z.core.hi := by decide +kernel
example : ¬ z.thirdBuyEvent leave back := by decide +kernel
end 检51原嵌一
namespace 检52原嵌一
def z : Center Pr := ⟨3, 段26, 段172, 段173, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段163, 段174, 段156, 段26, 段172, 段173, 段73]
def i : Nat := 3
def j : Nat := 6
def s : Seg Pr := 段73
example : window? xs i j = some z := by decide +kernel
example : xs[j]? = some s := by decide +kernel
example : (window? xs i (j+1)).isSome = true ↔ z.extendsWith s := by decide +kernel
end 检52原嵌一
namespace 检52窗口嵌一
def z : Center Pr := ⟨0, 段89, 段175, 段176, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段170]
def i : Nat := 7
def j : Nat := 0
def s : Seg Pr := 段170
example : ¬ (window? xs i j = some z) := by decide +kernel
example : xs[j]? = some s := by decide +kernel
example : ¬ ((window? xs i (j+1)).isSome = true ↔ z.extendsWith s) := by decide +kernel
end 检52窗口嵌一
namespace 检53原嵌一
def z : Center Pr := ⟨3, 段23, 段177, 段40, [], by decide +kernel, by decide +kernel⟩
def z' : Center Pr := ⟨3, 段23, 段177, 段40, [段178], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段19, 段75, 段179, 段23, 段177, 段40, 段178]
def i : Nat := 3
def j : Nat := 6
example : window? xs i j = some z := by decide +kernel
example : window? xs i (j+1) = some z' := by decide +kernel
example : z'.core = z.core := by decide +kernel
end 检53原嵌一
namespace 检53原窗嵌一
def z : Center Pr := ⟨0, 段73, 段131, 段180, [], by decide +kernel, by decide +kernel⟩
def z' : Center Pr := ⟨4, 段181, 段182, 段183, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段183, 段184, 段123, 段27, 段181, 段182, 段183]
def i : Nat := 4
def j : Nat := 6
example : ¬ (window? xs i j = some z) := by decide +kernel
example : window? xs i (j+1) = some z' := by decide +kernel
example : ¬ (z'.core = z.core) := by decide +kernel
end 检53原窗嵌一
namespace 检53后窗嵌一
def z : Center Pr := ⟨4, 段52, 段94, 段13, [], by decide +kernel, by decide +kernel⟩
def z' : Center Pr := ⟨0, 段155, 段185, 段131, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段96, 段186, 段36, 段187, 段52, 段94, 段13]
def i : Nat := 4
def j : Nat := 7
example : window? xs i j = some z := by decide +kernel
example : ¬ (window? xs i (j+1) = some z') := by decide +kernel
example : ¬ (z'.core = z.core) := by decide +kernel
end 检53后窗嵌一
namespace 检54原嵌一
def z : Center Pr := ⟨3, 段155, 段165, 段188, [], by decide +kernel, by decide +kernel⟩
def z' : Center Pr := ⟨3, 段155, 段165, 段188, [段189], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段190, 段191, 段61, 段155, 段165, 段188, 段189]
def i : Nat := 3
def j : Nat := 6
def s : Seg Pr := 段189
example : window? xs i j = some z := by decide +kernel
example : xs[j]? = some s := by decide +kernel
example : window? xs i (j+1) = some z' := by decide +kernel
example : z'.cover = z.cover ++ [s] := by decide +kernel
end 检54原嵌一
namespace 检54原窗嵌一
def z : Center Pr := ⟨0, 段177, 段192, 段193, [段194, 段195, 段196, 段129], by decide +kernel, by decide +kernel⟩
def z' : Center Pr := ⟨2, 段130, 段27, 段197, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段188, 段150, 段130, 段27, 段197]
def i : Nat := 2
def j : Nat := 4
def s : Seg Pr := 段197
example : ¬ (window? xs i j = some z) := by decide +kernel
example : xs[j]? = some s := by decide +kernel
example : window? xs i (j+1) = some z' := by decide +kernel
example : ¬ (z'.cover = z.cover ++ [s]) := by decide +kernel
end 检54原窗嵌一
namespace 检54后窗嵌一
def z : Center Pr := ⟨1, 段14, 段198, 段85, [], by decide +kernel, by decide +kernel⟩
def z' : Center Pr := ⟨0, 段9, 段199, 段71, [段9, 段193], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段3, 段14, 段198, 段85, 段79]
def i : Nat := 1
def j : Nat := 4
def s : Seg Pr := 段79
example : window? xs i j = some z := by decide +kernel
example : xs[j]? = some s := by decide +kernel
example : ¬ (window? xs i (j+1) = some z') := by decide +kernel
example : ¬ (z'.cover = z.cover ++ [s]) := by decide +kernel
end 检54后窗嵌一
namespace 检55原嵌一
def z : Center Pr := ⟨3, 段9, 段150, 段200, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段95, 段89, 段201, 段9, 段150, 段200, 段85]
def i : Nat := 3
def j : Nat := 6
def s : Seg Pr := 段85
example : window? xs i j = some z := by decide +kernel
example : xs[j]? = some s := by decide +kernel
example : window? xs i (j+1) = none ↔ z.leavesUp s ∨ z.leavesDown s := by decide +kernel
end 检55原嵌一
namespace 检55窗口嵌一
def z : Center Pr := ⟨0, 段202, 段46, 段203, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段97]
def i : Nat := 7
def j : Nat := 0
def s : Seg Pr := 段97
example : ¬ (window? xs i j = some z) := by decide +kernel
example : xs[j]? = some s := by decide +kernel
example : ¬ (window? xs i (j+1) = none ↔ z.leavesUp s ∨ z.leavesDown s) := by decide +kernel
end 检55窗口嵌一
namespace 检56原嵌一
def z : Center Pr := ⟨1, 段116, 段204, 段80, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段175, 段116, 段204, 段80, 段120, 段205]
example : z.destroyed xs = true := by decide +kernel
example : (List.range xs.length).any (fun k => match xs[k+1]? with | none => false | some back => decide ((k+1 = z.stop ∨ k = z.stop) ∧ (z.leavesUp back ∨ z.leavesDown back))) = true := by decide +kernel
end 检56原嵌一
namespace 检57原嵌一
def xs : List (Seg Pr) := [段3, 段206, 段180]
def i : Nat := 0
example : CanSeedCenter xs i = true ↔ (window? xs i (i+3)).isSome = true := by decide +kernel
end 检57原嵌一
namespace 检58原嵌一
def z : Center Pr := ⟨0, 段3, 段8, 段28, [], by decide +kernel, by decide +kernel⟩
abbrev f := 嵌一
example : (centerMapEmb f z).zone = coreHullMapEmb f z.zone := by decide +kernel
end 检58原嵌一
namespace 检58原嵌二
def z : Center Pr := ⟨0, 段3, 段8, 段28, [], by decide +kernel, by decide +kernel⟩
abbrev f := 嵌二
example : (centerMapEmb f z).zone = coreHullMapEmb f z.zone := by decide +kernel
end 检58原嵌二
namespace 检59原嵌一
def z : Center Pr := ⟨0, 段116, 段207, 段208, [], by decide +kernel, by decide +kernel⟩
example : z.dual.zone = dualCoreHull z.zone := by decide +kernel
end 检59原嵌一
namespace 检60原嵌一
def z : Center Pr := ⟨0, 段9, 段30, 段170, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段89
abbrev f := 嵌一
example : (centerMapEmb f z).extendsWith (s.mapEmb f) ↔ z.extendsWith s := by decide +kernel
end 检60原嵌一
namespace 检60原嵌二
def z : Center Pr := ⟨0, 段9, 段30, 段170, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段89
abbrev f := 嵌二
example : (centerMapEmb f z).extendsWith (s.mapEmb f) ↔ z.extendsWith s := by decide +kernel
end 检60原嵌二
namespace 检61原嵌一
def z : Center Pr := ⟨0, 段26, 段57, 段10, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段138
abbrev f := 嵌一
example : (centerMapEmb f z).leavesUp (s.mapEmb f) ↔ z.leavesUp s := by decide +kernel
end 检61原嵌一
namespace 检61原嵌二
def z : Center Pr := ⟨0, 段26, 段57, 段10, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段138
abbrev f := 嵌二
example : (centerMapEmb f z).leavesUp (s.mapEmb f) ↔ z.leavesUp s := by decide +kernel
end 检61原嵌二
namespace 检62原嵌一
def z : Center Pr := ⟨0, 段155, 段84, 段159, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段206
abbrev f := 嵌一
example : (centerMapEmb f z).leavesDown (s.mapEmb f) ↔ z.leavesDown s := by decide +kernel
end 检62原嵌一
namespace 检62原嵌二
def z : Center Pr := ⟨0, 段155, 段84, 段159, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段206
abbrev f := 嵌二
example : (centerMapEmb f z).leavesDown (s.mapEmb f) ↔ z.leavesDown s := by decide +kernel
end 检62原嵌二
namespace 检63原嵌一
def z : Center Pr := ⟨0, 段130, 段105, 段209, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := 段128
def back : Seg Pr := 段210
abbrev f := 嵌一
example : (centerMapEmb f z).thirdBuyEvent (leave.mapEmb f) (back.mapEmb f) ↔
      z.thirdBuyEvent leave back := by decide +kernel
end 检63原嵌一
namespace 检63原嵌二
def z : Center Pr := ⟨0, 段130, 段105, 段209, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := 段128
def back : Seg Pr := 段210
abbrev f := 嵌二
example : (centerMapEmb f z).thirdBuyEvent (leave.mapEmb f) (back.mapEmb f) ↔
      z.thirdBuyEvent leave back := by decide +kernel
end 检63原嵌二
namespace 检64原嵌一
def z : Center Pr := ⟨0, 段211, 段17, 段212, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := 段22
def back : Seg Pr := 段159
abbrev f := 嵌一
example : (centerMapEmb f z).thirdSellEvent (leave.mapEmb f) (back.mapEmb f) ↔
      z.thirdSellEvent leave back := by decide +kernel
end 检64原嵌一
namespace 检64原嵌二
def z : Center Pr := ⟨0, 段211, 段17, 段212, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := 段22
def back : Seg Pr := 段159
abbrev f := 嵌二
example : (centerMapEmb f z).thirdSellEvent (leave.mapEmb f) (back.mapEmb f) ↔
      z.thirdSellEvent leave back := by decide +kernel
end 检64原嵌二
namespace 检65原嵌一
def z : Center Pr := ⟨0, 段213, 段13, 段41, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段213, 段13, 段41, 段3, 段108]
abbrev f := 嵌一
example : (centerMapEmb f z).destroyed (xs.map (Seg.mapEmb f)) = z.destroyed xs := by decide +kernel
end 检65原嵌一
namespace 检65原嵌二
def z : Center Pr := ⟨0, 段213, 段13, 段41, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段213, 段13, 段41, 段3, 段108]
abbrev f := 嵌二
example : (centerMapEmb f z).destroyed (xs.map (Seg.mapEmb f)) = z.destroyed xs := by decide +kernel
end 检65原嵌二
namespace 检66原嵌一
def z : Center Pr := ⟨0, 段134, 段183, 段13, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段214
example : z.dual.extendsWith (dualSeg s) ↔ z.extendsWith s := by decide +kernel
end 检66原嵌一
namespace 检67原嵌一
def z : Center Pr := ⟨0, 段26, 段29, 段215, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段216
example : z.dual.leavesUp (dualSeg s) ↔ z.leavesDown s := by decide +kernel
end 检67原嵌一
namespace 检68原嵌一
def z : Center Pr := ⟨0, 段15, 段217, 段8, [], by decide +kernel, by decide +kernel⟩
def s : Seg Pr := 段170
example : z.dual.leavesDown (dualSeg s) ↔ z.leavesUp s := by decide +kernel
end 检68原嵌一
namespace 检69原嵌一
def z : Center Pr := ⟨0, 段9, 段157, 段191, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := 段89
def back : Seg Pr := 段23
example : z.dual.thirdBuyEvent (dualSeg leave) (dualSeg back) ↔ z.thirdSellEvent leave back := by decide +kernel
end 检69原嵌一
namespace 检70原嵌一
def z : Center Pr := ⟨0, 段89, 段210, 段77, [], by decide +kernel, by decide +kernel⟩
def leave : Seg Pr := 段96
def back : Seg Pr := 段18
example : z.dual.thirdSellEvent (dualSeg leave) (dualSeg back) ↔ z.thirdBuyEvent leave back := by decide +kernel
end 检70原嵌一
namespace 检71原嵌一
def z : Center Pr := ⟨2, 段37, 段218, 段41, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段219, 段43, 段37, 段218, 段41, 段220, 段166]
def k : Nat := 0
example : z.dual.thirdBuyAt (xs.map dualSeg) k = z.thirdSellAt xs k := by decide +kernel
end 检71原嵌一
namespace 检72原嵌一
def z : Center Pr := ⟨0, 段55, 段221, 段23, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段55, 段221, 段23, 段3, 段3]
def k : Nat := 0
example : z.dual.thirdSellAt (xs.map dualSeg) k = z.thirdBuyAt xs k := by decide +kernel
end 检72原嵌一
namespace 检73原嵌一
def z : Center Pr := ⟨0, 段222, 段52, 段12, [], by decide +kernel, by decide +kernel⟩
def xs : List (Seg Pr) := [段222, 段52, 段12, 段79, 段88]
example : z.dual.destroyed (xs.map dualSeg) = z.destroyed xs := by decide +kernel
end 检73原嵌一
end 反序
end Recheck
