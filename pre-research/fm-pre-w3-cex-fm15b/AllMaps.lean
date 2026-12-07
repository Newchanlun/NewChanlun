import AuditBase
open Chan.Defs.Path
namespace FM
def emb_1_1_0 : OrderEmb (Fin 1) (Fin 1) := ⟨fun i => 0, by decide⟩
def fs11 := [emb_1_1_0]
def emb_1_2_0 : OrderEmb (Fin 1) (Fin 2) := ⟨fun i => 0, by decide⟩
def emb_1_2_1 : OrderEmb (Fin 1) (Fin 2) := ⟨fun i => 1, by decide⟩
def fs12 := [emb_1_2_0, emb_1_2_1]
def emb_1_3_0 : OrderEmb (Fin 1) (Fin 3) := ⟨fun i => 0, by decide⟩
def emb_1_3_1 : OrderEmb (Fin 1) (Fin 3) := ⟨fun i => 1, by decide⟩
def emb_1_3_2 : OrderEmb (Fin 1) (Fin 3) := ⟨fun i => 2, by decide⟩
def fs13 := [emb_1_3_0, emb_1_3_1, emb_1_3_2]
def emb_1_4_0 : OrderEmb (Fin 1) (Fin 4) := ⟨fun i => 0, by decide⟩
def emb_1_4_1 : OrderEmb (Fin 1) (Fin 4) := ⟨fun i => 1, by decide⟩
def emb_1_4_2 : OrderEmb (Fin 1) (Fin 4) := ⟨fun i => 2, by decide⟩
def emb_1_4_3 : OrderEmb (Fin 1) (Fin 4) := ⟨fun i => 3, by decide⟩
def fs14 := [emb_1_4_0, emb_1_4_1, emb_1_4_2, emb_1_4_3]
def emb_2_2_0 : OrderEmb (Fin 2) (Fin 2) := ⟨fun i => if i.val = 0 then 0 else 1, by decide⟩
def fs22 := [emb_2_2_0]
def emb_2_3_0 : OrderEmb (Fin 2) (Fin 3) := ⟨fun i => if i.val = 0 then 0 else 1, by decide⟩
def emb_2_3_1 : OrderEmb (Fin 2) (Fin 3) := ⟨fun i => if i.val = 0 then 0 else 2, by decide⟩
def emb_2_3_2 : OrderEmb (Fin 2) (Fin 3) := ⟨fun i => if i.val = 0 then 1 else 2, by decide⟩
def fs23 := [emb_2_3_0, emb_2_3_1, emb_2_3_2]
def emb_2_4_0 : OrderEmb (Fin 2) (Fin 4) := ⟨fun i => if i.val = 0 then 0 else 1, by decide⟩
def emb_2_4_1 : OrderEmb (Fin 2) (Fin 4) := ⟨fun i => if i.val = 0 then 0 else 2, by decide⟩
def emb_2_4_2 : OrderEmb (Fin 2) (Fin 4) := ⟨fun i => if i.val = 0 then 0 else 3, by decide⟩
def emb_2_4_3 : OrderEmb (Fin 2) (Fin 4) := ⟨fun i => if i.val = 0 then 1 else 2, by decide⟩
def emb_2_4_4 : OrderEmb (Fin 2) (Fin 4) := ⟨fun i => if i.val = 0 then 1 else 3, by decide⟩
def emb_2_4_5 : OrderEmb (Fin 2) (Fin 4) := ⟨fun i => if i.val = 0 then 2 else 3, by decide⟩
def fs24 := [emb_2_4_0, emb_2_4_1, emb_2_4_2, emb_2_4_3, emb_2_4_4, emb_2_4_5]
def emb_3_3_0 : OrderEmb (Fin 3) (Fin 3) := ⟨fun i => if i.val = 0 then 0 else if i.val = 1 then 1 else 2, by decide⟩
def fs33 := [emb_3_3_0]
def emb_3_4_0 : OrderEmb (Fin 3) (Fin 4) := ⟨fun i => if i.val = 0 then 0 else if i.val = 1 then 1 else 2, by decide⟩
def emb_3_4_1 : OrderEmb (Fin 3) (Fin 4) := ⟨fun i => if i.val = 0 then 0 else if i.val = 1 then 1 else 3, by decide⟩
def emb_3_4_2 : OrderEmb (Fin 3) (Fin 4) := ⟨fun i => if i.val = 0 then 0 else if i.val = 1 then 2 else 3, by decide⟩
def emb_3_4_3 : OrderEmb (Fin 3) (Fin 4) := ⟨fun i => if i.val = 0 then 1 else if i.val = 1 then 2 else 3, by decide⟩
def fs34 := [emb_3_4_0, emb_3_4_1, emb_3_4_2, emb_3_4_3]
def emb_4_4_0 : OrderEmb (Fin 4) (Fin 4) := ⟨fun i => if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 2 else 3, by decide⟩
def fs44 := [emb_4_4_0]
end FM
