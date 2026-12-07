module
public import FiniteBase
@[expose] public section
namespace FM12
open Chan.Defs.Order Chan.Defs.Path
def q1_0 : Quantizer (Fin 1) (Fin 1) := mkQ (fun i => match i.val with  | _ => 0) (by decide)
def q1 : List (Quantizer (Fin 1) (Fin 1)) := [q1_0]
def f1_0 : OrderEmb (Fin 1) (Fin 2) := ⟨(fun i => match i.val with  | _ => 0), by decide⟩
def f1_1 : OrderEmb (Fin 1) (Fin 2) := ⟨(fun i => match i.val with  | _ => 1), by decide⟩
def f1 : List (OrderEmb (Fin 1) (Fin 2)) := [f1_0, f1_1]
def q2_0 : Quantizer (Fin 2) (Fin 2) := mkQ (fun i => match i.val with | 0 => 0 | _ => 0) (by decide)
def q2_1 : Quantizer (Fin 2) (Fin 2) := mkQ (fun i => match i.val with | 0 => 0 | _ => 1) (by decide)
def q2_2 : Quantizer (Fin 2) (Fin 2) := mkQ (fun i => match i.val with | 0 => 1 | _ => 1) (by decide)
def q2 : List (Quantizer (Fin 2) (Fin 2)) := [q2_0, q2_1, q2_2]
def f2_0 : OrderEmb (Fin 2) (Fin 3) := ⟨(fun i => match i.val with | 0 => 0 | _ => 1), by decide⟩
def f2_1 : OrderEmb (Fin 2) (Fin 3) := ⟨(fun i => match i.val with | 0 => 0 | _ => 2), by decide⟩
def f2_2 : OrderEmb (Fin 2) (Fin 3) := ⟨(fun i => match i.val with | 0 => 1 | _ => 2), by decide⟩
def f2 : List (OrderEmb (Fin 2) (Fin 3)) := [f2_0, f2_1, f2_2]
def q3_0 : Quantizer (Fin 3) (Fin 3) := mkQ (fun i => match i.val with | 0 => 0 | 1 => 0 | _ => 0) (by decide)
def q3_1 : Quantizer (Fin 3) (Fin 3) := mkQ (fun i => match i.val with | 0 => 0 | 1 => 0 | _ => 1) (by decide)
def q3_2 : Quantizer (Fin 3) (Fin 3) := mkQ (fun i => match i.val with | 0 => 0 | 1 => 0 | _ => 2) (by decide)
def q3_3 : Quantizer (Fin 3) (Fin 3) := mkQ (fun i => match i.val with | 0 => 0 | 1 => 1 | _ => 1) (by decide)
def q3_4 : Quantizer (Fin 3) (Fin 3) := mkQ (fun i => match i.val with | 0 => 0 | 1 => 1 | _ => 2) (by decide)
def q3_5 : Quantizer (Fin 3) (Fin 3) := mkQ (fun i => match i.val with | 0 => 0 | 1 => 2 | _ => 2) (by decide)
def q3_6 : Quantizer (Fin 3) (Fin 3) := mkQ (fun i => match i.val with | 0 => 1 | 1 => 1 | _ => 1) (by decide)
def q3_7 : Quantizer (Fin 3) (Fin 3) := mkQ (fun i => match i.val with | 0 => 1 | 1 => 1 | _ => 2) (by decide)
def q3_8 : Quantizer (Fin 3) (Fin 3) := mkQ (fun i => match i.val with | 0 => 1 | 1 => 2 | _ => 2) (by decide)
def q3_9 : Quantizer (Fin 3) (Fin 3) := mkQ (fun i => match i.val with | 0 => 2 | 1 => 2 | _ => 2) (by decide)
def q3 : List (Quantizer (Fin 3) (Fin 3)) := [q3_0, q3_1, q3_2, q3_3, q3_4, q3_5, q3_6, q3_7, q3_8, q3_9]
def f3_0 : OrderEmb (Fin 3) (Fin 4) := ⟨(fun i => match i.val with | 0 => 0 | 1 => 1 | _ => 2), by decide⟩
def f3_1 : OrderEmb (Fin 3) (Fin 4) := ⟨(fun i => match i.val with | 0 => 0 | 1 => 1 | _ => 3), by decide⟩
def f3_2 : OrderEmb (Fin 3) (Fin 4) := ⟨(fun i => match i.val with | 0 => 0 | 1 => 2 | _ => 3), by decide⟩
def f3_3 : OrderEmb (Fin 3) (Fin 4) := ⟨(fun i => match i.val with | 0 => 1 | 1 => 2 | _ => 3), by decide⟩
def f3 : List (OrderEmb (Fin 3) (Fin 4)) := [f3_0, f3_1, f3_2, f3_3]
def q4_0 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | _ => 0) (by decide)
def q4_1 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | _ => 1) (by decide)
def q4_2 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | _ => 2) (by decide)
def q4_3 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | _ => 3) (by decide)
def q4_4 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 1 | _ => 1) (by decide)
def q4_5 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 1 | _ => 2) (by decide)
def q4_6 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 1 | _ => 3) (by decide)
def q4_7 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 2 | _ => 2) (by decide)
def q4_8 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 2 | _ => 3) (by decide)
def q4_9 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 3 | _ => 3) (by decide)
def q4_10 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 1 | _ => 1) (by decide)
def q4_11 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 1 | _ => 2) (by decide)
def q4_12 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 1 | _ => 3) (by decide)
def q4_13 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 2) (by decide)
def q4_14 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3) (by decide)
def q4_15 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 3) (by decide)
def q4_16 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 2 | _ => 2) (by decide)
def q4_17 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 2 | _ => 3) (by decide)
def q4_18 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 3) (by decide)
def q4_19 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 3 | _ => 3) (by decide)
def q4_20 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 1 | 1 => 1 | 2 => 1 | _ => 1) (by decide)
def q4_21 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 1 | 1 => 1 | 2 => 1 | _ => 2) (by decide)
def q4_22 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 1 | 1 => 1 | 2 => 1 | _ => 3) (by decide)
def q4_23 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 1 | 1 => 1 | 2 => 2 | _ => 2) (by decide)
def q4_24 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 1 | 1 => 1 | 2 => 2 | _ => 3) (by decide)
def q4_25 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 1 | 1 => 1 | 2 => 3 | _ => 3) (by decide)
def q4_26 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 2 | _ => 2) (by decide)
def q4_27 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 2 | _ => 3) (by decide)
def q4_28 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 3) (by decide)
def q4_29 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 1 | 1 => 3 | 2 => 3 | _ => 3) (by decide)
def q4_30 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 2 | 1 => 2 | 2 => 2 | _ => 2) (by decide)
def q4_31 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 2 | 1 => 2 | 2 => 2 | _ => 3) (by decide)
def q4_32 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 2 | 1 => 2 | 2 => 3 | _ => 3) (by decide)
def q4_33 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 2 | 1 => 3 | 2 => 3 | _ => 3) (by decide)
def q4_34 : Quantizer (Fin 4) (Fin 4) := mkQ (fun i => match i.val with | 0 => 3 | 1 => 3 | 2 => 3 | _ => 3) (by decide)
def q4 : List (Quantizer (Fin 4) (Fin 4)) := [q4_0, q4_1, q4_2, q4_3, q4_4, q4_5, q4_6, q4_7, q4_8, q4_9, q4_10, q4_11, q4_12, q4_13, q4_14, q4_15, q4_16, q4_17, q4_18, q4_19, q4_20, q4_21, q4_22, q4_23, q4_24, q4_25, q4_26, q4_27, q4_28, q4_29, q4_30, q4_31, q4_32, q4_33, q4_34]
def f4_0 : OrderEmb (Fin 4) (Fin 5) := ⟨(fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3), by decide⟩
def f4_1 : OrderEmb (Fin 4) (Fin 5) := ⟨(fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 4), by decide⟩
def f4_2 : OrderEmb (Fin 4) (Fin 5) := ⟨(fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 4), by decide⟩
def f4_3 : OrderEmb (Fin 4) (Fin 5) := ⟨(fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 4), by decide⟩
def f4_4 : OrderEmb (Fin 4) (Fin 5) := ⟨(fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 4), by decide⟩
def f4 : List (OrderEmb (Fin 4) (Fin 5)) := [f4_0, f4_1, f4_2, f4_3, f4_4]
end FM12
