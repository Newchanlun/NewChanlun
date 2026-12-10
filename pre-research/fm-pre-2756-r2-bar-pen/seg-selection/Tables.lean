import Witness
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt Chan.Exec
namespace R2.Binary.Minimal
def δ (q:Fin 37) (x:Fin 3):Fin 37:=
 match q.val with
 | 0=>if x=0 then 1 else if x=1 then 2 else 3
 | 1=>if x=0 then 1 else if x=1 then 4 else 3
 | 2=>if x=0 then 5 else if x=1 then 2 else 2
 | 3=>if x=0 then 3 else if x=1 then 2 else 3
 | 4=>if x=0 then 6 else if x=1 then 4 else 4
 | 5=>if x=0 then 5 else if x=1 then 7 else 5
 | 6=>if x=0 then 6 else if x=1 then 8 else 6
 | 7=>if x=0 then 9 else if x=1 then 7 else 7
 | 8=>if x=0 then 10 else if x=1 then 8 else 8
 | 9=>if x=0 then 9 else if x=1 then 11 else 9
 | 10=>if x=0 then 10 else if x=1 then 12 else 10
 | 11=>if x=0 then 13 else if x=1 then 11 else 11
 | 12=>if x=0 then 14 else if x=1 then 12 else 12
 | 13=>if x=0 then 13 else if x=1 then 15 else 13
 | 14=>if x=0 then 14 else if x=1 then 16 else 14
 | 15=>if x=0 then 17 else if x=1 then 15 else 15
 | 16=>if x=0 then 18 else if x=1 then 16 else 16
 | 17=>if x=0 then 17 else if x=1 then 19 else 17
 | 18=>if x=0 then 18 else if x=1 then 20 else 18
 | 19=>if x=0 then 21 else if x=1 then 19 else 19
 | 20=>if x=0 then 22 else if x=1 then 20 else 20
 | 21=>if x=0 then 21 else if x=1 then 23 else 21
 | 22=>if x=0 then 22 else if x=1 then 24 else 22
 | 23=>if x=0 then 25 else if x=1 then 23 else 23
 | 24=>if x=0 then 26 else if x=1 then 24 else 24
 | 25=>if x=0 then 25 else if x=1 then 27 else 25
 | 26=>if x=0 then 26 else if x=1 then 28 else 26
 | 27=>if x=0 then 29 else if x=1 then 27 else 27
 | 28=>if x=0 then 30 else if x=1 then 28 else 28
 | 29=>if x=0 then 29 else if x=1 then 31 else 29
 | 30=>if x=0 then 30 else if x=1 then 32 else 30
 | 31=>if x=0 then 33 else if x=1 then 31 else 31
 | 32=>if x=0 then 34 else if x=1 then 32 else 32
 | 33=>if x=0 then 33 else if x=1 then 35 else 33
 | 34=>if x=0 then 34 else if x=1 then 36 else 34
 | 35=>if x=0 then 36 else if x=1 then 35 else 35
 | _=>36
def code (q:Fin 37):Nat:=
 match q.val with
 | 0=>68719476734
 | 1=>68719476732
 | 2=>68719476730
 | 3=>68719476735
 | 4=>68719476712
 | 5=>68719476720
 | 6=>68719476672
 | 7=>68719476640
 | 8=>68719476352
 | 9=>68719476480
 | 10=>68719475712
 | 11=>68719475200
 | 12=>68719470592
 | 13=>68719472640
 | 14=>68719460352
 | 15=>68719452160
 | 16=>68719378432
 | 17=>68719411200
 | 18=>68719214592
 | 19=>68719083520
 | 20=>68717903872
 | 21=>68718428160
 | 22=>68715282432
 | 23=>68713185280
 | 24=>68694310912
 | 25=>68702699520
 | 26=>68652367872
 | 27=>68618813440
 | 28=>68316823552
 | 29=>68451041280
 | 30=>67645734912
 | 31=>67108864000
 | 32=>62277025792
 | 33=>64424509440
 | 34=>51539607552
 | 35=>42949672960
 | _=>0
end R2.Binary.Minimal
