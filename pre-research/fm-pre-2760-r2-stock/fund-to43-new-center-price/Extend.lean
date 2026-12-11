import Policies
namespace NewExit
open Policies TO43
def fork : Nat := 1938
def common : H := tape.take fork
/-- 从最后共价 25240 每拍降 240，共 51 拍；第 26 步恰是 19000，末步 13000。
随后是独立给定的短原始报价，不携带枢、许可或成交标签。 -/
def down : List Int := (List.range 51).map (fun j => 25240-240*((j+1:Nat):Int))
def rebound : List Int :=
  [13252,13630,14008,14260,14134,13945,13756,13630,13798,14050,14302,14470,14386,
   14260,14134,14050,14218,14470,14722,14890,14806,14680,14554,14470,14596,14785,14974,
   15100,14920,14650,14380,14200,14290,14425,14560,14650,14530,14350,14170,14050,
   14110,14200,14290,14350,14230,14050,13870]
def suffix : H := (down++rebound).map pt
def lower : H := common ++ suffix
end NewExit
