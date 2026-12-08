import Chan.Proofs.LevelTowerBasics
import ChanTest.LevelTowerWitnesses

open Chan.Defs.Level
open Chan.Proofs.LevelTowerBasics
open ChanTest.LevelTowerWitnesses

private def snapC : List Nat → LevelTower confirmationOmitted policy alternating9 :=
  fun _ => confirmationTower

-- 1. 核对 cutPresent 的定义体与 cuts 行下标绑定
example (k j : Nat) (h : List Nat) :
    cutPresent snapC k j h = ((snapC h).cuts[k]?).any (fun row => row.contains j) := rfl

-- 2. 核对 confirmationTower 的切点行表与已实现层 (levels.map Prod.fst ++ [top]) 的 k <-> k + 1 对应关系
example : confirmationTower.cuts = [[0, 3, 6, 9], [0, 9]] := by decide +kernel

private def stageRaws? : Option (List (List Nat)) :=
  confirmationTower.stages?.map fun (levels, top) =>
    (levels.map Prod.fst ++ [top]).map Stage.raw

example :
    stageRaws? = some [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 3, 6, 9], [0, 9]] := by
  decide +kernel

example :
    (stageRaws?.bind fun rs => rs[1]?) = confirmationTower.cuts[0]? := by
  decide +kernel

example :
    (stageRaws?.bind fun rs => rs[2]?) = confirmationTower.cuts[1]? := by
  decide +kernel

example :
    (stageRaws?.bind fun rs => rs[3]?) = confirmationTower.cuts[2]? := by
  decide +kernel

-- 3. 复跑第一轮评论的两条 decide +kernel 例子及补充边界
example : cutPresent snapC 0 1 [] = false := by decide +kernel
example : cutPresent snapC 0 3 [] = true := by decide +kernel
example : cutPresent snapC 1 3 [] = false := by decide +kernel
example : cutPresent snapC 1 9 [] = true := by decide +kernel
example : cutPresent snapC 0 9 [] = true := by decide +kernel
example : cutPresent snapC 2 0 [] = false := by decide +kernel

-- 4. 直接实例化 confirmed_present_cut_descends 核对签名（lo、hi 均为切点行下标，结论落在 lo）
example :
    cutPresent snapC 0 9 [] = true ∧
      Chan.Defs.Path.Confirmed (cutPresent snapC 0 9) [] :=
  confirmed_present_cut_descends snapC (lo := 0) (hi := 1) (j := 9) (Nat.zero_le 1) []
    (by decide +kernel) (fun _ => rfl)

-- 5. 核对同文件 realized_stage_alternates_iff_odd_nonlast 与 realized_stage_seam 的类型中层号 k + 1 与 cuts[k]? 的对应
#check @realized_stage_alternates_iff_odd_nonlast
#check @realized_stage_seam
#check @confirmed_present_cut_descends
#check @cutPresent
