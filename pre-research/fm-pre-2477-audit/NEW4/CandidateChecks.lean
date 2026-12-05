import ChanExplore.NoCapUpperWitnesses
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.Fm10bExpandBranch ChanExplore.NoCapUpper
namespace Independent2477
example : (level1Of tower_SL0_b1_exp).map (fun ys => evalAllCandidatesOffline ys 0) =
  some [some (3,3,true,true), some (3,3,true,true), some (3,3,true,true), none, some (3,3,true,true), some (3,3,true,true), some (3,3,true,true), none] := by rfl
example : (level1Of tower_SL0_b1_exp).map (fun ys => evalAllCandidatesOnline ys 0) =
  some [some (7,3,3,true,true), some (6,3,3,true,true), some (6,3,3,true,true), none, some (7,3,3,true,true), some (7,3,3,true,true), some (6,3,3,true,true), none] := by rfl
example : (level1Of tower_SL0_b2_b3_exp).map (fun ys => evalAllCandidatesOnline ys 0) =
  some [some (7,3,4,true,true), some (7,3,4,true,true), some (7,3,4,true,true), none, some (7,3,4,true,true), none, some (7,4,4,true,true), none] := by rfl
example : (level1Of tower_SL0_b2_some).map (fun ys => evalAllCandidatesOffline ys 0) =
  some [some (3,4,true,true), some (3,4,true,true), some (3,4,true,true), some (4,4,false,false), some (4,4,false,false), some (4,4,false,false), some (4,4,true,false), some (4,4,true,false)] := by rfl
example : (level1Of tower_NC_b1_strict_exp).map (fun ys => evalAllCandidatesOnline ys 0) =
  some [some (9,3,3,true,true), some (6,3,3,true,true), some (6,3,3,true,true), none, some (9,3,3,true,true), none, some (6,3,3,true,true), none] := by rfl
example : (level1Of tower_NC_b2_some).map (fun ys => evalAllCandidatesOffline ys 0) =
  some [some (3,4,true,true), some (3,4,true,true), some (3,4,true,true), some (4,4,false,false), some (4,4,false,false), some (4,4,false,false), some (4,4,true,false), some (4,4,true,false)] := by rfl
example : (level1Of tower_NC_b1_strict_third).map (fun ys => evalAllCandidatesOffline ys 0) =
  some [some (3,3,true,false), some (3,3,true,false), some (3,3,true,false), some (3,3,true,false), some (3,3,true,false), some (3,3,false,false), some (3,3,true,false), some (3,3,true,false)] := by rfl
example : (level1Of tower_NC_b3_third).map (fun ys => evalAllCandidatesOffline ys 0) =
  some [some (3,4,true,false), some (3,4,true,false), some (3,4,true,false), some (3,4,true,false), some (3,4,true,false), some (3,4,false,false), some (3,4,false,false), some (3,4,false,false)] := by rfl
example : (level1Of tower_C9_b1_strict_exp).map (fun ys => evalAllCandidatesOnline ys 1) =
  some [some (10,4,4,true,true), none, none, none, some (10,4,4,true,true), some (10,4,4,true,true), none, none] := by rfl
example : (level1Of tower_C9_b3_exp).map (fun ys => evalAllCandidatesOnline ys 0) =
  some [some (7,3,4,true,true), some (7,3,4,true,true), some (7,3,4,true,true), none, some (7,3,4,true,true), none, some (7,4,4,true,true), none] := by rfl
example : (level1Of tower_C9_b2_some).map (fun ys => evalAllCandidatesOffline ys 0) =
  some [some (3,4,true,true), some (3,4,true,true), some (3,4,true,true), some (4,4,false,false), some (4,4,false,false), some (4,4,false,false), some (4,4,true,false), some (4,4,true,false)] := by rfl
example : (level1Of tower_C9_b1_strict_third).map (fun ys => evalAllCandidatesOffline ys 0) =
  some [some (3,3,true,false), some (3,3,true,false), some (3,3,true,false), some (3,3,true,false), some (3,3,true,false), some (3,3,false,false), some (3,3,true,false), some (3,3,true,false)] := by rfl
example : (level1Of tower_C9_b3_third).map (fun ys => evalAllCandidatesOffline ys 0) =
  some [some (3,4,true,false), some (3,4,true,false), some (3,4,true,false), some (3,4,true,false), some (3,4,true,false), some (3,4,false,false), some (3,4,false,false), some (3,4,false,false)] := by rfl

-- 返回布尔次序：C13 命中扩展，现行 k+1 没有同侧后枢。
example : (level1Of tower_SL0_b2_b3_exp).any (fun ys =>
  (candC13StopSameSide ys 0 false).any (fun h =>
    h.branch == .viaExpand && h.k == 4 && h.z.stop == 4 &&
    !hasSameSideExpansionAfter ys h.z h.side h.k && hasExpFrom true ys h.z h.side h.z.stop)) = true := by decide +kernel
-- C9 严版见证的首次后核为什么变了
example : (level1Of tower_C9_b1_strict_exp).any (fun ys =>
  (scanHitB? ys 1 false).any (fun h => h.k == 4 && h.z.stop == 4 &&
    firstSeedFrom ys 4 == some 4 && firstSeedFrom ys 5 == some 7 &&
    !hasExpFrom false ys h.z h.side 4 && hasExpFrom false ys h.z h.side 5)) = true := by decide +kernel
end Independent2477
