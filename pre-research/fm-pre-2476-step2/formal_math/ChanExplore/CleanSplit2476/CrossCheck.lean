import ChanExplore.CleanSplit2476.Witnesses

/-!
# 票 #2476 第二步：D 项 C++ 计数程序与 Lean 内核全量抽样及真实行情对拍

本文件由 `scripts/gen_crosscheck.py` 由 `samples_2476_step2.txt`、`logs/btc-segs.txt` 与 `logs/market.log` 生成，
在纯 Lean 内核（零 `sorry`、零 `native_decide`、零新增公理）下核验：
1. 全部 60 条分层随机抽样（覆盖非洁净九段保持、与 `regroup` 分歧、与 `drop` 分歧、深度 2、
   第 1 层不交替、洁净三分与普通样本）在四个规则上的规范塔切点、塔深、L1 成核、L1 交替与 L0 偶数块标记
   均与 C++ 计数程序输出逐位完全一致；
2. 真实行情 BTC-1M（固定基线 `405fb24662acd41e689149b9f3dd318ab6b2e6e9`）14 条连续交替共端 Zigzag 子链
   与完整 126 段确认线段列在四个规则上的规范塔切点与 C++ 输出逐位完全一致。
-/

namespace ChanExplore.CleanSplit2476.CrossCheck

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path
open ChanExplore.CleanSplit2476

def checkL1Seed (base : AltSeq Nat) (rows : List (List Nat)) : Bool :=
  match rows with
  | [] => false
  | row0 :: _ =>
    match (Stage.bottom base).ascend .firstSegment row0 with
    | none => false
    | some (_, up) => (firstSeedFrom up.items 0).isSome

def checkL1Alt (base : AltSeq Nat) (rows : List (List Nat)) : Bool :=
  match rows with
  | [] => true
  | row0 :: _ =>
    match (Stage.bottom base).ascend .firstSegment row0 with
    | none => false
    | some (_, up) => decide (up.items.IsChain (fun a b => a.dir ≠ b.dir))

def checkL0HasEven (rows : List (List Nat)) : Bool :=
  match rows with
  | [] => false
  | row0 :: _ => (row0.zip row0.tail).any (fun p => decide ((p.2 - p.1) % 2 = 0))

def checkTowerMatch (r : BlockRule.{0}) (base : AltSeq Nat)
    (rows : List (List Nat)) (expDepth : Nat)
    (expL1Seed expL1Alt expL0Even : Bool) : Bool :=
  let hrows := rows.all (fun row => decide (2 ≤ row.length) &&
    decide (row.IsChain (· < ·)) &&
    row.all (fun x => decide (x ≤ base.items.length)) &&
    decide (row.head? = some 0))
  let hnest := (rows.zip rows.tail).all (fun p => p.2.all (fun j => p.1.contains j))
  let hreal := (realize .firstSegment (Stage.bottom base) rows).isSome
  if h : hrows = true ∧ hnest = true ∧ hreal = true then
    let t := mkTowerOfCuts r .firstSegment base rows h.1 h.2.1 h.2.2
    ValidDecomp t && IsLocalCanonical t &&
      (rows.length == expDepth) &&
      (checkL1Seed base rows == expL1Seed) &&
      (checkL1Alt base rows == expL1Alt) &&
      (checkL0HasEven rows == expL0Even)
  else false

def checkAllFourOnPrices (ps : List Nat)
    (e0 e1 e2 e3 : List (List Nat) × Nat × Bool × Bool × Bool) : Bool :=
  let segs := segsOfPrices ps
  if halt : segs.IsChain (fun a b => a.dir ≠ b.dir) then
    let base : AltSeq Nat := ⟨segs, halt⟩
    checkTowerMatch (carryNineRule CarryNineParams.default) base e0.1 e0.2.1 e0.2.2.1 e0.2.2.2.1 e0.2.2.2.2 &&
    checkTowerMatch cleanSplitRule base e1.1 e1.2.1 e1.2.2.1 e1.2.2.2.1 e1.2.2.2.2 &&
    checkTowerMatch regroupRule base e2.1 e2.2.1 e2.2.2.1 e2.2.2.2.1 e2.2.2.2.2 &&
    checkTowerMatch dropRule base e3.1 e3.2.1 e3.2.2.1 e3.2.2.2.1 e3.2.2.2.2
  else false

def checkCutsOnlyOnBase (base : AltSeq Nat)
    (c0 c1 c2 c3 : List (List Nat)) : Bool :=
  let chk (r : BlockRule.{0}) (rows : List (List Nat)) : Bool :=
    let hrows := rows.all (fun row => decide (2 ≤ row.length) &&
      decide (row.IsChain (· < ·)) &&
      row.all (fun x => decide (x ≤ base.items.length)) &&
      decide (row.head? = some 0))
    let hnest := (rows.zip rows.tail).all (fun p => p.2.all (fun j => p.1.contains j))
    let hreal := (realize .firstSegment (Stage.bottom base) rows).isSome
    if h : hrows = true ∧ hnest = true ∧ hreal = true then
      let t := mkTowerOfCuts r .firstSegment base rows h.1 h.2.1 h.2.2
      ValidDecomp t && IsLocalCanonical t
    else false
  chk (carryNineRule CarryNineParams.default) c0 &&
  chk cleanSplitRule c1 &&
  chk regroupRule c2 &&
  chk dropRule c3

theorem crosscheck_samples_1_10 :
    checkAllFourOnPrices [1, 0, 4, 2, 5, 4, 5, 3, 5, 0]
      ([], 0, false, true, false)
      ([], 0, false, true, false)
      ([], 0, false, true, false)
      ([], 0, false, true, false) = true ∧
    checkAllFourOnPrices [5, 10, 5, 8, 5, 9, 5, 7, 6, 9, 2]
      ([[0, 9]], 1, false, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [2, 1, 5, 3, 5, 1, 2, 1, 2, 1, 2, 1]
      ([[0, 8]], 1, false, true, true)
      ([[0, 8]], 1, false, true, true)
      ([[0, 8]], 1, false, true, true)
      ([[0, 8]], 1, false, true, true) = true ∧
    checkAllFourOnPrices [6, 2, 5, 1, 6, 4, 5, 0, 6, 5, 9, 7, 8]
      ([[0, 9]], 1, false, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [2, 1, 3, 0, 2, 0, 2, 1, 3, 0, 2, 1, 3, 0]
      ([[0, 9]], 1, false, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [2, 3, 1, 2, 1, 5, 3, 7, 2, 8, 6, 8, 5, 6, 0]
      ([[0, 8]], 1, false, true, true)
      ([[0, 8]], 1, false, true, true)
      ([[0, 8]], 1, false, true, true)
      ([[0, 8]], 1, false, true, true) = true ∧
    checkAllFourOnPrices [4, 5, 0, 1, 0, 2, 1, 4, 0, 1, 0, 3, 0, 1, 0, 1]
      ([[0, 10]], 1, false, true, true)
      ([[0, 4, 7, 10]], 1, true, false, true)
      ([[0, 4, 7, 10]], 1, true, false, true)
      ([[0, 4, 7, 10]], 1, true, false, true) = true ∧
    checkAllFourOnPrices [0, 5, 0, 3, 1, 9, 3, 7, 0, 4, 1, 6, 2, 5, 4, 5, 2]
      ([[0, 9]], 1, false, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [4, 2, 5, 2, 4, 2, 3, 0, 3, 0, 4, 0, 5, 2, 5, 4, 5, 1]
      ([[0, 9]], 1, false, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [8, 5, 9, 8, 9, 7, 8, 0, 2, 1, 9, 3, 8, 6, 7, 2, 10, 5, 7, 3, 10]
      ([[0, 10, 19]], 1, false, false, true)
      ([[0, 10, 13, 16, 19]], 1, true, false, true)
      ([[0, 10, 13, 16, 19]], 1, true, false, true)
      ([[0, 10, 13, 16, 19]], 1, true, false, true) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem crosscheck_samples_11_20 :
    checkAllFourOnPrices [3, 5, 1, 2, 1, 4, 1, 4, 0, 2, 0, 4, 3, 4, 2, 4, 2, 3, 0, 1, 0, 3]
      ([[0, 10, 21]], 1, false, false, true)
      ([[0, 4, 7, 10, 21]], 1, true, false, true)
      ([[0, 4, 7, 10, 21]], 1, true, false, true)
      ([[0, 4, 7, 10, 21]], 1, true, false, true) = true ∧
    checkAllFourOnPrices [6, 10, 2, 5, 0, 8, 6, 8, 1, 6, 5, 10, 1, 7, 2, 6, 1, 7, 1, 9, 1, 8, 7, 10, 6]
      ([[0, 8, 17]], 1, false, false, true)
      ([[0, 8, 11, 14, 17]], 1, true, false, true)
      ([[0, 8, 11, 14, 17]], 1, true, false, true)
      ([[0, 8, 11, 14, 17]], 1, true, false, true) = true ∧
    checkAllFourOnPrices [4, 5, 1, 2, 1, 3, 0, 2, 1, 4, 0, 3, 1, 4, 2, 4, 3, 5, 3, 5, 2, 5, 2, 5, 2, 4]
      ([[0, 10, 19]], 1, false, false, true)
      ([[0, 4, 7, 10, 13, 16, 19]], 1, true, false, true)
      ([[0, 4, 7, 10, 13, 16, 19]], 1, true, false, true)
      ([[0, 4, 7, 10, 13, 16, 19]], 1, true, false, true) = true ∧
    checkAllFourOnPrices [9, 4, 10, 3, 4, 2, 9, 2, 10, 9, 10, 2, 8, 0, 4, 2, 5, 3, 5, 4, 7, 2, 4, 3, 9, 1, 6]
      ([[0, 9, 19]], 1, false, true, true)
      ([[0, 3, 6, 9, 13, 16, 19]], 1, true, false, true)
      ([[0, 3, 6, 9, 13, 16, 19]], 1, true, false, true)
      ([[0, 3, 6, 9, 13, 16, 19]], 1, true, false, true) = true ∧
    checkAllFourOnPrices [0, 5, 3, 4, 3, 4, 1, 5, 0, 3, 1, 5, 0, 2, 0, 2, 0, 4, 3, 5, 1, 3]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 3, 6, 9, 18]], 1, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 20]], 1, true, true, false)
      ([[0, 3, 6, 9, 12, 15]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [2, 3, 2, 3, 2, 5, 3, 5, 0, 2, 0, 4, 3, 4, 0, 3, 2, 5, 0, 2, 0, 2, 0, 1, 0, 4]
      ([[0, 9, 21]], 1, false, true, true)
      ([[0, 9, 21]], 1, false, true, true)
      ([[0, 3, 6, 11, 21]], 1, true, true, true)
      ([[0, 3, 6, 21]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [4, 5, 3, 5, 1, 4, 1, 5, 1, 4, 1, 2, 0, 4, 0, 2, 1, 2, 0, 4]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 15]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 15]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 15]], 2, true, true, false) = true ∧
    checkAllFourOnPrices [4, 1, 2, 0, 1, 0, 1, 0, 5, 2, 5, 1, 4, 2, 3, 0, 1, 0, 2, 0, 2, 0, 4, 3]
      ([[0, 9, 18, 22]], 1, true, true, true)
      ([[0, 9, 18, 22]], 1, true, true, true)
      ([[0, 3, 6, 11, 18, 22]], 1, true, true, true)
      ([[0, 3, 6, 18, 22]], 1, true, false, true) = true ∧
    checkAllFourOnPrices [1, 0, 1, 0, 5, 3, 4, 3, 4, 2, 4, 1, 3, 1, 4, 3, 5, 2, 3, 0, 1, 0, 5, 3]
      ([[0, 11, 20]], 1, false, true, false)
      ([[0, 11, 20]], 1, false, true, false)
      ([[0, 11, 14, 17, 22]], 1, true, true, false)
      ([[0, 11, 14, 17]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [5, 10, 2, 6, 4, 9, 6, 10, 1, 5, 3, 5, 3, 7, 1, 3, 1, 5, 3, 10, 8, 9, 4]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 9, 12, 15, 18]], 1, true, true, false)
      ([[0, 3, 6, 11, 22]], 1, true, true, false)
      ([[0, 3, 6, 12, 15, 18]], 1, true, false, true) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem crosscheck_samples_21_30 :
    checkAllFourOnPrices [5, 4, 5, 1, 4, 2, 4, 3, 5, 4, 5, 0, 2, 0, 3, 0, 2, 1, 2, 0]
      ([[0, 9, 19]], 1, false, true, true)
      ([[0, 3, 6, 9, 13, 16, 19], [0, 16]], 2, true, false, true)
      ([[0, 3, 6, 9, 13, 16, 19], [0, 16]], 2, true, false, true)
      ([[0, 3, 6, 9, 13, 16, 19], [0, 16]], 2, true, false, true) = true ∧
    checkAllFourOnPrices [3, 4, 3, 5, 4, 5, 4, 5, 1, 5, 3, 5, 2, 3, 1, 3, 2, 4, 3, 4, 0, 2, 1, 2]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 12]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 12]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 12]], 2, true, true, false) = true ∧
    checkAllFourOnPrices [7, 8, 3, 6, 0, 3, 1, 3, 2, 7, 6, 8, 3, 8, 3, 4, 1]
      ([[0, 10, 14]], 1, false, false, true)
      ([[0, 10, 14]], 1, false, false, true)
      ([[0, 4, 7, 12]], 1, true, false, true)
      ([[0, 4, 7, 14]], 1, true, false, true) = true ∧
    checkAllFourOnPrices [5, 0, 3, 0, 1, 0, 2, 1, 5, 3, 5, 4, 5, 1, 4, 2, 4, 2, 3, 1, 4, 3]
      ([[0, 9, 20]], 1, false, true, false)
      ([[0, 9, 20]], 1, false, true, false)
      ([[0, 10, 20]], 1, false, false, true)
      ([[0, 3, 6, 17]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [2, 1, 3, 0, 1, 0, 3, 1, 2, 0, 5, 2, 4, 2, 5, 4, 5, 2, 3, 2, 4, 3, 4, 1]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 3, 6, 9, 18]], 1, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 20]], 1, true, true, false)
      ([[0, 3, 6, 9, 12, 15]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [9, 5, 8, 4, 5, 2, 9, 3, 6, 2, 10, 2, 9, 6, 9, 7, 9, 0, 5, 1, 2, 0, 1, 0, 6, 5, 7]
      ([[0, 9, 18, 24]], 1, true, true, true)
      ([[0, 3, 6, 9, 18, 24]], 1, true, true, true)
      ([[0, 3, 6, 9, 12, 15, 20, 24]], 1, true, true, true)
      ([[0, 3, 6, 9, 12, 15, 24]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [1, 8, 1, 4, 2, 6, 4, 6, 0, 1, 0, 10, 3, 4, 1]
      ([[0, 9]], 1, false, true, false)
      ([[0, 9]], 1, false, true, false)
      ([[0, 3, 6, 11]], 1, true, true, false)
      ([[0, 3, 6]], 1, false, true, false) = true ∧
    checkAllFourOnPrices [0, 1, 0, 2, 0, 2, 0, 2, 1, 4, 3, 5, 2, 3, 2, 5, 3, 5, 3, 5]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 15]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 15]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 15]], 2, true, true, false) = true ∧
    checkAllFourOnPrices [5, 4, 5, 2, 3, 0, 1, 0, 1, 0, 1, 0, 3, 1, 3, 2, 5, 4, 5, 2, 3, 0, 1, 0, 4, 0]
      ([[0, 3, 13, 16, 19]], 1, true, false, true)
      ([[0, 3, 7, 10, 13, 16, 19], [0, 16]], 2, true, false, true)
      ([[0, 3, 7, 10, 13, 16, 19], [0, 16]], 2, true, false, true)
      ([[0, 3, 7, 10, 13, 16, 19], [0, 16]], 2, true, false, true) = true ∧
    checkAllFourOnPrices [10, 2, 10, 1, 2, 1, 5, 2, 10, 7, 10, 5, 7, 5, 6, 3, 8, 5, 7, 3, 5, 2, 8, 7, 9, 8, 9]
      ([[0, 9, 16, 24]], 1, true, true, true)
      ([[0, 9, 16, 24]], 1, true, true, true)
      ([[0, 3, 6, 11, 14, 17, 20]], 1, true, true, false)
      ([[0, 3, 6, 16, 24]], 1, true, false, true) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem crosscheck_samples_31_40 :
    checkAllFourOnPrices [1, 3, 2, 4, 3, 5, 3, 4, 0, 2, 1, 2, 1, 2, 1, 3]
      ([[0, 9]], 1, false, true, false)
      ([[0, 9]], 1, false, true, false)
      ([[0, 3, 6, 11]], 1, true, true, false)
      ([[0, 3, 6]], 1, false, true, false) = true ∧
    checkAllFourOnPrices [1, 2, 1, 2, 1, 3, 2, 3, 0, 1, 0, 5, 0, 1, 0, 5, 1, 2, 1, 3, 0, 2]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 9, 12, 15, 18]], 1, true, true, false)
      ([[0, 3, 6, 11, 14, 17, 20]], 1, true, true, false)
      ([[0, 3, 6, 12, 15, 18]], 1, true, false, true) = true ∧
    checkAllFourOnPrices [10, 2, 6, 5, 7, 0, 5, 3, 8, 6, 8, 3, 8, 7, 8, 1, 7]
      ([[0, 9]], 1, false, true, false)
      ([[0, 9]], 1, false, true, false)
      ([[0, 3, 6, 11]], 1, true, true, false)
      ([[0, 3, 6]], 1, false, true, false) = true ∧
    checkAllFourOnPrices [0, 4, 2, 4, 0, 5, 0, 1, 0, 3, 0, 3, 0, 4, 0, 1, 0, 5, 2, 4, 1, 5, 4, 5]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 9, 12, 15, 20]], 1, true, true, false)
      ([[0, 9, 12, 15]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [0, 5, 0, 5, 3, 4, 1, 2, 1, 9, 6, 10, 7, 8, 2, 9, 1, 9, 8]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 9]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 9]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 9]], 2, true, true, false) = true ∧
    checkAllFourOnPrices [3, 2, 5, 1, 2, 0, 2, 0, 7, 3, 4, 1, 7, 6, 10, 4, 9, 8, 10, 1, 7]
      ([[0, 9, 12, 19]], 1, true, true, false)
      ([[0, 9, 12, 19]], 1, true, true, false)
      ([[0, 3, 6, 11, 19]], 1, true, true, true)
      ([[0, 3, 6, 12, 19]], 1, true, false, true) = true ∧
    checkAllFourOnPrices [10, 4, 8, 0, 10, 4, 7, 2, 9, 8, 10, 3, 4, 1, 4, 3, 6, 3, 10]
      ([[0, 9]], 1, false, true, false)
      ([[0, 9]], 1, false, true, false)
      ([[0, 3, 6, 11]], 1, true, true, false)
      ([[0, 3, 6]], 1, false, true, false) = true ∧
    checkAllFourOnPrices [2, 9, 0, 2, 0, 6, 5, 10, 5, 10, 5, 7, 4, 10, 7, 8, 4, 5, 3, 5, 0]
      ([[0, 8, 17]], 1, false, false, true)
      ([[0, 8, 17]], 1, false, false, true)
      ([[0, 8, 11, 14, 19]], 1, true, false, true)
      ([[0, 8, 11, 14]], 1, true, false, true) = true ∧
    checkAllFourOnPrices [9, 0, 7, 0, 4, 2, 5, 3, 9, 7, 8, 7, 8, 4, 10]
      ([[0, 9]], 1, false, true, false)
      ([[0, 9]], 1, false, true, false)
      ([[0, 3, 6, 11]], 1, true, true, false)
      ([[0, 3, 6]], 1, false, true, false) = true ∧
    checkAllFourOnPrices [10, 2, 5, 1, 2, 1, 2, 1, 8, 3, 6, 4, 7, 4, 5, 0, 2, 1, 6, 4, 9, 2, 4, 1, 7]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 3, 6, 11, 18]], 1, true, true, false)
      ([[0, 3, 6, 18]], 1, true, true, true) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem crosscheck_samples_41_50 :
    checkAllFourOnPrices [1, 0, 1, 0, 1, 0, 7, 1, 3, 1, 2, 1, 10, 9, 10, 4, 5, 4, 10, 2, 10, 3, 4, 0, 5, 2, 3]
      ([[0, 9, 12, 15, 24]], 1, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18, 21, 24], [0, 21]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18, 21, 24], [0, 21]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18, 21, 24], [0, 21]], 2, true, true, false) = true ∧
    checkAllFourOnPrices [5, 2, 5, 1, 2, 0, 3, 2, 5, 4, 5, 0, 5, 0]
      ([[0, 9]], 1, false, true, false)
      ([[0, 9]], 1, false, true, false)
      ([[0, 3, 6, 11]], 1, true, true, false)
      ([[0, 3, 6]], 1, false, true, false) = true ∧
    checkAllFourOnPrices [7, 9, 6, 7, 1, 9, 3, 8, 2, 9, 0, 3, 1, 4, 1, 3, 0, 3, 1, 4, 0, 2, 1, 6, 4, 8, 1]
      ([[0, 9, 18, 26]], 1, true, true, true)
      ([[0, 3, 6, 9, 12, 15, 18, 26], [0, 26]], 2, true, true, true)
      ([[0, 3, 6, 9, 12, 15, 18, 26], [0, 26]], 2, true, true, true)
      ([[0, 3, 6, 9, 12, 15, 18, 26], [0, 26]], 2, true, true, true) = true ∧
    checkAllFourOnPrices [2, 0, 2, 0, 7, 0, 1, 0, 8, 2, 6]
      ([[0, 9]], 1, false, true, false)
      ([[0, 9]], 1, false, true, false)
      ([], 0, false, true, false)
      ([[0, 3, 6]], 1, false, true, false) = true ∧
    checkAllFourOnPrices [2, 10, 2, 10, 9, 10, 8, 9, 6, 7, 1, 7, 3, 4, 1, 5, 2, 3, 2, 6, 3, 7, 3, 8, 3]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 9, 12, 15, 18]], 1, true, true, false)
      ([[0, 3, 6, 11, 14, 17, 20], [0, 11]], 2, true, true, false)
      ([[0, 3, 6, 12, 15, 18], [0, 12]], 2, true, false, true) = true ∧
    checkAllFourOnPrices [7, 10, 3, 9, 2, 4, 3, 8, 0, 8, 6, 7, 5, 6, 3, 9, 7, 8, 5, 6, 3, 10, 0, 1, 0, 5, 3]
      ([[0, 7, 16, 25]], 1, true, true, false)
      ([[0, 7, 16, 25]], 1, true, true, false)
      ([[0, 7, 10, 13, 18, 25]], 1, true, true, false)
      ([[0, 7, 10, 13, 25]], 1, true, true, true) = true ∧
    checkAllFourOnPrices [5, 0, 5, 2, 4, 2, 4, 3, 4, 0, 1, 0, 1, 0, 3, 0, 3, 0, 3, 1]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 9]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 9]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 9]], 2, true, true, false) = true ∧
    checkAllFourOnPrices [1, 0, 3, 0, 3, 0, 1, 0, 1, 0, 3, 0, 4, 3, 4, 3, 5, 1, 5, 3, 5, 4, 5, 0, 1, 0]
      ([[0, 9, 18, 23]], 1, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18, 23], [0, 23]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18, 23], [0, 23]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18, 23], [0, 23]], 2, true, true, false) = true ∧
    checkAllFourOnPrices [4, 1, 2, 0, 2, 1, 4, 3, 5, 0, 5, 1, 2, 0, 5, 2, 5, 0, 1, 0, 5, 1, 3, 0]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 9, 12, 15, 20]], 1, true, true, false)
      ([[0, 9, 12, 15]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [1, 0, 1, 0, 3, 1, 2, 0, 3, 2, 5, 3, 5, 1, 4, 1, 5, 4, 5, 0, 3, 1]
      ([[0, 11, 20]], 1, false, true, false)
      ([[0, 11, 20]], 1, false, true, false)
      ([[0, 11]], 1, false, true, false)
      ([[0, 11, 14, 17]], 1, true, true, false) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem crosscheck_samples_51_60 :
    checkAllFourOnPrices [0, 3, 1, 4, 3, 4, 3, 4, 0, 2, 0, 1, 0, 3, 2, 5, 0, 3]
      ([[0, 9, 16]], 1, false, true, false)
      ([[0, 9, 16]], 1, false, true, false)
      ([[0, 3, 6, 11]], 1, true, true, false)
      ([[0, 3, 6, 16]], 1, true, true, true) = true ∧
    checkAllFourOnPrices [4, 10, 9, 10, 5, 9, 4, 9, 2, 3, 2, 5, 0, 4, 2, 5, 1, 2, 0, 7, 4]
      ([[0, 11, 20]], 1, false, true, false)
      ([[0, 11, 20]], 1, false, true, false)
      ([[0, 11]], 1, false, true, false)
      ([[0, 11, 14, 17]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [0, 9, 4, 8, 7, 10, 8, 10, 6, 7, 1, 10, 2, 6, 5, 8, 4, 7, 6]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 9, 12, 15, 18]], 1, true, true, false)
      ([[0, 3, 6, 11]], 1, true, true, false)
      ([[0, 3, 6, 12, 15, 18]], 1, true, false, true) = true ∧
    checkAllFourOnPrices [6, 9, 2, 10, 9, 10, 7, 9, 5, 6, 2, 10, 6, 7, 4, 5, 2, 4, 1, 5, 3]
      ([[0, 9, 17]], 1, false, true, true)
      ([[0, 9, 17]], 1, false, true, true)
      ([[0, 3, 6, 11, 14]], 1, true, true, false)
      ([[0, 3, 6, 17]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [5, 9, 2, 9, 4, 9, 8, 9, 4, 7, 0, 8, 4, 7, 6, 7, 2, 8, 5, 10, 4, 5, 0, 9, 0]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 9, 12, 15, 18]], 1, true, true, false)
      ([[0, 3, 6, 11, 14, 17, 20]], 1, true, true, false)
      ([[0, 3, 6, 12, 15, 18]], 1, true, false, true) = true ∧
    checkAllFourOnPrices [1, 4, 3, 5, 3, 5, 4, 5, 1, 3, 0, 3, 1, 4, 3, 4, 2, 4, 3, 5, 4, 5]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 9, 12, 15, 18]], 1, true, true, false)
      ([[0, 3, 6, 11, 19]], 1, true, true, true)
      ([[0, 3, 6, 12, 15, 18]], 1, true, false, true) = true ∧
    checkAllFourOnPrices [1, 4, 0, 3, 0, 4, 3, 5, 3, 5, 0, 4, 0, 2, 0, 2, 1, 4, 3, 4, 2, 4]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 3, 6, 9, 18]], 1, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 20], [0, 12]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15], [0, 12]], 2, true, true, false) = true ∧
    checkAllFourOnPrices [0, 5, 3, 7, 1, 6, 5, 10, 0, 4, 0, 4, 2]
      ([[0, 9]], 1, false, true, false)
      ([[0, 9]], 1, false, true, false)
      ([[0, 3, 6, 11]], 1, true, true, false)
      ([[0, 3, 6]], 1, false, true, false) = true ∧
    checkAllFourOnPrices [4, 8, 1, 9, 5, 9, 8, 9, 0, 4, 1, 4, 2, 7, 3, 6, 0, 9, 5, 10, 4]
      ([[0, 9, 20]], 1, false, true, false)
      ([[0, 9, 20]], 1, false, true, false)
      ([[0, 3, 6, 11, 20]], 1, true, true, false)
      ([[0, 3, 6, 17]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [10, 2, 9, 1, 8, 1, 4, 0, 8, 6, 10, 8, 9, 3, 4, 2, 3, 2, 7, 4, 6, 3, 8]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 3, 6, 11, 15, 18, 21]], 1, true, false, true)
      ([[0, 3, 6, 18]], 1, true, true, true) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- BTC-1M 全部 14 条连续交替共端 Zigzag 子链四规则对拍。 -/
def btcChain1Prices : List Nat := [110, 177]
def btcChain2Prices : List Nat := [194, 164]
def btcChain3Prices : List Nat := [187, 193, 107, 161, 137]
def btcChain4Prices : List Nat := [60, 163]
def btcChain5Prices : List Nat := [136, 102, 143, 91, 118, 22, 62, 10, 44, 21, 65, 28, 64, 40, 63, 52, 70, 35, 51, 26, 29, 20, 23, 15]
def btcChain6Prices : List Nat := [1, 38]
def btcChain7Prices : List Nat := [6, 2, 9, 5, 19, 17, 30, 13, 57, 31, 56, 33, 43]
def btcChain8Prices : List Nat := [100, 32]
def btcChain9Prices : List Nat := [80, 112, 69, 89, 39, 68, 55, 85, 41, 75, 59, 93, 61, 104, 87, 103, 81, 176, 130, 171, 127, 150, 140, 157, 131, 155]
def btcChain10Prices : List Nat := [192, 129]
def btcChain11Prices : List Nat := [101, 191]
def btcChain12Prices : List Nat := [150, 116, 142, 92, 155, 152, 159, 121, 154, 120, 174, 151]
def btcChain13Prices : List Nat := [111, 179]
def btcChain14Prices : List Nat := [141, 54, 106, 86, 119, 99, 132, 124, 162, 135, 166, 123, 183, 149, 178, 153, 182, 145, 189, 156, 221, 195, 202, 199, 218, 204, 217, 203, 205, 200, 210, 198, 208, 197, 209, 206, 215, 207, 229, 226, 230, 225, 232, 228]

theorem crosscheck_btc_14_chains :
    (let segs := segsOfPrices btcChain1Prices
     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
       checkCutsOnlyOnBase ⟨segs, h⟩ [] [] [] []
     else false) = true ∧
    (let segs := segsOfPrices btcChain2Prices
     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
       checkCutsOnlyOnBase ⟨segs, h⟩ [] [] [] []
     else false) = true ∧
    (let segs := segsOfPrices btcChain3Prices
     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
       checkCutsOnlyOnBase ⟨segs, h⟩ [] [] [] []
     else false) = true ∧
    (let segs := segsOfPrices btcChain4Prices
     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
       checkCutsOnlyOnBase ⟨segs, h⟩ [] [] [] []
     else false) = true ∧
    (let segs := segsOfPrices btcChain5Prices
     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
       checkCutsOnlyOnBase ⟨segs, h⟩ [[0, 8, 17, 21]] [[0, 8, 17, 21]] [[0, 8, 17, 21]] [[0, 8, 17, 21]]
     else false) = true ∧
    (let segs := segsOfPrices btcChain6Prices
     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
       checkCutsOnlyOnBase ⟨segs, h⟩ [] [] [] []
     else false) = true ∧
    (let segs := segsOfPrices btcChain7Prices
     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
       checkCutsOnlyOnBase ⟨segs, h⟩ [[0, 4, 8]] [[0, 4, 8]] [[0, 4, 8]] [[0, 4, 8]]
     else false) = true ∧
    (let segs := segsOfPrices btcChain8Prices
     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
       checkCutsOnlyOnBase ⟨segs, h⟩ [] [] [] []
     else false) = true ∧
    (let segs := segsOfPrices btcChain9Prices
     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
       checkCutsOnlyOnBase ⟨segs, h⟩ [[0, 7, 16, 25]] [[0, 7, 16, 19, 22, 25], [0, 19]] [[0, 7, 16, 19, 22, 25], [0, 19]] [[0, 7, 16, 19, 22, 25], [0, 19]]
     else false) = true ∧
    (let segs := segsOfPrices btcChain10Prices
     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
       checkCutsOnlyOnBase ⟨segs, h⟩ [] [] [] []
     else false) = true ∧
    (let segs := segsOfPrices btcChain11Prices
     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
       checkCutsOnlyOnBase ⟨segs, h⟩ [] [] [] []
     else false) = true ∧
    (let segs := segsOfPrices btcChain12Prices
     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
       checkCutsOnlyOnBase ⟨segs, h⟩ [[0, 7]] [[0, 7]] [[0, 7]] [[0, 7]]
     else false) = true ∧
    (let segs := segsOfPrices btcChain13Prices
     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
       checkCutsOnlyOnBase ⟨segs, h⟩ [] [] [] []
     else false) = true ∧
    (let segs := segsOfPrices btcChain14Prices
     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
       checkCutsOnlyOnBase ⟨segs, h⟩ [[0, 10, 19, 27, 37], [0, 27]] [[0, 10, 13, 16, 19, 27, 37], [0, 27]] [[0, 10, 13, 16, 19, 27, 37], [0, 27]] [[0, 10, 13, 16, 19, 27, 37], [0, 27]]
     else false) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- BTC-1M 完整 126 段确认线段列（来自固定基线 `405fb24662acd41e689149b9f3dd318ab6b2e6e9`）。 -/
def btcFull126Specs : List (Bool × Nat × Nat) := [
  (true, 110, 177), (false, 164, 194), (true, 187, 194), (false, 107, 193), (true, 107, 161), (false, 84, 172),
  (true, 60, 163), (false, 98, 147), (true, 102, 143), (false, 91, 175), (true, 82, 126), (false, 22, 118),
  (true, 12, 62), (false, 10, 78), (true, 3, 44), (false, 21, 44), (true, 16, 65), (false, 28, 65),
  (true, 28, 64), (false, 24, 88), (true, 36, 66), (false, 45, 79), (true, 52, 71), (false, 35, 73),
  (true, 35, 53), (false, 26, 51), (true, 16, 46), (false, 20, 42), (true, 7, 23), (false, 8, 27),
  (true, 1, 38), (false, 0, 18), (true, 2, 9), (false, 4, 9), (true, 5, 19), (false, 11, 47),
  (true, 14, 34), (false, 13, 30), (true, 13, 57), (false, 31, 57), (true, 31, 56), (false, 33, 56),
  (true, 25, 48), (false, 32, 100), (true, 74, 112), (false, 69, 112), (true, 69, 89), (false, 39, 108),
  (true, 37, 77), (false, 49, 72), (true, 50, 85), (false, 41, 85), (true, 41, 75), (false, 58, 75),
  (true, 59, 94), (false, 61, 105), (true, 61, 104), (false, 83, 104), (true, 76, 103), (false, 81, 103),
  (true, 81, 176), (false, 130, 176), (true, 130, 171), (false, 127, 171), (true, 113, 167), (false, 133, 160),
  (true, 131, 158), (false, 131, 165), (true, 109, 155), (false, 129, 192), (true, 101, 191), (false, 114, 168),
  (true, 97, 142), (false, 92, 142), (true, 90, 155), (false, 122, 170), (true, 125, 184), (false, 121, 159),
  (true, 121, 154), (false, 120, 154), (true, 120, 174), (false, 144, 181), (true, 111, 179), (false, 54, 146),
  (true, 54, 106), (false, 67, 117), (true, 86, 119), (false, 99, 128), (true, 95, 134), (false, 96, 169),
  (true, 115, 162), (false, 135, 173), (true, 135, 166), (false, 123, 166), (true, 123, 183), (false, 148, 183),
  (true, 139, 180), (false, 153, 185), (true, 153, 182), (false, 138, 186), (true, 145, 189), (false, 156, 189),
  (true, 156, 221), (false, 195, 221), (true, 195, 202), (false, 196, 219), (true, 199, 218), (false, 204, 218),
  (true, 204, 217), (false, 203, 220), (true, 190, 227), (false, 188, 213), (true, 200, 211), (false, 198, 212),
  (true, 198, 208), (false, 197, 214), (true, 197, 209), (false, 201, 215), (true, 206, 216), (false, 207, 222),
  (true, 207, 229), (false, 223, 229), (true, 224, 230), (false, 225, 231), (true, 225, 232), (false, 228, 232)
]

set_option maxRecDepth 4096 in
def btcFull126Base : AltSeq Nat :=
  ⟨segsOfSpecs btcFull126Specs, of_decide_eq_true rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- BTC-1M 完整 126 段在现行默认档上的规范塔切点内核验证（与 `logs/market.log` 逐位一致）。 -/
theorem crosscheck_btc_full_126_carry
    (t : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment btcFull126Base) :
    t.val.cuts = [[0, 4, 15, 24, 31, 38, 48, 57, 61, 70, 79, 87, 94, 103, 110, 119], [0, 79, 103]] :=
  carry_unique_cuts_of_witness .firstSegment btcFull126Base [[0, 4, 15, 24, 31, 38, 48, 57, 61, 70, 79, 87, 94, 103, 110, 119], [0, 79, 103]] rfl rfl rfl rfl rfl t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- BTC-1M 完整 126 段在 `cleanSplitRule` 上的规范塔切点内核验证（与 `logs/market.log` 逐位一致）。 -/
theorem crosscheck_btc_full_126_clean
    (t : LocalCanonicalDecomp cleanSplitRule .firstSegment btcFull126Base) :
    t.val.cuts = [[0, 4, 15, 24, 31, 38, 48, 51, 54, 57, 61, 64, 67, 70, 73, 76, 79, 87, 94, 97, 100, 103, 110, 113, 116, 119], [0, 67, 76, 94, 103]] :=
  cleanSplit_unique_cuts_of_witness .firstSegment btcFull126Base [[0, 4, 15, 24, 31, 38, 48, 51, 54, 57, 61, 64, 67, 70, 73, 76, 79, 87, 94, 97, 100, 103, 110, 113, 116, 119], [0, 67, 76, 94, 103]] rfl rfl rfl rfl rfl t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- BTC-1M 完整 126 段在 `regroupRule` 与 `dropRule` 上的规范塔切点内核验证。 -/
theorem crosscheck_btc_full_126_regroup_drop :
    (∃ tR : LocalCanonicalDecomp regroupRule .firstSegment btcFull126Base, tR.val.cuts = [[0, 4, 15, 24, 31, 38, 48, 51, 54, 57, 61, 64, 67, 70, 73, 76, 79, 87, 94, 97, 100, 103, 110, 113, 116, 119], [0, 67, 76, 94, 103]]) ∧
    (∃ tD : LocalCanonicalDecomp dropRule .firstSegment btcFull126Base, tD.val.cuts = [[0, 4, 15, 24, 31, 38, 48, 51, 54, 57, 61, 64, 67, 70, 73, 76, 79, 87, 94, 97, 100, 103, 110, 113, 116, 119], [0, 67, 76, 94, 103]]) :=
  ⟨⟨mkLocalCanonicalOfCuts regroupRule .firstSegment btcFull126Base [[0, 4, 15, 24, 31, 38, 48, 51, 54, 57, 61, 64, 67, 70, 73, 76, 79, 87, 94, 97, 100, 103, 110, 113, 116, 119], [0, 67, 76, 94, 103]] rfl rfl rfl rfl rfl, mkLocalCanonicalOfCuts_cuts ..⟩,
   ⟨mkLocalCanonicalOfCuts dropRule .firstSegment btcFull126Base [[0, 4, 15, 24, 31, 38, 48, 51, 54, 57, 61, 64, 67, 70, 73, 76, 79, 87, 94, 97, 100, 103, 110, 113, 116, 119], [0, 67, 76, 94, 103]] rfl rfl rfl rfl rfl, mkLocalCanonicalOfCuts_cuts ..⟩⟩

end ChanExplore.CleanSplit2476.CrossCheck
