module
public import ChanLab.Proved.Fin.OptionExit.Comparison

/-! # 一份两步美式看涨与同标的实成账：期中卖出或到期结算
同一行只有一个时钟和一个正股价格。期中每张卖费 1/5 元，到期费用另按场景条款。
-/
namespace ChanLab.Fin.OptionExit.Paths
open ChanLab.Signal.AmericanCRR ChanLab.Fin.Prefix ChanLab.Fin.ExpiryRenewal

@[expose] public section

def model : CRRParams := ⟨7/3,9/11,1,101/6,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
def move (up : Bool) (s : ℚ) : ℚ := (if up then model.u else model.d) * s

inductive Exit where
  | early (up : Bool)
  | terminal (first second : Bool)
  deriving DecidableEq, Repr
def Exit.time : Exit → Nat | .early _ => 1 | .terminal .. => 2
def Exit.spot : Exit → ℚ
  | .early u => move u 11
  | .terminal u v => move v (move u 11)

def termOf (m : CRRParams) : Terms := ⟨7,8,2,3,m.K,1,1,by decide,by decide,by decide,by decide⟩
def terms := termOf model
def seriesOf (t : Terms) : Series := ⟨1,t.oldId,t.oldMaturity,t.oldStrike,t.oldMult⟩
def series := seriesOf terms
def initialFor (s : Series) (P : ℚ) : Seat := ⟨s,⟨0,0,0,0,0,P,P,0⟩,rfl⟩
def initial := initialFor series

/-- 固定本重的合约、限时与正量意图，张数为 200，手数为 1。
原 Fill.otherGates 接收已签且可执行的外部事实；这里显式提供时钟、整数容量和供量。 -/
def entryFor (s : Series) (price : ℚ) (cap depth : Nat) : Action :=
  .buy ⟨s,200,price,0,decide (0 < s.maturity ∧ 1 ∣ 200 ∧ 200 ≤ cap ∧ 200 ≤ depth)⟩
def entry := entryFor series (amerCall model 2 11)
def bought := (entry 200 200).execute (initial 1100)
def paid := (initial 1100).b.cash - bought.2.b.cash

/-- 强制到期使用原 expiry 分支；Roll 的续接槽没有授权、没有容量，不下新买单。 -/
def fixingFor (t : Terms) (time : Nat) (spot : ℚ) (fee : Nat) : Roll :=
  ⟨t,⟨t.oldId,time,spot,fee,Nat.cast_nonneg _⟩,
   ⟨t.newId,1,time,0,0,0⟩,⟨none,t.newId,1,time,none,1,false,false⟩,
   (seriesOf t).asset,0,spot⟩
def expiryFact (x : Exit) (fee : Nat) := fixingFor terms x.time x.spot fee
def closingLeg (x : Exit) (fee depth : Nat) : ChanLab.Fin.OptionExit.OptionClose.ExitLeg :=
  match x with
  | .early _ => .sale ⟨series,200,amerCall model 1 x.spot,200*(1/5:ℚ),
                          decide (x.time < series.maturity ∧ 1 ∣ 200 ∧ 200 ≤ depth)⟩
  | .terminal .. => .expiry (expiryFact x fee)
def optionOut (x : Exit) (expiryFee : Nat := 0) := ((closingLeg x expiryFee 200).action).execute bought.2
def optionNet (x : Exit) : ℚ := (optionOut x).2.b.cash - bought.2.b.cash
def optionLoss (x : Exit) := (optionOut x).2.b.netCost

def venue : FundFills.Venue := ⟨100,1,by decide,by decide,fun _ _ => 0,by intros; rfl⟩
def sharesIn := Stock.buy venue 1100 11 11 100 100
def sharesOut (x : Exit) (depth : Nat := 100) := Stock.sell venue sharesIn 0 x.spot depth
def shareLoss (x : Exit) := FundFills.cf (sharesOut x)

def dd := Exit.terminal false false
def du := Exit.terminal false true
def uu := Exit.terminal true true
def d := Exit.early false

end

public section
set_option maxRecDepth 10000

/-- 同本金取二择一的已买持重：100 股、200 张确已用原入口足量入账；不是给同一账户注资两次。 -/
theorem opening :
    sharesIn.qtyBought = 100 ∧ sharesIn.shares = 100 ∧ sharesIn.bought = 1100 ∧ sharesIn.cash = 0 ∧
    bought.1 = true ∧ bought.2.b.oldN = 200 ∧ bought.2.b.bought = 300 ∧
    bought.2.b.fees = 0 ∧ bought.2.b.cash = 800 ∧ paid = 300 ∧
    terms.oldMult = 1 ∧ nodeDelta (amerCall model 1) model 11 = 1/2 ∧
    (bought.2.b.oldN:ℚ)*terms.oldMult*nodeDelta (amerCall model 1) model 11 = sharesIn.shares := by
  decide +kernel

/-- 所有 2+4 个观测都可成交/结算；按同一时钟计算，且各自确已平仓。 -/
theorem allClosed (x : Exit) :
    Stock.closedLoss 100 (sharesOut x) = some (shareLoss x) ∧
    shareLoss x = 100*(11-x.spot) ∧ (optionOut x).1 = true ∧
    (optionOut x).2.b.oldN = 0 ∧ (optionOut x).2.b.newN = 0 ∧
    (optionOut x).2.b.balanced ∧ 0 ≤ optionNet x ∧ optionLoss x = paidLoss paid (optionNet x) := by
  unfold Book.balanced
  cases x with
  | early u => cases u <;> decide +kernel
  | terminal u v => cases u <;> cases v <;> decide +kernel

/-- 原题 100×(11−9) 对 200×(1.5−0.3)。期中卖费总额 40 而非每张 40。 -/
theorem original :
    d.time = 1 ∧ d.spot = 9 ∧ paid / 200 = 3/2 ∧
    (sharesOut d).received = 900 ∧ (sharesOut d).fees = 0 ∧
    (optionOut d).2.b.received = 100 ∧ (optionOut d).2.b.fees = 40 ∧
    optionNet d / 200 = 3/10 ∧ shareLoss d = 200 ∧ optionLoss d = 240 ∧
    shareLoss d < optionLoss d ∧ optionLoss d < paid := by
  decide +kernel

/-- 期末 DD 零款封顶；若有不可免的 1 元清算费，实亏 301。不能沿用净回款非负的结论。 -/
theorem mandatoryFee :
    dd.time = 2 ∧ optionNet dd = 0 ∧ optionLoss dd = paid ∧
    (optionOut dd 1).1 = true ∧ (optionOut dd 1).2.b.oldN = 0 ∧
    (optionOut dd 1).2.b.cash - bought.2.b.cash = -1 ∧ (optionOut dd 1).2.b.netCost = 301 := by
  decide +kernel

/-- 不足 200 张容量、对手供量或入场现金即不实成。卖 99 股只收 891，另有一股。 -/
theorem noPhantom :
    (entry 199 200).execute (initial 1100) = (false,initial 1100) ∧
    (entry 200 199).execute (initial 1100) = (false,initial 1100) ∧
    (entry 200 200).execute (initial 299) = (false,initial 299) ∧
    ((closingLeg d 0 199).action).execute bought.2 = (false,bought.2) ∧
    (sharesOut d 99).qtySold = 99 ∧ (sharesOut d 99).shares = 1 ∧
    (sharesOut d 99).received = 891 ∧ Stock.closedLoss 100 (sharesOut d 99) = none := by
  decide +kernel

/-- DD 与 DU 共用第一跌。各自最大损失作比较，期权较小；同路比较在 DU 上失败。 -/
theorem marginalWorstNotPathwise :
    max (optionLoss dd) (optionLoss du) = 300 ∧
    max (shareLoss dd) (shareLoss du) = 4000/11 ∧
    max (optionLoss dd) (optionLoss du) < max (shareLoss dd) (shareLoss du) ∧
    optionLoss dd < shareLoss dd ∧ shareLoss du < optionLoss du := by
  decide +kernel

/-- DD 与 UU 上分别严格占优，但将 DD 的零回款错配给 UU 就会失败。
全部比较都是 T=2；这两个联合支持点不是两个边际的笛卡尔积。 -/
theorem jointNotRectangle :
    optionLoss dd < shareLoss dd ∧ optionLoss uu < shareLoss uu ∧
    ¬ (paidLoss paid (optionNet dd) < shareLoss uu) ∧
    ¬ (∀ V : ℚ, 0 ≤ V → paidLoss paid V < shareLoss uu) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  rw [allNet_iff]; decide +kernel

/-- 固定上述合约与金额，把到期实际足额买卖、无费且正股成交价等于结算价作为适用条件，
有两个占优区间；等号端点不在严格占优区。此算式不声称任一实数价格都可在这棵树上达到。 -/
theorem terminalBands (S : ℚ) :
    paidLoss 300 (200 * callIntrinsic model.K S) < 100*(11-S) ↔ S < 8 ∨ 77/3 < S := by
  have h := expiryRegions 300 200 model.K 100 11 S 0 0 (by decide)
  simp only [sub_zero,add_zero] at h
  rw [h]; change _ ∨ _ < _ ↔ _
  norm_num [model]
  constructor <;> rintro (h₀|h₀)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

/-- 上述价格判据逐叶读真实股账与结算账。 -/
theorem terminal_iff (u v : Bool) :
    let w := Exit.terminal u v
    optionLoss w < shareLoss w ↔ w.spot < 8 ∨ 77/3 < w.spot := by
  dsimp only
  have he : optionLoss (.terminal u v) =
      paidLoss 300 (200 * callIntrinsic model.K (Exit.terminal u v).spot) := by
    cases u <;> cases v <;> decide +kernel
  rw [he,(allClosed _).2.1,terminalBands]

end
end ChanLab.Fin.OptionExit.Paths
