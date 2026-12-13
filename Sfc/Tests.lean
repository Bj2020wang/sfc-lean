import Sfc.Basic
import Sfc.Models.SIM
import Sfc.Models.PC
import Sfc.Models.Shock
import Sfc.Models.Rule
import Sfc.Models.OPEN
import Sfc.Models.NFA
import Sfc.Models.BANK
import Sfc.Models.BANKPC
import Sfc.Models.OPENBANK
import Sfc.Models.CREDIT
import Sfc.Models.RESERVE
import Sfc.Models.FLOAT
import Sfc.Models.MACRO
import Sfc.Models.MACROB
import Sfc.Models.EDGE
import Sfc.Models.SENS
import Sfc.Models.INTERBANK
import Sfc.Bridge.Econlib

/-!
# 语义测试：用具体数值检验定理不是空转

每个核心定理都配一个可计算实例，由 norm_num 在编译期验证。
-/

namespace Sfc

/-! ## SIM 模型测试 -/

/-- 稳态参数：G = T = 20，α1 = 1/2，α2 = 1/10。 -/
def simP : SIMParams := { g := 20, t := 20, α1 := 1/2, α2 := 1/10 }

/-- 稳态状态：Y = 40，H = 100。 -/
def simS : SIMSnap := { yPrev := 40, hPrev := 100 }

/-- 稳态条件成立：由 steady_iff 验证 IsSteady。 -/
example : IsSteady simP simS := by
  rw [steady_iff]
  norm_num [simP, simS]

/-- 一步之后状态确实不变（Y 仍 40，H 仍 100）。 -/
example : (simStep simP simS).y = 40 ∧ (simStep simP simS).h = 100 := by
  norm_num [simStep, simP, simS]

/-- 非稳态初值：上期 Y = 30，一节之后回升到 35。 -/
def simS2 : SIMSnap := { yPrev := 30, hPrev := 100 }

example : (simStep simP simS2).y = 35 := by
  norm_num [simStep, simP, simS2]

/-- 偏离指标：D(0) = −5。 -/
example : simGap simP simS2 0 = -5 := by
  norm_num [simGap, simPath, simP, simS2]

/-- D(1) = −5/2：α1 = 1/2，偏离减半。 -/
example : simGap simP simS2 1 = -(5 / 2) := by
  norm_num [simGap, simPath, SIMStep.next, simStep, simP, simS2]

/-! ## PC 模型测试 -/

/-- 含息平衡的参数：T = 22 = G + r·B = 20 + 0.1×20。 -/
def pcP : PCParams :=
  { g := 20, t := 22, r := 1 / 10, α1 := 1 / 2, α2 := 1 / 10, lam := 1 / 2 }

/-- PC 稳态状态：Y = 40，H = 100，B = 20。 -/
def pcS : PCSnap := { yPrev := 40, hPrev := 100, bPrev := 20 }

/-- 稳态条件由 pcSteady_iff 验证。 -/
example : IsSteadyPC pcP pcS := by
  rw [pcSteady_iff pcP pcS (by norm_num [pcP]) (by norm_num [pcP]) (by norm_num [pcP])]
  norm_num [pcP, pcS]

/-- 一步之后 y、h、b 都不变。 -/
example : (pcStep pcP pcS).y = 40 ∧ (pcStep pcP pcS).h = 100
    ∧ (pcStep pcP pcS).b = 20 := by
  norm_num [pcStep, pcConsumption, pcStepWith, pcP, pcS]

/-- 赤字情形：T = 20 < G + r·B = 22，货币与债券同时增加。 -/
def pcP2 : PCParams :=
  { g := 20, t := 20, r := 1 / 10, α1 := 1 / 2, α2 := 1 / 10, lam := 1 / 2 }

example : (pcStep pcP2 pcS).h > 100 ∧ (pcStep pcP2 pcS).b > 20 := by
  norm_num [pcStep, pcConsumption, pcStepWith, pcP2, pcS]

/-! ## 政策冲击测试：Δ = 10 的一次性政府支出 -/

example : (simStep (simShock simP 10) simS).y = 50 := by
  rw [simShock_impact_y simP simS 10 (by rw [steady_iff]; norm_num [simP, simS])]
  norm_num [simP, simS]

example : simGap simP (SIMStep.next (simStep (simShock simP 10) simS)) 0 = 4 := by
  rw [simShock_gap simP simS 10 (by rw [steady_iff]; norm_num [simP, simS])]
  norm_num [simP]

/-! ## 财政规则测试：τ = 1 + 1/(λr) = 21 时一步归零 -/

def ruleP : PCParamsR :=
  { g := 20, t0 := 20, r := 1 / 10, α1 := 1 / 2, α2 := 1 / 10, lam := 1 / 2, tau := 21 }

example : ruleGap ruleP (rulePath ruleP pcS 1) = 0 := by
  rw [ruleGap_one_step_zero ruleP pcS (by norm_num [ruleP]) (by norm_num [ruleP])]

/-! ## 开放经济测试：w=30、t=10、c=20、g=10、x=5、m=3，CA = 2 -/

example : openNL 30 10 20 10 5 3 0 = 0 := by
  rw [openNL_H]
  norm_num

example :
    (openNL 30 10 20 10 5 3 0 + openNL 30 10 20 10 5 3 1)
      + openNL 30 10 20 10 5 3 2 = 2 := by
  rw [open_three_balances]
  norm_num

/-! ## 净外国资产测试：e=2，X=10，Y=−5，CA_h=4，CA_f=−2 -/

example :
    (nfaStep 2 4 (-2) { home := 10, foreign := -5 }).home
      + 2 * (nfaStep 2 4 (-2) { home := 10, foreign := -5 }).foreign = 0 := by
  norm_num [nfaStep]

example : ((5 : ℚ) - 3) + 2 * (-((5 : ℚ) - 3) / 2) = 0 :=
  exchange_adjusted_mirror (2 : ℚ) 5 3 (by norm_num)

/-! ## 银行部门测试：D=100, L=80, R=10, b_h=5, b_b=10, b_cb=5 -/

example : netWorth (bankBSheet 100 80 10 5 10 5) 2 = 0 := by
  rw [bank_netWorth]
  norm_num

def bankB : BankBalance :=
  { loans := 80
    reserves := 10
    deposits := 100
    equity := -10
    balanced := by norm_num }

example : (lend 5 bankB).deposits = 105 := by
  rw [lend_creates_deposits]
  norm_num [bankB]

example : (writeOff 5 bankB).equity = -15 := by
  simp [writeOff, bankB]
  norm_num

/-! ## 银行 + PC 整合测试 -/

def bankPCFlows : BankingFlows :=
  { dDeposits := 10
    dBillsH := 5
    dLoans := 10
    dBillsB := 0
    dReserves := 2
    dEquity := 2
    deficit := 7
    bank_flow := by ring
    gov_flow := by ring }

example : householdSaving bankPCFlows = 15 := by
  rw [sectoral_balance_with_banks]
  norm_num [bankPCFlows]

example : householdSaving (deficitBillsFlows 5) = 5 := by
  rw [pc_identity_recovered (deficitBillsFlows 5)
    (by simp [deficitBillsFlows]) (by simp [deficitBillsFlows])]
  norm_num [householdSaving, deficitBillsFlows]

def bankPCState : BankingState :=
  { loans := 80, billsB := 10, reserves := 10, deposits := 100, equity := 0,
    identity := by norm_num }

example : (applyFlows bankPCState (lendFlows 5)).deposits = 105 := by
  norm_num [applyFlows, lendFlows, bankPCState]

example : (applyFlows bankPCState (lendFlows 5)).loans = 85 := by
  norm_num [applyFlows, lendFlows, bankPCState]

/-! ## 银行 + 开放经济测试：存款 8、家庭国债 2、贷款 3、准备金 1、对外资产 5、权益 1、赤字 3 -/

def openBankFlows : OpenBankingFlows :=
  { dDeposits := 8
    dBillsH := 2
    dLoans := 3
    dBillsB := 0
    dReserves := 1
    dForeignH := 0
    dForeignB := 5
    dEquity := 1
    deficit := 3
    bank_flow := by norm_num
    gov_flow := by norm_num }

example : openHouseholdSaving openBankFlows = 10 := by
  norm_num [openHouseholdSaving, openBankFlows]

example : nfaChange openBankFlows = 5 := by
  norm_num [nfaChange, openBankFlows]

example : privateNetLending openBankFlows + govNetLending openBankFlows = 5 := by
  rw [← open_sectoral_balance]
  norm_num [nfaChange, openBankFlows]

def openBankState : OpenBankingState :=
  { loans := 80, billsB := 10, reserves := 10, foreignAssets := 20,
    deposits := 120, equity := 0, identity := by norm_num }

example : (openApplyFlows openBankState (fxPurchaseFlows 5)).foreignAssets = 25 := by
  norm_num [openApplyFlows, fxPurchaseFlows, openBankState]

/-! ## 信贷周期测试：L=E=100，γ=1/5，m=1/20，δ=1/10 -/

def creditS : CreditState := { loans := 100, equity := 100 }

example : leverage (boomStep (1 / 5) (1 / 20) creditS) = 8 / 7 := by
  norm_num [leverage, boomStep, creditS]

example :
    leverage (bustStep (1 / 10) (boomStep (1 / 5) (1 / 20) creditS)) = 36 / 31 := by
  norm_num [leverage, bustStep, boomStep, creditS]

/-- 一轮繁荣—萧条之后，杠杆率上升——周期本身会放大杠杆。 -/
example :
    leverage (bustStep (1 / 10) (boomStep (1 / 5) (1 / 20) creditS))
      > leverage creditS := by
  norm_num [leverage, bustStep, boomStep, creditS]

def safeBank : CreditState := { loans := 80, equity := 100 }

example : leverage (bustStep (1 / 10) safeBank) < leverage safeBank := by
  apply bust_leverage_down <;> norm_num [safeBank]

def riskyBank : CreditState := { loans := 120, equity := 100 }

example : leverage (bustStep (1 / 10) riskyBank) > leverage riskyBank := by
  apply bust_leverage_up <;> norm_num [riskyBank]

/-! ## 多期信贷周期测试：阈值 thr = 11/10 -/

lemma cyc1 :
    creditPath (1 / 5) (1 / 20) (1 / 10) (11 / 10) creditS 1
      = boomStep (1 / 5) (1 / 20) creditS := by
  simp only [creditPath]
  rw [creditStep_boom (1 / 5) (1 / 20) (1 / 10) (11 / 10) creditS
    (by norm_num [leverage, creditS])]

lemma cyc2 :
    creditPath (1 / 5) (1 / 20) (1 / 10) (11 / 10) creditS 2
      = bustStep (1 / 10) (boomStep (1 / 5) (1 / 20) creditS) := by
  show creditStep (1 / 5) (1 / 20) (1 / 10) (11 / 10)
      (creditPath (1 / 5) (1 / 20) (1 / 10) (11 / 10) creditS 1)
    = bustStep (1 / 10) (boomStep (1 / 5) (1 / 20) creditS)
  rw [creditStep_bust (1 / 5) (1 / 20) (1 / 10) (11 / 10)
    (creditPath (1 / 5) (1 / 20) (1 / 10) (11 / 10) creditS 1) (by
      rw [cyc1]
      norm_num [leverage, boomStep, creditS])]
  rw [cyc1]

/-- 第一期繁荣：杠杆 8/7 ≈ 1.14，越过阈值 1.1。 -/
example :
    leverage (creditPath (1 / 5) (1 / 20) (1 / 10) (11 / 10) creditS 1) = 8 / 7 := by
  rw [cyc1]
  norm_num [leverage, boomStep, creditS]

/-- 第二期触发萧条：杠杆升至 36/31。 -/
example :
    leverage (creditPath (1 / 5) (1 / 20) (1 / 10) (11 / 10) creditS 2) = 36 / 31 := by
  rw [cyc2]
  norm_num [leverage, bustStep, boomStep, creditS]

/-- 阈值切换后的贷款规模：L₀=100 → 120（繁荣）→ 108（萧条）。 -/
example : (creditPath (1 / 5) (1 / 20) (1 / 10) (11 / 10) creditS 2).loans = 108 := by
  rw [cyc2]
  norm_num [bustStep, boomStep, creditS]

/-! ## 政策干预测试 -/

/-- 繁荣后 L=120、E=105，杠杆 8/7 > 1.1；注资 10 后杠杆 24/23 ≤ 1.1。 -/
example :
    leverage (injectCapital 10 (boomStep (1 / 5) (1 / 20) creditS)) ≤ 11 / 10 := by
  norm_num [leverage, injectCapital, boomStep, creditS]

/-- 逆周期缓冲 κ = γ 时，信贷零增长。 -/
example : (boomStepBuffered (1 / 5) (1 / 5) (1 / 20) creditS).loans = 100 := by
  norm_num [boomStepBuffered, creditS]

/-- κ = 1/4 > γ = 1/5 时，信贷收缩到 95。 -/
example : (boomStepBuffered (1 / 5) (1 / 4) (1 / 20) creditS).loans = 95 := by
  norm_num [boomStepBuffered, creditS]

/-- 缓冲越大，繁荣之后的杠杆越低。 -/
example :
    leverage (boomStepBuffered (1 / 5) (1 / 5) (1 / 20) creditS)
      < leverage (boomStepBuffered (1 / 5) 0 (1 / 20) creditS) := by
  apply higher_buffer_lowers_leverage <;> norm_num [creditS]

/-! ## 准备金约束测试：ρ=1/10，R=10，D=80 -/

example : lendingCapacity (1 / 10) 10 80 = 20 := by
  norm_num [lendingCapacity]

/-- 放贷 15 在能力之内、放贷 25 超出能力。 -/
example : (1 / 10 : ℚ) * (80 + 15) ≤ 10 := by norm_num
example : ¬ ((1 / 10 : ℚ) * (80 + 25) ≤ 10) := by norm_num

/-- 央行注入准备金 2：能力从 20 升到 40。 -/
example : lendingCapacity (1 / 10) 12 80 = 40 := by
  norm_num [lendingCapacity]

/-- 提高准备金率（1/10 → 1/8）：能力从 20 降到 0。 -/
example : lendingCapacity (1 / 8) 10 80 < lendingCapacity (1 / 10) 10 80 := by
  norm_num [lendingCapacity]

/-! ## 浮动汇率测试：e' = 7.2，i_h = 0.05，i_f = 0.02 -/

/-- UIP 当前汇率 = 7.2 × 1.02 / 1.05 = 1224/175 ≈ 6.994。 -/
example : uipRate (1 / 20) (1 / 50) (36 / 5) = 1224 / 175 := by
  norm_num [uipRate]

/-- 本国利率升到 0.06 → 本币升值（汇率下降）。 -/
example : uipRate (3 / 50) (1 / 50) (36 / 5) < uipRate (1 / 20) (1 / 50) (36 / 5) := by
  apply home_rate_appreciates <;> norm_num

/-- 外国利率升到 0.03 → 本币贬值（汇率上升）。 -/
example : uipRate (1 / 20) (3 / 100) (36 / 5) > uipRate (1 / 20) (1 / 50) (36 / 5) := by
  apply foreign_rate_depreciates <;> norm_num

/-- 出清汇率：X = −20、Y = 4 → e* = 5，且世界净头寸为零。 -/
example : clearingRate (-20) 4 = 5 := by
  norm_num [clearingRate]

example : (-20 : ℚ) + clearingRate (-20) 4 * 4 = 0 := by
  rw [clearingRate_world]
  norm_num

/-! ## 集成模型测试：g=20、t=18、rB=5%、shareH=1/2、γ=1/10、ca=2 -/

def macroP : MacroParams :=
  { g := 20, t := 18, rB := 1 / 20, shareH := 1 / 2, γ := 1 / 10, ca := 2, retain := 0 }

def macroS : MacroState :=
  { deposits := 100, loans := 80, reserves := 10, billsH := 10, billsB := 10,
    billsCB := 0, foreignAssets := 5, equity := 5, bankIdentity := by norm_num }

/-- 第 1 期：赤字 3，家庭/银行各买债 1.5；放贷 10；对外资产 +2；存款 +13.5。 -/
example : (macroPath macroP macroS 1).deposits = 227 / 2 := by
  norm_num [macroPath, macroStep, macroFlows, govDeficit, macroP, macroS]

example : (macroPath macroP macroS 1).loans = 90 := by
  norm_num [macroPath, macroStep, macroFlows, govDeficit, macroP, macroS]

example : (macroPath macroP macroS 1).billsH = 23 / 2 := by
  norm_num [macroPath, macroStep, macroFlows, govDeficit, macroP, macroS]

example : (macroPath macroP macroS 1).foreignAssets = 7 := by
  norm_num [macroPath, macroStep, macroFlows, govDeficit, macroP, macroS]

/-- 部门平衡：家庭储蓄 15 = 放贷 10 + 赤字 3 + 对外资产 2 − 留存 0。 -/
example : openHouseholdSaving (macroFlows macroP macroS) = 15 := by
  norm_num [openHouseholdSaving, macroFlows, govDeficit, macroP, macroS]

example :
    (macroFlows macroP macroS).dLoans + (macroFlows macroP macroS).deficit
      + nfaChange (macroFlows macroP macroS) - (macroFlows macroP macroS).dEquity = 15 := by
  norm_num [macroFlows, govDeficit, nfaChange, macroP, macroS]

/-- 银行净值与存量恒等式一致。 -/
example : netWorth (macroBSheet macroS) 2 = 5 := by
  rw [macro_bank_netWorth]
  norm_num [macroS]

/-- 第 2 期：存款继续累积到 128.425。 -/
example : (macroPath macroP macroS 2).deposits = 5137 / 40 := by
  norm_num [macroPath, macroStep, macroFlows, govDeficit, macroP, macroS]

/-! ## 行为层测试：α1=1/2、α2=1/10 -/

def macroBP : MacroBParams :=
  { g := 20, t := 18, rB := 1 / 20, shareH := 1 / 2, ca := 2, retain := 0,
    α1 := 1 / 2, α2 := 1 / 10 }

/-- 消费闭式解：C = [α1·(G+CA−T+r·B_h) + α2·D]/(1−α1) = 24.5。 -/
example : macroBConsumption macroBP macroS = 49 / 2 := by
  norm_num [macroBConsumption, macroBP, macroS]

/-- 家庭储蓄：S = YD − C = 4.5。 -/
example : macroBSaving macroBP macroS = 9 / 2 := by
  norm_num [macroBSaving, macroBConsumption, macroBYD, macroBP, macroS]

/-- 行为模型第 1 期：存款 103、贷款降至 79.5（企业借款为残差）。 -/
example : (macroBPath macroBP macroS 1).deposits = 103 := by
  norm_num [macroBPath, macroBStep, macroBFlows, macroBSaving, macroBConsumption,
    macroBYD, macroBGovDeficit, macroBP, macroS]

example : (macroBPath macroBP macroS 1).loans = 159 / 2 := by
  norm_num [macroBPath, macroBStep, macroBFlows, macroBSaving, macroBConsumption,
    macroBYD, macroBGovDeficit, macroBP, macroS]

/-! ## 长路径测试：国债缺口动态 -/

def macroBP2 : MacroBParams :=
  { g := 18, t := 20, rB := 1 / 20, shareH := 1 / 2, ca := 0, retain := 0,
    α1 := 1 / 2, α2 := 1 / 10 }

/-- 稳态：Bh = 40，缺口为零。 -/
def steadyS : MacroState :=
  { deposits := 90, loans := 80, reserves := 10, billsH := 40, billsB := 0,
    billsCB := 0, foreignAssets := 0, equity := 0, bankIdentity := by norm_num }

example : macroBBillGap macroBP2 steadyS = 0 := by
  norm_num [macroBBillGap, macroBP2, steadyS]

/-- 缺口为零时，路径上始终为零（长路径验证）。 -/
example : macroBBillGap macroBP2 (macroBPath macroBP2 steadyS 5) = 0 :=
  macroB_gap_stays_zero macroBP2 steadyS
    (by norm_num [macroBBillGap, macroBP2, steadyS]) 5

/-- 非稳态：Bh = 30，缺口 −0.5；一期后缺口 −0.525。 -/
def unstableS : MacroState :=
  { deposits := 90, loans := 80, reserves := 10, billsH := 30, billsB := 0,
    billsCB := 0, foreignAssets := 0, equity := 0, bankIdentity := by norm_num }

example : macroBBillGap macroBP2 unstableS = -1 / 2 := by
  norm_num [macroBBillGap, macroBP2, unstableS]

example : macroBBillGap macroBP2 (macroBStep macroBP2 unstableS) = -21 / 40 := by
  norm_num [macroBBillGap, macroBStep, macroBFlows, macroBGovDeficit, macroBP2, unstableS]

example : macroBBillGap macroBP2 (macroBPath macroBP2 unstableS 2) = -441 / 800 := by
  norm_num [macroBPath, macroBStep, macroBFlows, macroBGovDeficit, macroBBillGap,
    macroBP2, unstableS]

/-- 稳态债务随利率下降（无除法形式）：2×5% < 2×10%（等价于 40 > 20）。 -/
example : (20 - 18 : ℚ) * (1 / 20) < (20 - 18 : ℚ) * (1 / 10) := by
  apply steady_bills_decrease_with_rate <;> norm_num

/-! ## 敏感性测试 -/

/-- 税率从 20 提高到 21：稳态债务承压能力上升。 -/
example : ((20 : ℚ) - 18) * (1 / 20) < ((21 : ℚ) - 18) * (1 / 20) := by
  apply steady_bills_up_with_tax <;> norm_num

/-- 支出从 18 提高到 19：稳态债务承压能力下降。 -/
example : ((20 : ℚ) - 19) * (1 / 20) < ((20 : ℚ) - 18) * (1 / 20) := by
  apply steady_bills_down_with_spending <;> norm_num

/-- 消费随边际消费倾向上升：α1 从 2/5 提高到 1/2，消费从 59/3 升到 49/2。 -/
example : ((2 / 5 : ℚ) * (9 / 2) + (1 / 10) * 100) / (1 - 2 / 5)
    < ((1 / 2 : ℚ) * (9 / 2) + (1 / 10) * 100) / (1 - 1 / 2) := by
  apply consumption_increases_with_mpc <;> norm_num

/-! ## 银行间市场测试：iD=1%、iL=5% -/

example : corridorRate (1 / 100) (5 / 100) (1 / 2) = 3 / 100 := by
  norm_num [corridorRate]

example : (1 / 100 : ℚ) ≤ corridorRate (1 / 100) (5 / 100) (3 / 4)
    ∧ corridorRate (1 / 100) (5 / 100) (3 / 4) ≤ 5 / 100 := by
  apply corridor_bounds <;> norm_num

/-- 流动性压力 0.4 → 0.6：利率 2.6% → 3.4%。 -/
example : corridorRate (1 / 100) (5 / 100) (2 / 5)
    < corridorRate (1 / 100) (5 / 100) (3 / 5) := by
  apply corridor_increases_with_pressure <;> norm_num

/-- 上限从 5% 提到 6%。 -/
example : corridorRate (1 / 100) (5 / 100) (1 / 2)
    < corridorRate (1 / 100) (6 / 100) (1 / 2) := by
  apply corridor_increases_with_ceiling <;> norm_num

/-- 下限从 1% 提到 2%。 -/
example : corridorRate (1 / 100) (5 / 100) (1 / 2)
    < corridorRate (2 / 100) (5 / 100) (1 / 2) := by
  apply corridor_increases_with_floor <;> norm_num

/-- 拆借 5：A 10→15，系统总量 30 不变。 -/
example : (transfer 5 { reservesA := 10, reservesB := 20 }).reservesA = 15 := by
  norm_num [transfer]

example :
    (transfer 5 { reservesA := 10, reservesB := 20 }).reservesA
      + (transfer 5 { reservesA := 10, reservesB := 20 }).reservesB = 30 := by
  rw [transfer_total]
  norm_num

/-- 最后贷款：缺口 12、盈余 5 → 央行贷 7。 -/
example : cbLend 12 5 = 7 := by
  norm_num [cbLend]

example : 5 + cbLend 12 5 = 12 := by
  rw [last_resort_fills_gap] <;> norm_num

/-! ## 冲击级测试：一次性支出增加 Δ=2 的脉冲响应 -/

/-- 冲击期：缺口从 −0.5 变为 −0.425（增加 r·Δ = 0.1）。 -/
example :
    macroBBillGap macroBP2 (macroBStep (macroBShockParams macroBP2 2) unstableS)
      = -17 / 40 := by
  norm_num [macroBBillGap, macroBStep, macroBFlows, macroBGovDeficit,
    macroBShockParams, macroBP2, unstableS]

/-- 冲击后第二期：缺口 −0.44625（按基线参数继续乘 1.05）。 -/
example : macroBBillGap macroBP2 (macroBShockPath macroBP2 2 unstableS 2) = -357 / 800 := by
  norm_num [macroBShockPath, macroBShockParams, macroBStep, macroBFlows,
    macroBGovDeficit, macroBBillGap, macroBP2, unstableS]

/-- 脉冲响应：第 1 期相对基线 +0.1，第 2 期 +0.105。 -/
example :
    macroBBillGap macroBP2 (macroBShockPath macroBP2 2 unstableS 1)
      - macroBBillGap macroBP2 (macroBPath macroBP2 unstableS 1) = 1 / 10 := by
  rw [shock_effect]
  norm_num [macroBP2]

example :
    macroBBillGap macroBP2 (macroBShockPath macroBP2 2 unstableS 2)
      - macroBBillGap macroBP2 (macroBPath macroBP2 unstableS 2) = 21 / 200 := by
  rw [shock_effect]
  norm_num [macroBP2]

/-- 冲击效应逐期放大：0.105 > 0.1。 -/
example :
    macroBBillGap macroBP2 (macroBShockPath macroBP2 2 unstableS 2)
        - macroBBillGap macroBP2 (macroBPath macroBP2 unstableS 2)
      > macroBBillGap macroBP2 (macroBShockPath macroBP2 2 unstableS 1)
        - macroBBillGap macroBP2 (macroBPath macroBP2 unstableS 1) := by
  rw [shock_effect, shock_effect]
  norm_num [macroBP2]

/-! ## 冲击级测试：一次性增税 Δ=2 的脉冲响应 -/

/-- 增税期：缺口从 −0.5 变为 −0.625（下降 r·Δ = 0.1）。 -/
example :
    macroBBillGap macroBP2 (macroBStep (macroBTaxShockParams macroBP2 2) unstableS)
      = -5 / 8 := by
  norm_num [macroBBillGap, macroBStep, macroBFlows, macroBGovDeficit,
    macroBTaxShockParams, macroBP2, unstableS]

/-- 增税后第二期：缺口 −0.65625（按基线参数继续乘 1.05）。 -/
example : macroBBillGap macroBP2 (macroBTaxShockPath macroBP2 2 unstableS 2) = -21 / 32 := by
  norm_num [macroBTaxShockPath, macroBTaxShockParams, macroBStep, macroBFlows,
    macroBGovDeficit, macroBBillGap, macroBP2, unstableS]

/-- 增税脉冲响应：第 1 期 −0.1，第 2 期 −0.105。 -/
example :
    macroBBillGap macroBP2 (macroBTaxShockPath macroBP2 2 unstableS 1)
      - macroBBillGap macroBP2 (macroBPath macroBP2 unstableS 1) = -1 / 10 := by
  rw [taxShock_effect]
  norm_num [macroBP2]

example :
    macroBBillGap macroBP2 (macroBTaxShockPath macroBP2 2 unstableS 2)
      - macroBBillGap macroBP2 (macroBPath macroBP2 unstableS 2) = -21 / 200 := by
  rw [taxShock_effect]
  norm_num [macroBP2]

/-- 增税使缺口严格低于基线。 -/
example :
    macroBBillGap macroBP2 (macroBTaxShockPath macroBP2 2 unstableS 1)
      - macroBBillGap macroBP2 (macroBPath macroBP2 unstableS 1) < 0 := by
  apply taxShock_effect_negative <;> norm_num [macroBP2]

/-! ## 冲击级测试：永久支出增加 Δ=2 的累积效应 -/

/-- 永久冲击第 2 期：相对基线 +0.205。 -/
example :
    macroBBillGap macroBP2 (macroBPath (macroBShockParams macroBP2 2) unstableS 2)
      - macroBBillGap macroBP2 (macroBPath macroBP2 unstableS 2) = 41 / 200 := by
  rw [permanentShock_effect]
  norm_num [macroBP2]

/-- 永久冲击第 2 期缺口：−0.34625（基线 −0.55125 + 0.205）。 -/
example :
    macroBBillGap macroBP2 (macroBPath (macroBShockParams macroBP2 2) unstableS 2)
      = -277 / 800 := by
  rw [macroB_permanent_gap]
  norm_num [macroBP2, unstableS, macroBBillGap]

/-- 永久冲击的累积效应为正且随期数放大。 -/
example :
    0 < macroBBillGap macroBP2 (macroBPath (macroBShockParams macroBP2 2) unstableS 2)
      - macroBBillGap macroBP2 (macroBPath macroBP2 unstableS 2) := by
  apply permanentShock_effect_positive <;> norm_num [macroBP2]

/-- 同期比较：永久冲击（+0.205）大于一次性冲击（+0.105）。 -/
example :
    macroBBillGap macroBP2 (macroBPath (macroBShockParams macroBP2 2) unstableS 2)
        - macroBBillGap macroBP2 (macroBPath macroBP2 unstableS 2)
      > macroBBillGap macroBP2 (macroBShockPath macroBP2 2 unstableS 2)
        - macroBBillGap macroBP2 (macroBPath macroBP2 unstableS 2) := by
  rw [permanentShock_effect, shock_effect]
  norm_num [macroBP2]

/-! ## Econlib 对接测试：资产负债表作为出清市场 -/

/-- 两部门、两工具：部门 0 持有 [5, −2]，部门 1 持有 [−5, 2]。 -/
def bridgeB : BSheet 2 2 where
  val := ![![5, -2], ![-5, 2]]
  balanced := by
    intro i
    fin_cases i <;> simp [Fin.sum_univ_two]

/-- 工具 0 的正、负头寸。 -/
example : (Bridge.assetPart (bridgeB.val 0 0) : ℚ) = 5 := by
  simp [bridgeB, Bridge.assetPart]

example : (Bridge.liabPart (bridgeB.val 1 0) : ℚ) = 5 := by
  simp [bridgeB, Bridge.liabPart]

/-- Econlib 的等权聚合：两部门统计量 (1, 3) 的平均为 2。 -/
example : (Bridge.sectorAverage 2).aggregate
    (fun s : Fin 2 => if s = 0 then (1 : ℝ) else 3) = 2 := by
  rw [Bridge.sectorAverage_aggregate]
  norm_num [Fin.sum_univ_two]

/-- 工具 0 在 Econlib 意义下出清：正头寸聚合 = 负头寸聚合。 -/
example : Econlib.Equilibrium.ClearsMarket (Bridge.sectorAverage 2)
    (fun s => (Bridge.assetPart (bridgeB.val s 0) : ℝ))
    (fun s => (Bridge.liabPart (bridgeB.val s 0) : ℝ)) :=
  Bridge.bsheet_instrument_clears bridgeB 0

/-- 封闭经济净值在 Econlib 聚合下为零。 -/
example : (Bridge.sectorAverage 2).aggregate (fun s => (netWorth bridgeB s : ℝ)) = 0 :=
  Bridge.sectorAverage_netWorth_zero bridgeB

end Sfc
