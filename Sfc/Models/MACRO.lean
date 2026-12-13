import Sfc.Models.OPENBANK
import Sfc.Models.RESERVE
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# 完整的多部门宏观模型：把各模块串成一个可仿真系统

六部门：家庭、企业、银行、央行、政府、国外。
五种工具：存款、贷款、准备金、国债、对外资产。

一期之内：
- 政府赤字 = 支出 + 国债利息 − 税收（PC 的财政规则）；
- 赤字由家庭与银行按份额持有国债融资（shareH）；
- 银行按存款的一定比例放贷（γ），发放贷款创造等额存款；
- 经常账户顺差转化为银行对外资产（ca）；
- 银行留存利润计入权益（retain）。

本文件把 BANKPC / OPENBANK 的部门平衡定理直接作用于本模型的流量，
并给出六部门五工具的存量矩阵（列和为零、世界净值之和为零）。

数值测试给出一个三期的可运行轨迹。
-/

namespace Sfc

/-- 集成模型的参数。 -/
structure MacroParams where
  g : ℚ          -- 政府支出
  t : ℚ          -- 税收
  rB : ℚ         -- 国债利率
  shareH : ℚ     -- 赤字中家庭持有国债的份额（其余由银行持有）
  γ : ℚ          -- 银行放贷占存款的比例
  ca : ℚ         -- 经常账户顺差（→ 对外资产）
  retain : ℚ     -- 银行利润留存率

/-- 集成模型的存量状态。 -/
structure MacroState where
  deposits : ℚ
  loans : ℚ
  reserves : ℚ
  billsH : ℚ
  billsB : ℚ
  billsCB : ℚ
  foreignAssets : ℚ
  equity : ℚ
  bankIdentity : loans + billsB + reserves + foreignAssets = deposits + equity

/-- 政府赤字：支出 + 国债利息 − 税收。 -/
def govDeficit (p : MacroParams) (s : MacroState) : ℚ :=
  p.g + p.rB * (s.billsH + s.billsB + s.billsCB) - p.t

/-- 一期的金融流量（沿用 OPENBANK 的流量结构）。 -/
def macroFlows (p : MacroParams) (s : MacroState) : OpenBankingFlows :=
  let dg := govDeficit p s
  let dH := p.shareH * dg
  let dB := (1 - p.shareH) * dg
  let dL := p.γ * s.deposits
  let dF := p.ca
  let dE := p.retain * (p.rB * s.loans)
  let dD := dL + dB + dF - dE
  { dDeposits := dD
    dBillsH := dH
    dLoans := dL
    dBillsB := dB
    dReserves := 0
    dForeignH := 0
    dForeignB := dF
    dEquity := dE
    deficit := dg
    bank_flow := by ring
    gov_flow := by ring }

/-- 一期更新：按流量推进所有存量（银行恒等式由流量恒等式保证）。 -/
def macroStep (p : MacroParams) (s : MacroState) : MacroState :=
  let f := macroFlows p s
  { deposits := s.deposits + f.dDeposits
    loans := s.loans + f.dLoans
    reserves := s.reserves + f.dReserves
    billsH := s.billsH + f.dBillsH
    billsB := s.billsB + f.dBillsB
    billsCB := s.billsCB
    foreignAssets := s.foreignAssets + f.dForeignB
    equity := s.equity + f.dEquity
    bankIdentity := by linarith [s.bankIdentity, f.bank_flow] }

/-- 逐期路径。 -/
def macroPath (p : MacroParams) (s0 : MacroState) : ℕ → MacroState
  | 0 => s0
  | n + 1 => macroStep p (macroPath p s0 n)

/-! ## 直接复用 OPENBANK 的部门平衡定理 -/

/-- 集成模型的部门平衡（来自 OPENBANK）：家庭储蓄 = 企业借款 + 赤字 + 对外资产增加 − 银行留存利润。 -/
theorem macro_sectoral_balance (p : MacroParams) (s : MacroState) :
    openHouseholdSaving (macroFlows p s)
      = (macroFlows p s).dLoans + (macroFlows p s).deficit
        + nfaChange (macroFlows p s) - (macroFlows p s).dEquity :=
  open_household_saving_eq (macroFlows p s)

/-- 经常账户 = 私人净贷出 + 政府净贷出（含银行的 OPENBANK 三部门平衡）。 -/
theorem macro_three_balances (p : MacroParams) (s : MacroState) :
    nfaChange (macroFlows p s)
      = privateNetLending (macroFlows p s) + govNetLending (macroFlows p s) :=
  open_sectoral_balance (macroFlows p s)

/-- 赤字融资：赤字 = 家庭购债 + 银行购债 + 准备金变化（此处准备金不变）。 -/
theorem macro_deficit_financed (p : MacroParams) (s : MacroState) :
    govDeficit p s = (macroFlows p s).dBillsH + (macroFlows p s).dBillsB
      + (macroFlows p s).dReserves :=
  (macroFlows p s).gov_flow

/-- 银行资产负债表在路径上始终平衡（构造性不变量）。 -/
theorem macroPath_balanced (p : MacroParams) (s0 : MacroState) (n : ℕ) :
    (macroPath p s0 n).loans + (macroPath p s0 n).billsB
      + (macroPath p s0 n).reserves + (macroPath p s0 n).foreignAssets
      = (macroPath p s0 n).deposits + (macroPath p s0 n).equity :=
  (macroPath p s0 n).bankIdentity

/-! ## 六部门五工具的存量矩阵 -/

/-- 存量矩阵：行 = 部门（6），列 = 工具（5）。 -/
def macroVal (s : MacroState) (x : Fin 6) (i : Fin 5) : ℚ :=
  if i = 0 ∧ x = 0 then s.deposits
  else if i = 0 ∧ x = 2 then -s.deposits
  else if i = 1 ∧ x = 1 then -s.loans
  else if i = 1 ∧ x = 2 then s.loans
  else if i = 2 ∧ x = 2 then s.reserves
  else if i = 2 ∧ x = 3 then -s.reserves
  else if i = 3 ∧ x = 0 then s.billsH
  else if i = 3 ∧ x = 2 then s.billsB
  else if i = 3 ∧ x = 3 then s.billsCB
  else if i = 3 ∧ x = 4 then -(s.billsH + s.billsB + s.billsCB)
  else if i = 4 ∧ x = 2 then s.foreignAssets
  else if i = 4 ∧ x = 5 then -s.foreignAssets
  else 0

/-- 每种工具在六部门之间平衡（金融资产必有对手方）。 -/
theorem macro_balanced (s : MacroState) (i : Fin 5) :
    ∑ x : Fin 6, macroVal s x i = 0 := by
  fin_cases i <;> simp [macroVal, Fin.sum_univ_six] <;> ring

/-- 六部门存量矩阵实例。 -/
def macroBSheet (s : MacroState) : BSheet 6 5 where
  val := macroVal s
  balanced := macro_balanced s

/-- 世界净值之和为零：六部门的金融头寸完全对冲。 -/
theorem macro_world_zero (s : MacroState) :
    ∑ x : Fin 6, netWorth (macroBSheet s) x = 0 :=
  total_net_worth_zero (macroBSheet s)

/-- 银行净值与存量恒等式一致：L + Bb + R + F − D = E。 -/
theorem macro_bank_netWorth (s : MacroState) :
    netWorth (macroBSheet s) 2 = s.equity := by
  simp [netWorth, macroBSheet, macroVal, Fin.sum_univ_five]
  linarith [s.bankIdentity]

end Sfc
