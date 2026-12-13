import Sfc.Models.BANKPC
import Sfc.Models.NFA
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# 银行 + 开放经济：三部门平衡的完整版

在 BANKPC 的基础上加入对外资产：

- 家庭可持有外国资产 F_h；
- 银行可持有外国资产 F_b（如外汇储备资产、对外贷款）；
- 银行资产负债表：L + B_b + R + F_b = D + E；
- 政府融资：赤字 = ΔB_h + ΔB_b + ΔR（对外部门不直接为财政融资）。

推出 **开放经济的部门平衡（含银行）**：

  经常账户 CA = ΔF_h + ΔF_b（本国对外净资产增加）
  CA = 私人部门净贷出 + 政府部门净贷出

  其中 私人净贷出 = 家庭储蓄 − 企业借款 + 银行留存利润
       政府净贷出 = −赤字

无银行、无对外资产时，退化为 PC 的「储蓄 = 赤字」。
-/

namespace Sfc

/-- 开放经济下的一期金融流量（含对外资产）。 -/
structure OpenBankingFlows where
  dDeposits : ℚ
  dBillsH : ℚ
  dLoans : ℚ
  dBillsB : ℚ
  dReserves : ℚ
  dForeignH : ℚ
  dForeignB : ℚ
  dEquity : ℚ
  deficit : ℚ
  bank_flow : dLoans + dBillsB + dReserves + dForeignB = dDeposits + dEquity
  gov_flow : deficit = dBillsH + dBillsB + dReserves

/-- 家庭储蓄：存款 + 国债 + 对外资产。 -/
def openHouseholdSaving (f : OpenBankingFlows) : ℚ :=
  f.dDeposits + f.dBillsH + f.dForeignH

/-- 本国对外净资产增加（经常账户）。 -/
def nfaChange (f : OpenBankingFlows) : ℚ :=
  f.dForeignH + f.dForeignB

/-- 私人部门净贷出：家庭储蓄 − 企业借款 + 银行留存利润。 -/
def privateNetLending (f : OpenBankingFlows) : ℚ :=
  openHouseholdSaving f - f.dLoans + f.dEquity

/-- 政府部门净贷出：−赤字。 -/
def govNetLending (f : OpenBankingFlows) : ℚ :=
  -f.deficit

/-- 开放经济部门平衡（含银行）：
    经常账户 = 私人净贷出 + 政府净贷出。 -/
theorem open_sectoral_balance (f : OpenBankingFlows) :
    nfaChange f = privateNetLending f + govNetLending f := by
  unfold nfaChange privateNetLending govNetLending openHouseholdSaving
  linarith [f.bank_flow, f.gov_flow]

/-- 等价写法：家庭储蓄 = 企业借款 + 赤字 + 对外资产增加 − 银行留存利润。 -/
theorem open_household_saving_eq (f : OpenBankingFlows) :
    openHouseholdSaving f
      = f.dLoans + f.deficit + nfaChange f - f.dEquity := by
  unfold openHouseholdSaving nfaChange
  linarith [f.bank_flow, f.gov_flow]

/-! ## 存量一致性（含对外资产） -/

/-- 银行存量：贷款 + 国债 + 准备金 + 对外资产 = 存款 + 权益。 -/
structure OpenBankingState where
  loans : ℚ
  billsB : ℚ
  reserves : ℚ
  foreignAssets : ℚ
  deposits : ℚ
  equity : ℚ
  identity : loans + billsB + reserves + foreignAssets = deposits + equity

/-- 按流量更新存量。 -/
def openApplyFlows (s : OpenBankingState) (f : OpenBankingFlows) : OpenBankingState :=
  { loans := s.loans + f.dLoans
    billsB := s.billsB + f.dBillsB
    reserves := s.reserves + f.dReserves
    foreignAssets := s.foreignAssets + f.dForeignB
    deposits := s.deposits + f.dDeposits
    equity := s.equity + f.dEquity
    identity := by linarith [s.identity, f.bank_flow] }

/-- 更新后银行资产负债表仍平衡。 -/
theorem openApplyFlows_balanced (s : OpenBankingState) (f : OpenBankingFlows) :
    (openApplyFlows s f).loans + (openApplyFlows s f).billsB
      + (openApplyFlows s f).reserves + (openApplyFlows s f).foreignAssets
      = (openApplyFlows s f).deposits + (openApplyFlows s f).equity :=
  (openApplyFlows s f).identity

/-! ## 典型流量：经常账户顺差与外汇资产积累 -/

/-- 经常账户顺差 Δ：银行购入外汇资产 +Δ，出口商存款 +Δ。 -/
def fxPurchaseFlows (Δ : ℚ) : OpenBankingFlows :=
  { dDeposits := Δ, dBillsH := 0, dLoans := 0, dBillsB := 0, dReserves := 0,
    dForeignH := 0, dForeignB := Δ, dEquity := 0, deficit := 0,
    bank_flow := by ring,
    gov_flow := by ring }

/-- 顺差 Δ 时，经常账户 = 私人净贷出（家庭储蓄 Δ）。 -/
theorem fxPurchase_identity (Δ : ℚ) :
    nfaChange (fxPurchaseFlows Δ) = privateNetLending (fxPurchaseFlows Δ) := by
  rw [open_sectoral_balance]
  unfold govNetLending fxPurchaseFlows
  ring

end Sfc
