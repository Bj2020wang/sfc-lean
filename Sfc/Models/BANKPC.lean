import Sfc.Models.PC
import Sfc.Models.BANK
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# 银行 + PC 的整合：部门平衡的升级版

在 PC 模型（家庭持有货币与国债）里加入商业银行：

- 家庭持有银行存款 D 与国债 B_h；
- 银行持有贷款 L、国债 B_b、准备金 R，负债为存款 D，权益 E；
- 政府赤字由国债发行与准备金（高能货币）融资。

核心恒等式（本文件已验证）：

  家庭储蓄 = ΔD + ΔB_h
  银行恒等式：ΔL + ΔB_b + ΔR = ΔD + ΔE
  政府融资： 赤字 = ΔB_h + ΔB_b + ΔR

推出 **部门平衡的升级版**：

  家庭储蓄 = 企业借款 + 政府赤字 − 银行留存利润

当没有银行（ΔL = ΔE = 0）时，退化为 PC 的融资恒等式：储蓄 = 赤字。
-/

namespace Sfc

/-- 一个时期的金融流量与政府赤字。 -/
structure BankingFlows where
  dDeposits : ℚ
  dBillsH : ℚ
  dLoans : ℚ
  dBillsB : ℚ
  dReserves : ℚ
  dEquity : ℚ
  deficit : ℚ
  bank_flow : dLoans + dBillsB + dReserves = dDeposits + dEquity
  gov_flow : deficit = dBillsH + dBillsB + dReserves

/-- 家庭储蓄：存款与国债的增加。 -/
def householdSaving (f : BankingFlows) : ℚ :=
  f.dDeposits + f.dBillsH

/-- 部门平衡升级版：储蓄 = 企业借款 + 政府赤字 − 银行留存利润。 -/
theorem sectoral_balance_with_banks (f : BankingFlows) :
    householdSaving f = f.dLoans + f.deficit - f.dEquity := by
  unfold householdSaving
  linarith [f.bank_flow, f.gov_flow]

/-- 退化情形：无银行信贷、无留存利润时，回到 PC 的融资恒等式（储蓄 = 赤字）。 -/
theorem pc_identity_recovered (f : BankingFlows)
    (hl : f.dLoans = 0) (he : f.dEquity = 0) :
    householdSaving f = f.deficit := by
  rw [sectoral_balance_with_banks, hl, he]
  ring

/-! ## 存量一致性：流量不破坏银行资产负债表 -/

/-- 银行存量状态：贷款 + 国债 + 准备金 = 存款 + 权益。 -/
structure BankingState where
  loans : ℚ
  billsB : ℚ
  reserves : ℚ
  deposits : ℚ
  equity : ℚ
  identity : loans + billsB + reserves = deposits + equity

/-- 按流量更新存量。 -/
def applyFlows (s : BankingState) (f : BankingFlows) : BankingState :=
  { loans := s.loans + f.dLoans
    billsB := s.billsB + f.dBillsB
    reserves := s.reserves + f.dReserves
    deposits := s.deposits + f.dDeposits
    equity := s.equity + f.dEquity
    identity := by linarith [s.identity, f.bank_flow] }

/-- 更新后的银行资产负债表仍然平衡。 -/
theorem applyFlows_balanced (s : BankingState) (f : BankingFlows) :
    (applyFlows s f).loans + (applyFlows s f).billsB + (applyFlows s f).reserves
      = (applyFlows s f).deposits + (applyFlows s f).equity :=
  (applyFlows s f).identity

/-! ## 典型操作 -/

/-- 放贷 Δ：贷款与存款同时增加（贷款创造存款）。 -/
def lendFlows (Δ : ℚ) : BankingFlows :=
  { dDeposits := Δ, dBillsH := 0, dLoans := Δ, dBillsB := 0, dReserves := 0,
    dEquity := 0, deficit := 0,
    bank_flow := by ring,
    gov_flow := by ring }

/-- 银行用准备金买国债：国债 +Δ、准备金 −Δ。 -/
def bondSwapFlows (Δ : ℚ) : BankingFlows :=
  { dDeposits := 0, dBillsH := 0, dLoans := 0, dBillsB := Δ, dReserves := -Δ,
    dEquity := 0, deficit := 0,
    bank_flow := by ring,
    gov_flow := by ring }

/-- 银行收到国债利息并留存：准备金 +π、权益 +π（由财政利息支出融资）。 -/
def retainProfitFlows (π : ℚ) : BankingFlows :=
  { dDeposits := 0, dBillsH := 0, dLoans := 0, dBillsB := 0, dReserves := π,
    dEquity := π, deficit := π,
    bank_flow := by ring,
    gov_flow := by ring }

/-- 赤字由家庭购买国债融资（本期存款净变化为零：支出创造存款、购债回笼存款）。 -/
def deficitBillsFlows (Δ : ℚ) : BankingFlows :=
  { dDeposits := 0, dBillsH := Δ, dLoans := 0, dBillsB := 0, dReserves := 0,
    dEquity := 0, deficit := Δ,
    bank_flow := by ring,
    gov_flow := by ring }

end Sfc
