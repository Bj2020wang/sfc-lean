import Sfc.Models.MACRO
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# 行为层接入：消费函数 + 残差式企业借款

在 MACRO 的核算层上加入 PC 式消费行为：

- 可支配收入：YD = C + G + CA − T + r·B_h（产出由需求决定，CA = 出口 − 进口）；
- 消费：C = α1·YD + α2·D（D 为上期存款）；
- 家庭储蓄：S = YD − C；
- 家庭储蓄分配到存款与国债：ΔD + ΔB_h = S；
- 企业借款是残差：ΔL = ΔD − ΔB_b − ΔF + ΔE。

由此，部门平衡恒等式自动成立：
  S = ΔL + 赤字 + ΔF − ΔE。
-/

namespace Sfc

/-- 带消费行为的集成模型参数。 -/
structure MacroBParams where
  g : ℚ
  t : ℚ
  rB : ℚ
  shareH : ℚ
  ca : ℚ
  retain : ℚ
  α1 : ℚ
  α2 : ℚ

/-- 政府赤字（与 MACRO 一致）：支出 + 国债利息 − 税收。 -/
def macroBGovDeficit (p : MacroBParams) (s : MacroState) : ℚ :=
  p.g + p.rB * (s.billsH + s.billsB + s.billsCB) - p.t

/-- 消费闭式解：C = [α1·(G + CA − T + r·B_h) + α2·D] / (1 − α1)。 -/
def macroBConsumption (p : MacroBParams) (s : MacroState) : ℚ :=
  (p.α1 * (p.g + p.ca - p.t + p.rB * s.billsH) + p.α2 * s.deposits) / (1 - p.α1)

/-- 可支配收入：YD = C + G + CA − T + r·B_h。 -/
def macroBYD (p : MacroBParams) (s : MacroState) : ℚ :=
  macroBConsumption p s + p.g + p.ca - p.t + p.rB * s.billsH

/-- 家庭储蓄：S = YD − C。 -/
def macroBSaving (p : MacroBParams) (s : MacroState) : ℚ :=
  macroBYD p s - macroBConsumption p s

/-- 消费行为自洽：C = α1·YD + α2·D（需 α1 ≠ 1）。 -/
theorem macroB_consumption_consistent (p : MacroBParams) (s : MacroState)
    (hα : p.α1 ≠ 1) :
    macroBConsumption p s = p.α1 * macroBYD p s + p.α2 * s.deposits := by
  simp only [macroBConsumption, macroBYD]
  have hden : (1 - p.α1) ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
  field_simp [hden]
  ring

/-- 一期流量：消费决定储蓄，储蓄决定存款，企业借款为残差。 -/
def macroBFlows (p : MacroBParams) (s : MacroState) : OpenBankingFlows :=
  let dg := macroBGovDeficit p s
  let dH := p.shareH * dg
  let dB := (1 - p.shareH) * dg
  let dF := p.ca
  let dE := p.retain * (p.rB * s.loans)
  let S := macroBSaving p s
  let dD := S - dH
  let dL := dD - dB - dF + dE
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

/-- 家庭储蓄分解：S = 企业借款 + 赤字 + 对外资产增加 − 银行留存利润。 -/
theorem macroB_saving_identity (p : MacroBParams) (s : MacroState) :
    macroBSaving p s
      = (macroBFlows p s).dLoans + (macroBFlows p s).deficit
        + nfaChange (macroBFlows p s) - (macroBFlows p s).dEquity := by
  simp only [macroBSaving, macroBConsumption, macroBYD, macroBFlows, macroBGovDeficit,
    nfaChange]
  ring

/-- 部门平衡（OPENBANK 定理的实例）。 -/
theorem macroB_sectoral_balance (p : MacroBParams) (s : MacroState) :
    openHouseholdSaving (macroBFlows p s)
      = (macroBFlows p s).dLoans + (macroBFlows p s).deficit
        + nfaChange (macroBFlows p s) - (macroBFlows p s).dEquity :=
  open_household_saving_eq (macroBFlows p s)

/-- 一期更新。 -/
def macroBStep (p : MacroBParams) (s : MacroState) : MacroState :=
  let f := macroBFlows p s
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
def macroBPath (p : MacroBParams) (s0 : MacroState) : ℕ → MacroState
  | 0 => s0
  | n + 1 => macroBStep p (macroBPath p s0 n)

/-- 路径不变量：银行资产负债表逐期平衡。 -/
theorem macroBPath_balanced (p : MacroBParams) (s0 : MacroState) (n : ℕ) :
    (macroBPath p s0 n).loans + (macroBPath p s0 n).billsB
      + (macroBPath p s0 n).reserves + (macroBPath p s0 n).foreignAssets
      = (macroBPath p s0 n).deposits + (macroBPath p s0 n).equity :=
  (macroBPath p s0 n).bankIdentity

/-- 路径上每一期都满足部门平衡。 -/
theorem macroBPath_sectoral (p : MacroBParams) (s0 : MacroState) (n : ℕ) :
    openHouseholdSaving (macroBFlows p (macroBPath p s0 n))
      = (macroBFlows p (macroBPath p s0 n)).dLoans
        + (macroBFlows p (macroBPath p s0 n)).deficit
        + nfaChange (macroBFlows p (macroBPath p s0 n))
        - (macroBFlows p (macroBPath p s0 n)).dEquity :=
  macroB_sectoral_balance p (macroBPath p s0 n)

end Sfc
