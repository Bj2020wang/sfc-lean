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

/-! ## 长路径动态：国债缺口与稳态 -/

/-- 国债缺口：r·(B_h + B_b + B_cb) + (G − T)。稳态时为零。 -/
def macroBBillGap (p : MacroBParams) (s : MacroState) : ℚ :=
  p.rB * (s.billsH + s.billsB + s.billsCB) + (p.g - p.t)

/-- 缺口按 (1 + r) 演化：这是财政—债务动态的核心方程。 -/
theorem macroB_billGap_step (p : MacroBParams) (s : MacroState) :
    macroBBillGap p (macroBStep p s) = (1 + p.rB) * macroBBillGap p s := by
  simp only [macroBBillGap, macroBStep, macroBFlows, macroBGovDeficit]
  ring

/-- 缺口的闭式路径解：Gap(n) = (1+r)ⁿ · Gap(0)。 -/
theorem macroB_gap_pow (p : MacroBParams) (s0 : MacroState) (n : ℕ) :
    macroBBillGap p (macroBPath p s0 n) = (1 + p.rB) ^ n * macroBBillGap p s0 := by
  induction n with
  | zero => simp [macroBPath]
  | succ n ih =>
      rw [macroBPath, macroB_billGap_step, ih, pow_succ]
      ring

/-- 稳态沿路径保持：缺口为零时永远为零（长路径验证）。 -/
theorem macroB_gap_stays_zero (p : MacroBParams) (s0 : MacroState)
    (h0 : macroBBillGap p s0 = 0) (n : ℕ) :
    macroBBillGap p (macroBPath p s0 n) = 0 := by
  rw [macroB_gap_pow]
  rw [h0]
  ring

/-- 正缺口在 r > 0 时每期放大：财政失衡具有自我强化性。 -/
theorem macroB_gap_grows (p : MacroBParams) (s : MacroState)
    (hr : 0 < p.rB) (hg : 0 < macroBBillGap p s) :
    macroBBillGap p (macroBStep p s) > macroBBillGap p s := by
  rw [macroB_billGap_step]
  nlinarith [hr, hg]

/-- 负缺口同样每期放大（绝对值变大）。 -/
theorem macroB_gap_more_negative (p : MacroBParams) (s : MacroState)
    (hr : 0 < p.rB) (hg : macroBBillGap p s < 0) :
    macroBBillGap p (macroBStep p s) < macroBBillGap p s := by
  rw [macroB_billGap_step]
  nlinarith [hr, hg]

/-- 稳态债务的利率比较（无除法形式）：(T−G)·r < (T−G)·r'，
    等价于 Bh* = (T−G)/r 随利率上升而下降（T > G 时）。 -/
theorem steady_bills_decrease_with_rate (g t r r' : ℚ)
    (h : g < t) (hrr : r < r') :
    (t - g) * r < (t - g) * r' := by
  have hp : 0 < t - g := by linarith
  nlinarith [hp, hrr]

/-! ## 冲击级测试：一次性政府支出冲击的脉冲响应 -/

/-- 一次性支出冲击：本期 g 增加 Δ，之后恢复。 -/
def macroBShockParams (p : MacroBParams) (Δ : ℚ) : MacroBParams :=
  { g := p.g + Δ
    t := p.t
    rB := p.rB
    shareH := p.shareH
    ca := p.ca
    retain := p.retain
    α1 := p.α1
    α2 := p.α2 }

/-- 冲击路径：第 1 期用冲击参数，此后恢复基线参数。 -/
def macroBShockPath (p : MacroBParams) (Δ : ℚ) (s0 : MacroState) : ℕ → MacroState
  | 0 => s0
  | 1 => macroBStep (macroBShockParams p Δ) s0
  | n + 2 => macroBStep p (macroBShockPath p Δ s0 (n + 1))

/-- 冲击期之后（按基线参数衡量）的缺口：(1+r)·Gap₀ + r·Δ。 -/
lemma macroB_gap_step_shocked (p : MacroBParams) (Δ : ℚ) (s : MacroState) :
    macroBBillGap p (macroBStep (macroBShockParams p Δ) s)
      = (1 + p.rB) * macroBBillGap p s + p.rB * Δ := by
  simp only [macroBBillGap, macroBShockParams, macroBStep, macroBFlows, macroBGovDeficit]
  ring

/-- 冲击后的缺口闭式解：
    Gap(n) = (1+r)ⁿ·[(1+r)·Gap(0) + r·Δ]。 -/
theorem macroB_shock_gap (p : MacroBParams) (Δ : ℚ) (s0 : MacroState) (n : ℕ) :
    macroBBillGap p (macroBShockPath p Δ s0 (n + 1))
      = (1 + p.rB) ^ n * ((1 + p.rB) * macroBBillGap p s0 + p.rB * Δ) := by
  induction n with
  | zero =>
      simpa [macroBShockPath] using macroB_gap_step_shocked p Δ s0
  | succ n ih =>
      rw [macroBShockPath, macroB_billGap_step, ih, pow_succ]
      ring

/-- 脉冲响应：一次性 Δ 冲击使未来第 n 期缺口相对基线增加 r·Δ·(1+r)ⁿ。 -/
theorem shock_effect (p : MacroBParams) (Δ : ℚ) (s0 : MacroState) (n : ℕ) :
    macroBBillGap p (macroBShockPath p Δ s0 (n + 1))
      - macroBBillGap p (macroBPath p s0 (n + 1))
      = p.rB * Δ * (1 + p.rB) ^ n := by
  rw [macroB_shock_gap, macroB_gap_pow]
  ring

/-- 正冲击（Δ>0、r>0）使未来每一期缺口都高于基线。 -/
theorem shock_effect_positive (p : MacroBParams) (Δ : ℚ) (s0 : MacroState) (n : ℕ)
    (hr : 0 < p.rB) (hΔ : 0 < Δ) :
    0 < macroBBillGap p (macroBShockPath p Δ s0 (n + 1))
      - macroBBillGap p (macroBPath p s0 (n + 1)) := by
  rw [shock_effect]
  have h1 : 0 < 1 + p.rB := by linarith
  positivity

/-- 冲击效应逐期放大：effect(n+1) > effect(n)（r>0、Δ>0）。 -/
theorem shock_effect_grows (p : MacroBParams) (Δ : ℚ) (s0 : MacroState) (n : ℕ)
    (hr : 0 < p.rB) (hΔ : 0 < Δ) :
    p.rB * Δ * (1 + p.rB) ^ (n + 1) > p.rB * Δ * (1 + p.rB) ^ n := by
  rw [pow_succ]
  have h1 : 0 < 1 + p.rB := by linarith
  have hP : 0 < (1 + p.rB) ^ n := pow_pos h1 n
  have hpos : 0 < p.rB * Δ * (1 + p.rB) ^ n := by positivity
  have hprod : 0 < p.rB * Δ * (1 + p.rB) ^ n * p.rB := mul_pos hpos hr
  nlinarith [hprod]

/-! ## 冲击级测试：一次性税收冲击的脉冲响应 -/

/-- 一次性税收冲击：本期 t 增加 Δ，之后恢复。 -/
def macroBTaxShockParams (p : MacroBParams) (Δ : ℚ) : MacroBParams :=
  { g := p.g
    t := p.t + Δ
    rB := p.rB
    shareH := p.shareH
    ca := p.ca
    retain := p.retain
    α1 := p.α1
    α2 := p.α2 }

/-- 税收冲击路径：第 1 期用增税参数，此后恢复基线参数。 -/
def macroBTaxShockPath (p : MacroBParams) (Δ : ℚ) (s0 : MacroState) : ℕ → MacroState
  | 0 => s0
  | 1 => macroBStep (macroBTaxShockParams p Δ) s0
  | n + 2 => macroBStep p (macroBTaxShockPath p Δ s0 (n + 1))

/-- 增税冲击期的缺口：(1+r)·Gap₀ − r·Δ。 -/
lemma macroB_gap_step_tax_shocked (p : MacroBParams) (Δ : ℚ) (s : MacroState) :
    macroBBillGap p (macroBStep (macroBTaxShockParams p Δ) s)
      = (1 + p.rB) * macroBBillGap p s - p.rB * Δ := by
  simp only [macroBBillGap, macroBTaxShockParams, macroBStep, macroBFlows, macroBGovDeficit]
  ring

/-- 税收冲击的缺口闭式解：
    Gap(n) = (1+r)ⁿ·[(1+r)·Gap(0) − r·Δ]。 -/
theorem macroB_taxShock_gap (p : MacroBParams) (Δ : ℚ) (s0 : MacroState) (n : ℕ) :
    macroBBillGap p (macroBTaxShockPath p Δ s0 (n + 1))
      = (1 + p.rB) ^ n * ((1 + p.rB) * macroBBillGap p s0 - p.rB * Δ) := by
  induction n with
  | zero =>
      simpa [macroBTaxShockPath] using macroB_gap_step_tax_shocked p Δ s0
  | succ n ih =>
      rw [macroBTaxShockPath, macroB_billGap_step, ih, pow_succ]
      ring

/-- 增税脉冲响应：未来第 n 期缺口相对基线下降 r·Δ·(1+r)ⁿ。 -/
theorem taxShock_effect (p : MacroBParams) (Δ : ℚ) (s0 : MacroState) (n : ℕ) :
    macroBBillGap p (macroBTaxShockPath p Δ s0 (n + 1))
      - macroBBillGap p (macroBPath p s0 (n + 1))
      = -p.rB * Δ * (1 + p.rB) ^ n := by
  rw [macroB_taxShock_gap, macroB_gap_pow]
  ring

/-- 增税（Δ>0、r>0）使未来每一期缺口都低于基线。 -/
theorem taxShock_effect_negative (p : MacroBParams) (Δ : ℚ) (s0 : MacroState) (n : ℕ)
    (hr : 0 < p.rB) (hΔ : 0 < Δ) :
    macroBBillGap p (macroBTaxShockPath p Δ s0 (n + 1))
      - macroBBillGap p (macroBPath p s0 (n + 1)) < 0 := by
  rw [taxShock_effect]
  have h1 : 0 < 1 + p.rB := by linarith
  have hP : 0 < (1 + p.rB) ^ n := pow_pos h1 n
  have hprod : 0 < p.rB * Δ * (1 + p.rB) ^ n := by positivity
  nlinarith [hprod]

/-! ## 冲击级测试：永久支出冲击（与一次性冲击对照） -/

/-- 参数替换后缺口整体平移 Δ：Gap_{g+Δ} = Gap_g + Δ。 -/
lemma macroBBillGap_shockParams (p : MacroBParams) (Δ : ℚ) (s : MacroState) :
    macroBBillGap (macroBShockParams p Δ) s = macroBBillGap p s + Δ := by
  simp only [macroBBillGap, macroBShockParams]
  ring

/-- 永久支出冲击下的缺口路径（按基线参数衡量）：
    Gap(n) = (1+r)ⁿ·(Gap(0)+Δ) − Δ。 -/
theorem macroB_permanent_gap (p : MacroBParams) (Δ : ℚ) (s0 : MacroState) (n : ℕ) :
    macroBBillGap p (macroBPath (macroBShockParams p Δ) s0 n)
      = (1 + p.rB) ^ n * (macroBBillGap p s0 + Δ) - Δ := by
  have hq := macroB_gap_pow (macroBShockParams p Δ) s0 n
  have h1 : macroBBillGap p (macroBPath (macroBShockParams p Δ) s0 n)
      = macroBBillGap (macroBShockParams p Δ) (macroBPath (macroBShockParams p Δ) s0 n) - Δ := by
    rw [macroBBillGap_shockParams]
    ring
  rw [h1, hq, macroBBillGap_shockParams]
  simp only [macroBShockParams]

/-- 永久支出冲击的脉冲响应：Δ·[(1+r)ⁿ − 1]。 -/
theorem permanentShock_effect (p : MacroBParams) (Δ : ℚ) (s0 : MacroState) (n : ℕ) :
    macroBBillGap p (macroBPath (macroBShockParams p Δ) s0 n)
      - macroBBillGap p (macroBPath p s0 n)
      = Δ * ((1 + p.rB) ^ n - 1) := by
  rw [macroB_permanent_gap, macroB_gap_pow]
  ring

/-- 永久冲击的累积效应为正（r>0、Δ>0、n>0）。 -/
theorem permanentShock_effect_positive (p : MacroBParams) (Δ : ℚ) (s0 : MacroState) (n : ℕ)
    (hr : 0 < p.rB) (hΔ : 0 < Δ) (hn : 0 < n) :
    0 < macroBBillGap p (macroBPath (macroBShockParams p Δ) s0 n)
      - macroBBillGap p (macroBPath p s0 n) := by
  rw [permanentShock_effect]
  have h1 : 1 < 1 + p.rB := by linarith
  have hpow : 1 < (1 + p.rB) ^ n := one_lt_pow₀ h1 (Nat.ne_of_gt hn)
  have hpos : 0 < (1 + p.rB) ^ n - 1 := by linarith
  exact mul_pos hΔ hpos

end Sfc
