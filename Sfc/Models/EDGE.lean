import Sfc.Models.MACROB
import Sfc.Models.CREDIT
import Sfc.Models.RESERVE
import Sfc.Models.PC
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# 边界情形审计

把参数取极端值时会发生什么：

1. PC 的资产组合参数 λ = 0 / λ = 1：某一类资产存量冻结；
2. 准备金率 ρ = 0：Lean 的除法约定给出能力为 0，必须显式排除；
3. 利率 r = 0：PC 稳态退化为预算平衡 T = G；
4. 消费倾向 α1 = 1：行为方程退化，一致性要求 α2·D = −(G+CA−T+r·B_h)。
-/

namespace Sfc

/-- λ = 0：储蓄不买债，国债存量不变。 -/
theorem pc_bills_const_of_lambda_zero (p : PCParams) (s : PCSnap)
    (h : p.lam = 0) : (pcStep p s).b = s.bPrev := by
  simp only [pcStep, pcStepWith, h, zero_mul, add_zero]

/-- λ = 1：储蓄全部买债，存款不变。 -/
theorem pc_deposits_const_of_lambda_one (p : PCParams) (s : PCSnap)
    (h : p.lam = 1) : (pcStep p s).h = s.hPrev := by
  simp only [pcStep, pcStepWith, h, sub_self, zero_mul, add_zero]

/-- ρ = 0：Lean 中除以零得 0，放贷能力退化为 −D——模型必须显式排除 ρ = 0。 -/
theorem capacity_of_rho_zero (R D : ℚ) : lendingCapacity 0 R D = -D := by
  simp [lendingCapacity]

/-- r = 0 时 PC 稳态退化：要求预算平衡 T = G。 -/
theorem pc_steady_tax_eq_spending_of_r_zero (p : PCParams) (s : PCSnap)
    (hα : p.α1 ≠ 1) (hlam0 : p.lam ≠ 0) (hlam1 : p.lam ≠ 1)
    (hr : p.r = 0) (hs : IsSteadyPC p s) : p.t = p.g := by
  have h := ((pcSteady_iff p s hα hlam0 hlam1).mp hs).1
  rw [hr] at h
  linarith

/-- α1 = 1 时消费行为退化：自洽条件 "C = 1·(C + X) + α2·D" 不再决定 C，
    只要求 α2·D = −X（X 为 G + CA − T + r·B_h）。 -/
theorem alpha1_one_degeneracy (X d c α2 : ℚ) :
    (c = 1 * (c + X) + α2 * d) ↔ α2 * d = -X := by
  constructor <;> intro h <;> linarith

end Sfc
