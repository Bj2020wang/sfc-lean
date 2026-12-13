import Sfc.Models.CREDIT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# 准备金约束与货币政策传导

银行持有准备金 R、存款 D，法定准备金率 ρ 要求：

  ρ · (D + Δ) ≤ R

放贷 Δ 创造等额存款，因此受准备金约束——最大放贷能力为：

  Δmax = R/ρ − D

已验证的传导链条：
1. 提高准备金率 ρ ⇒ 放贷能力下降；
2. 央行注入准备金 ΔR ⇒ 放贷能力增加 ΔR/ρ；
3. 公开市场回收准备金 ⇒ 放贷能力下降；
4. 放贷本身消耗能力：每放贷 Δ，能力恰好减少 Δ。
-/

namespace Sfc

/-- 法定准备金率约束下的最大放贷能力：Δmax = R/ρ − D。 -/
def lendingCapacity (ρ R D : ℚ) : ℚ :=
  R / ρ - D

/-- 放贷 Δ 后仍满足法定准备金要求 ⟺ Δ 不超过放贷能力。 -/
theorem reserve_constraint_iff (ρ R D Δ : ℚ) (hρ : 0 < ρ) :
    ρ * (D + Δ) ≤ R ↔ Δ ≤ lendingCapacity ρ R D := by
  constructor
  · intro h
    unfold lendingCapacity
    have h' : (D + Δ) * ρ ≤ R := by nlinarith [h]
    have hdiv : D + Δ ≤ R / ρ := by
      rw [le_div_iff₀ hρ]
      exact h'
    linarith
  · intro h
    unfold lendingCapacity at h
    have hR : ρ * (R / ρ) = R := by field_simp [hρ.ne']
    have h' : ρ * Δ ≤ ρ * (R / ρ - D) := mul_le_mul_of_nonneg_left h hρ.le
    rw [mul_sub, hR] at h'
    nlinarith

/-- 放贷消耗能力：每放贷 Δ，放贷能力恰好减少 Δ。 -/
theorem capacity_after_lending (ρ R D Δ : ℚ) :
    lendingCapacity ρ R (D + Δ) = lendingCapacity ρ R D - Δ := by
  unfold lendingCapacity
  ring

/-- 提高准备金率压缩放贷能力（R > 0、0 < ρ < ρ'）。 -/
theorem capacity_decreases_with_rho (ρ ρ' R D : ℚ)
    (hρ0 : 0 < ρ) (hρρ : ρ < ρ') (hR : 0 < R) :
    lendingCapacity ρ' R D < lendingCapacity ρ R D := by
  unfold lendingCapacity
  have hρ'0 : 0 < ρ' := lt_trans hρ0 hρρ
  field_simp
  nlinarith [hR, hρρ]

/-- 央行注入准备金 ΔR：放贷能力增加 ΔR/ρ。 -/
theorem reserve_injection_raises_capacity (ρ R D ΔR : ℚ) :
    lendingCapacity ρ (R + ΔR) D = lendingCapacity ρ R D + ΔR / ρ := by
  unfold lendingCapacity
  ring_nf

/-- 公开市场回收准备金 ΔR > 0：放贷能力下降。 -/
theorem open_market_contraction (ρ R D ΔR : ℚ)
    (hρ : 0 < ρ) (hΔ : 0 < ΔR) :
    lendingCapacity ρ (R - ΔR) D < lendingCapacity ρ R D := by
  have h := reserve_injection_raises_capacity ρ R D (-ΔR)
  have hneg : lendingCapacity ρ (R - ΔR) D = lendingCapacity ρ R D - ΔR / ρ := by
    simpa [sub_eq_add_neg, neg_div] using h
  rw [hneg]
  have hpos : 0 < ΔR / ρ := by positivity
  linarith

end Sfc
