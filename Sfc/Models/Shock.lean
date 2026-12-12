import Sfc.Models.SIM
import Sfc.Models.PC

/-!
# 政策冲击：一次性政府支出增加

基线经济处于 SIM 稳态，本期政府支出临时增加 Δ，之后恢复。
验证三件事：
1. 当期产出乘数为 1（消费依赖上期收入）；
2. 当期货币存量增加 Δ；
3. 冲击后偏离按 α1 等比衰减，不会永久消失。
-/

namespace Sfc

/-- 一次性政府支出冲击：本期 G 增加 Δ。 -/
def simShock (p : SIMParams) (Δ : ℚ) : SIMParams :=
  { p with g := p.g + Δ }

/-- 冲击当期产出：Y' = Y* + Δ（短期乘数为 1）。 -/
theorem simShock_impact_y (p : SIMParams) (s : SIMSnap) (Δ : ℚ)
    (hs : IsSteady p s) :
    (simStep (simShock p Δ) s).y = s.yPrev + Δ := by
  have h1 := hs.1
  simp only [simShock, simStep] at h1 ⊢
  linarith

/-- 冲击当期货币存量：H' = H* + Δ。 -/
theorem simShock_impact_h (p : SIMParams) (s : SIMSnap) (Δ : ℚ)
    (hs : IsSteady p s) :
    (simStep (simShock p Δ) s).h = s.hPrev + Δ := by
  have h2 := hs.2
  have hgt := ((steady_iff p s).mp hs).2
  simp only [simShock, simStep] at h2 ⊢
  linarith

/-- 冲击后的偏离：D(0) = (1−α1−α2)·Δ。 -/
theorem simShock_gap (p : SIMParams) (s : SIMSnap) (Δ : ℚ)
    (hs : IsSteady p s) :
    simGap p (SIMStep.next (simStep (simShock p Δ) s)) 0
      = (1 - p.α1 - p.α2) * Δ := by
  have hg := (steady_iff p s).mp hs
  obtain ⟨hgap, _hgt⟩ := hg
  have hy := simShock_impact_y p s Δ hs
  have hh := simShock_impact_h p s Δ hs
  simp only [simGap, simPath, SIMStep.next]
  rw [hy, hh]
  nlinarith [hgap]

/-- 冲击后偏离的衰减：D(n) = α1ⁿ·(1−α1−α2)·Δ。 -/
theorem simShock_gap_decay (p : SIMParams) (s : SIMSnap) (Δ : ℚ)
    (hs : IsSteady p s) (n : ℕ) :
    simGap p (SIMStep.next (simStep (simShock p Δ) s)) n
      = p.α1 ^ n * ((1 - p.α1 - p.α2) * Δ) := by
  have hgt := ((steady_iff p s).mp hs).2
  rw [simGap_pow p _ hgt n, simShock_gap p s Δ hs]

/-! ## PC 模型的政府支出冲击 -/

/-- 一次性政府支出冲击（PC 版）：本期 G 增加 Δ。 -/
def pcShock (p : PCParams) (Δ : ℚ) : PCParams :=
  { p with g := p.g + Δ }

/-- 冲击当期家庭净储蓄 = Δ（稳态下 G + r·B = T，赤字全部转化为储蓄）。 -/
theorem pcShock_saving (p : PCParams) (s : PCSnap) (Δ : ℚ)
    (hs : IsSteadyPC p s) (hα : p.α1 ≠ 1) (hlam0 : p.lam ≠ 0) (hlam1 : p.lam ≠ 1) :
    (pcStep (pcShock p Δ) s).yd - (pcStep (pcShock p Δ) s).c = Δ := by
  have ht := ((pcSteady_iff p s hα hlam0 hlam1).mp hs).1
  unfold pcStep pcShock pcStepWith
  simp only
  linarith [ht]

/-- 冲击当期货币增加 (1−λ)·Δ。 -/
theorem pcShock_impact_h (p : PCParams) (s : PCSnap) (Δ : ℚ)
    (hs : IsSteadyPC p s) (hα : p.α1 ≠ 1) (hlam0 : p.lam ≠ 0) (hlam1 : p.lam ≠ 1) :
    (pcStep (pcShock p Δ) s).h = s.hPrev + (1 - p.lam) * Δ := by
  have ht := ((pcSteady_iff p s hα hlam0 hlam1).mp hs).1
  unfold pcStep pcShock pcStepWith
  simp only
  rw [ht]
  ring

/-- 冲击当期债券增加 λ·Δ。 -/
theorem pcShock_impact_b (p : PCParams) (s : PCSnap) (Δ : ℚ)
    (hs : IsSteadyPC p s) (hα : p.α1 ≠ 1) (hlam0 : p.lam ≠ 0) (hlam1 : p.lam ≠ 1) :
    (pcStep (pcShock p Δ) s).b = s.bPrev + p.lam * Δ := by
  have ht := ((pcSteady_iff p s hα hlam0 hlam1).mp hs).1
  unfold pcStep pcShock pcStepWith
  simp only
  rw [ht]
  ring

/-- 冲击当期产出：Y' = Y* + Δ/(1−α1)（PC 的当期乘数大于 1，因为消费同步响应）。 -/
theorem pcShock_impact_y (p : PCParams) (s : PCSnap) (Δ : ℚ)
    (hs : IsSteadyPC p s) (hα : p.α1 ≠ 1) (hlam0 : p.lam ≠ 0) (hlam1 : p.lam ≠ 1) :
    (pcStep (pcShock p Δ) s).y = s.yPrev + Δ / (1 - p.α1) := by
  have hst := (pcSteady_iff p s hα hlam0 hlam1).mp hs
  obtain ⟨ht, hgap⟩ := hst
  have hden : (1 - p.α1) ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
  unfold pcStep pcShock pcStepWith pcConsumption
  simp only
  field_simp [hden]
  rw [ht]
  ring_nf
  nlinarith [hgap]

end Sfc
