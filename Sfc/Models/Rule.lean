import Sfc.Models.PC

/-!
# 财政规则与债务稳定性

PC 模型在固定税收下，λ>0、r>0 时债务动态 b' = (1+λr)b + λ(G−T) 不稳定。
这里引入**税收随利息调整**的规则：

  T = t₀ + τ·(r·B)

于是政府储蓄（= 债券净发行）：

  S = G − T + r·B = G − t₀ + r·(1−τ)·B

债券动态变为：

  b' = (1 + λ·r·(1−τ))·b + λ·(G − t₀)

稳定性条件：|1 + λ·r·(1−τ)| < 1。
若取 τ = 1 + 1/(λr)，则一步到位归零——完全债务稳定规则。
-/

namespace Sfc

/-- 带财政规则的 PC 参数。 -/
structure PCParamsR where
  g : ℚ
  t0 : ℚ
  r : ℚ
  α1 : ℚ
  α2 : ℚ
  lam : ℚ
  tau : ℚ

/-- 税收规则：T = t₀ + τ·(r·B)。 -/
def ruleTax (p : PCParamsR) (s : PCSnap) : ℚ :=
  p.t0 + p.tau * (p.r * s.bPrev)

/-- 政府储蓄（= 债券与货币的净发行）：S = G − T + r·B。 -/
def ruleSaving (p : PCParamsR) (s : PCSnap) : ℚ :=
  p.g - ruleTax p s + p.r * s.bPrev

/-- 储蓄的显式形式：S = G − t₀ + r·(1−τ)·B。 -/
lemma ruleSaving_eq (p : PCParamsR) (s : PCSnap) :
    ruleSaving p s = p.g - p.t0 + p.r * (1 - p.tau) * s.bPrev := by
  unfold ruleSaving ruleTax
  ring

/-- 一期更新：债务按 λ 吸收储蓄，货币按 (1−λ) 吸收。 -/
def ruleStep (p : PCParamsR) (s : PCSnap) : PCSnap :=
  { yPrev := s.yPrev
    hPrev := s.hPrev + (1 - p.lam) * ruleSaving p s
    bPrev := s.bPrev + p.lam * ruleSaving p s }

/-- 债券动态：b' = (1 + λ·r·(1−τ))·b + λ·(G − t₀)。 -/
lemma ruleStep_b (p : PCParamsR) (s : PCSnap) :
    (ruleStep p s).bPrev
      = (1 + p.lam * p.r * (1 - p.tau)) * s.bPrev + p.lam * (p.g - p.t0) := by
  unfold ruleStep
  rw [ruleSaving_eq]
  ring

/-- 债务缺口：r·(1−τ)·B + (G − t₀)。稳态时为零。 -/
def ruleGap (p : PCParamsR) (s : PCSnap) : ℚ :=
  p.r * (1 - p.tau) * s.bPrev + (p.g - p.t0)

/-- 缺口迭代：乘上 (1 + λ·r·(1−τ))。 -/
lemma ruleGap_step (p : PCParamsR) (s : PCSnap) :
    ruleGap p (ruleStep p s)
      = (1 + p.lam * p.r * (1 - p.tau)) * ruleGap p s := by
  unfold ruleGap ruleStep
  rw [ruleSaving_eq]
  ring

/-- 逐期路径。 -/
def rulePath (p : PCParamsR) (s0 : PCSnap) : ℕ → PCSnap
  | 0 => s0
  | n + 1 => ruleStep p (rulePath p s0 n)

/-- 缺口闭式解：Gap(n) = (1+λr(1−τ))ⁿ · Gap(0)。 -/
lemma ruleGap_path (p : PCParamsR) (s0 : PCSnap) (n : ℕ) :
    ruleGap p (rulePath p s0 n)
      = (1 + p.lam * p.r * (1 - p.tau)) ^ n * ruleGap p s0 := by
  induction n with
  | zero => simp [rulePath]
  | succ n ih =>
      rw [rulePath, ruleGap_step, ih, pow_succ]
      ring

open Filter in
/-- 稳定性：|1 + λ·r·(1−τ)| < 1 时，债务缺口收敛到零，即 B → B* = (t₀−G)/(r(1−τ))。 -/
theorem ruleGap_tendsto_zero (p : PCParamsR) (s0 : PCSnap)
    (h : |1 + p.lam * p.r * (1 - p.tau)| < 1) :
    Tendsto (fun n : ℕ => ruleGap p (rulePath p s0 n)) atTop (nhds 0) := by
  have hpow : Tendsto (fun n : ℕ => (1 + p.lam * p.r * (1 - p.tau)) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_iff.mpr h
  have hmul : Tendsto
      (fun n : ℕ => (1 + p.lam * p.r * (1 - p.tau)) ^ n * ruleGap p s0) atTop
      (nhds (0 * ruleGap p s0)) :=
    hpow.mul tendsto_const_nhds
  have hfun : (fun n : ℕ => (1 + p.lam * p.r * (1 - p.tau)) ^ n * ruleGap p s0)
      = fun n : ℕ => ruleGap p (rulePath p s0 n) := by
    funext n
    rw [ruleGap_path]
  simpa [hfun, zero_mul] using hmul

/-- 完全债务稳定规则：τ = 1 + 1/(λr) 时，一期之后缺口归零。 -/
theorem ruleGap_one_step_zero (p : PCParamsR) (s0 : PCSnap)
    (hlr : p.lam * p.r ≠ 0) (htau : p.tau = 1 + 1 / (p.lam * p.r)) :
    ruleGap p (rulePath p s0 1) = 0 := by
  have hlam : p.lam ≠ 0 := fun h => hlr (by rw [h, zero_mul])
  have hr : p.r ≠ 0 := fun h => hlr (by rw [h, mul_zero])
  have hfac : 1 + p.lam * p.r * (1 - p.tau) = 0 := by
    rw [htau]
    field_simp [hlam, hr]
    ring
  rw [ruleGap_path]
  simp [hfac]

end Sfc
