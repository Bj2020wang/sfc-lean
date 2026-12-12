import Sfc.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# SIM 风格的交易矩阵：会计闭合的机器验证

三个部门：0 = 家庭 H，1 = 企业 F，2 = 政府 G。
四个 flow：0 = 工资 W，1 = 税收 T，2 = 消费 C，3 = 政府支出 Gsp。

每个 flow 在各 sector 间的净额之和为零：
工资：H +W，F −W；税收：H −T，G +T；
消费：H −C，F +C；政府支出：F +G，G −G。

这个文件演示：经济模型的"会计闭合"可以写成定理，由 Lean 检查。
-/

namespace Sfc

/-- SIM 交易矩阵的取值：行 = flow，列 = sector。 -/
def simVal (w t c g : ℚ) (f : Fin 4) (s : Fin 3) : ℚ :=
  if f = 0 ∧ s = 0 then w
  else if f = 0 ∧ s = 1 then -w
  else if f = 1 ∧ s = 0 then -t
  else if f = 1 ∧ s = 2 then t
  else if f = 2 ∧ s = 0 then -c
  else if f = 2 ∧ s = 1 then c
  else if f = 3 ∧ s = 1 then g
  else if f = 3 ∧ s = 2 then -g
  else 0

/-- 每个 flow 的行和为零（会计闭合）。 -/
theorem sim_balanced (w t c g : ℚ) (f : Fin 4) :
    ∑ s : Fin 3, simVal w t c g f s = 0 := by
  fin_cases f <;> simp [simVal, Fin.sum_univ_three]

/-- SIM 交易矩阵实例。 -/
def simMatrix (w t c g : ℚ) : TMatrix 4 3 where
  val := simVal w t c g
  balanced := sim_balanced w t c g

/-- SIM 一期：家庭货币存量按"工资 − 税收 − 消费"演化。 -/
structure SIMState where
  w : ℚ
  t : ℚ
  c : ℚ
  g : ℚ
  hOpen : ℚ
  hClose : ℚ
  h_update : hClose = hOpen + (w - t - c)

/-- 三部门净贷出之和为零（SIM 版的部门预算恒等式）。 -/
theorem sim_budget_identity (s : SIMState) :
    (s.hClose - s.hOpen) + (s.c + s.g - s.w) + (s.t - s.g) = 0 := by
  rw [s.h_update]
  ring

/-- SIM 的参数：政府支出、税收、边际消费倾向、财富效应。 -/
structure SIMParams where
  g : ℚ
  t : ℚ
  α1 : ℚ
  α2 : ℚ

/-- 一期开始时的状态：上一期产出与期末货币存量。 -/
structure SIMSnap where
  yPrev : ℚ
  hPrev : ℚ

/-- 一期的结果：消费、产出、期末货币存量。 -/
structure SIMStep where
  c : ℚ
  y : ℚ
  h : ℚ

/-- 行为方程：消费 = α1·(上期可支配收入) + α2·(上期货币存量)；
产出由需求决定：Y = C + G；货币存量按 Y − T − C 演化。 -/
def simStep (p : SIMParams) (s : SIMSnap) : SIMStep :=
  let c := p.α1 * (s.yPrev - p.t) + p.α2 * s.hPrev
  let y := c + p.g
  let h := s.hPrev + (y - p.t - c)
  ⟨c, y, h⟩

/-- 每期三部门净贷出之和为零（含行为方程的会计恒等式）。 -/
theorem simStep_balanced (p : SIMParams) (s : SIMSnap) :
    (simStep p s).h - s.hPrev + (p.t - p.g)
      + ((simStep p s).c + p.g - (simStep p s).y) = 0 := by
  simp only [simStep]
  ring

/-- 把一期结果转成下一期的初始状态。 -/
def SIMStep.next (st : SIMStep) : SIMSnap :=
  { yPrev := st.y
    hPrev := st.h }

/-- 从初始状态出发，逐期演化（递归）。 -/
def simPath (p : SIMParams) (s0 : SIMSnap) : ℕ → SIMSnap
  | 0 => s0
  | n + 1 => SIMStep.next (simStep p (simPath p s0 n))

/-- 稳态（固定点）：一步之后状态完全不变。 -/
def IsSteady (p : SIMParams) (s : SIMSnap) : Prop :=
  (simStep p s).y = s.yPrev ∧ (simStep p s).h = s.hPrev

/-- 一步之后货币存量的变化：恰好等于政府赤字 G − T。 -/
lemma simStep_dh (p : SIMParams) (s : SIMSnap) :
    (simStep p s).h - s.hPrev = p.g - p.t := by
  simp only [simStep]
  ring

/-- 一步之后产出的变化。 -/
lemma simStep_dy (p : SIMParams) (s : SIMSnap) :
    (simStep p s).y - s.yPrev
      = -((1 - p.α1) * (s.yPrev - p.t) - p.α2 * s.hPrev) + (p.g - p.t) := by
  simp only [simStep]
  ring

/-- 稳态的充要条件：预算平衡 G = T，且 (1−α1)(Y−T) = α2H。
直观含义：G ≠ T 时货币存量每期净增（或净减），不可能停在任何固定点。 -/
theorem steady_iff (p : SIMParams) (s : SIMSnap) :
    IsSteady p s ↔
      (1 - p.α1) * (s.yPrev - p.t) = p.α2 * s.hPrev ∧ p.t = p.g := by
  constructor
  · rintro ⟨h1, h2⟩
    have dhy : (simStep p s).y - s.yPrev = 0 := by rw [h1]; ring
    have dhh : (simStep p s).h - s.hPrev = 0 := by rw [h2]; ring
    rw [simStep_dy] at dhy
    rw [simStep_dh] at dhh
    constructor
    · linarith [dhh, dhy]
    · linarith [dhh]
  · rintro ⟨hA, hgt⟩
    have hy0 : (simStep p s).y - s.yPrev = 0 := by
      rw [simStep_dy]
      rw [sub_eq_zero.mpr hA]
      rw [hgt]
      ring
    have hh0 : (simStep p s).h - s.hPrev = 0 := by
      rw [simStep_dh]
      rw [hgt]
      ring
    exact ⟨sub_eq_zero.mp hy0, sub_eq_zero.mp hh0⟩

/-! ## 收敛性：G = T 时从任意初值出发的几何收敛 -/

/-- G = T 时，货币存量逐期恒定。 -/
lemma simPath_h_const (p : SIMParams) (s0 : SIMSnap) (hgt : p.t = p.g) :
    ∀ n : ℕ, (simPath p s0 n).hPrev = s0.hPrev := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      have hstep : (simStep p (simPath p s0 n)).h = (simPath p s0 n).hPrev := by
        simp only [simStep, hgt]
        ring
      show (simStep p (simPath p s0 n)).h = s0.hPrev
      rw [hstep, ih]

/-- 一期的产出偏离演化：u(n+1) = α1·u(n) + α2·H0。 -/
lemma simPath_y_step (p : SIMParams) (s0 : SIMSnap) (hgt : p.t = p.g) (n : ℕ) :
    (simPath p s0 (n + 1)).yPrev - p.t
      = p.α1 * ((simPath p s0 n).yPrev - p.t) + p.α2 * s0.hPrev := by
  have hh := simPath_h_const p s0 hgt n
  show (simStep p (simPath p s0 n)).y - p.t
      = p.α1 * ((simPath p s0 n).yPrev - p.t) + p.α2 * s0.hPrev
  simp only [simStep]
  rw [hh, hgt]
  ring

/-- 偏离指标：D(n) = (1−α1)·(y(n) − T) − α2·H0。 -/
def simGap (p : SIMParams) (s0 : SIMSnap) (n : ℕ) : ℚ :=
  (1 - p.α1) * ((simPath p s0 n).yPrev - p.t) - p.α2 * s0.hPrev

/-- D(n+1) = α1·D(n)：偏离按 α1 等比收缩或放大。 -/
lemma simGap_succ (p : SIMParams) (s0 : SIMSnap) (hgt : p.t = p.g) (n : ℕ) :
    simGap p s0 (n + 1) = p.α1 * simGap p s0 n := by
  unfold simGap
  rw [simPath_y_step p s0 hgt n]
  ring

/-- 闭式解：D(n) = α1^n · D(0)。 -/
lemma simGap_pow (p : SIMParams) (s0 : SIMSnap) (hgt : p.t = p.g) (n : ℕ) :
    simGap p s0 n = p.α1 ^ n * simGap p s0 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [simGap_succ p s0 hgt n, ih, pow_succ]
      ring

/-- 推论：α1 = 0 时，从第二期起偏离归零（有限步收敛的极端情形）。 -/
theorem simGap_zero_of_alpha1_zero (p : SIMParams) (s0 : SIMSnap)
    (hgt : p.t = p.g) (hα : p.α1 = 0) (n : ℕ) :
    simGap p s0 (n + 1) = 0 := by
  rw [simGap_pow p s0 hgt (n + 1), hα]
  simp [pow_succ]

open Filter in
/-- 正式的极限陈述：预算平衡且 |α1| < 1 时，偏离 D(n) 收敛到 0。
   由于 D(n) = (1−α1)(Y(n) − T) − α2·H0，这等价于 Y(n) 收敛到稳态值。 -/
theorem simGap_tendsto_zero (p : SIMParams) (s0 : SIMSnap)
    (hgt : p.t = p.g) (hα : |p.α1| < 1) :
    Tendsto (fun n : ℕ => simGap p s0 n) atTop (nhds 0) := by
  have hpow : Tendsto (fun n : ℕ => p.α1 ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_iff.mpr hα
  have hmul : Tendsto (fun n : ℕ => p.α1 ^ n * simGap p s0 0) atTop
      (nhds (0 * simGap p s0 0)) :=
    hpow.mul tendsto_const_nhds
  have hfun : (fun n : ℕ => p.α1 ^ n * simGap p s0 0) = fun n : ℕ => simGap p s0 n := by
    funext n
    rw [simGap_pow p s0 hgt n]
  simpa [hfun, zero_mul] using hmul

end Sfc
