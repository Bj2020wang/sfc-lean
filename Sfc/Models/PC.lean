import Sfc.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# PC 模型：货币 + 债券（资产组合选择）

三个部门：家庭 H、企业 F、政府 G；两种金融工具：货币 H_money、政府债券 B。

- 政府支出 G、税收 T、债券利率 r；
- 家庭收入 = 产出 Y（工资）+ 债券利息 r·B − 税收 T；
- 家庭净储蓄在货币与债券之间分配：λ 部分买债券，(1−λ) 部分留货币；
- 消费行为：C = α1·YD + α2·H，其中 YD 为可支配收入（含利息）。

会计结构（本文件已验证）：
  家庭净贷出 ΔH + ΔB
+ 政府净贷出 (T − G − r·B)
+ 企业净贷出 (C + G − Y) = 0
-/

namespace Sfc

/-- PC 模型参数。 -/
structure PCParams where
  g : ℚ
  t : ℚ
  r : ℚ
  α1 : ℚ
  α2 : ℚ
  lam : ℚ

/-- 一期开始时的状态。 -/
structure PCSnap where
  yPrev : ℚ
  hPrev : ℚ
  bPrev : ℚ

/-- 一期的结果：可支配收入、消费、产出、期末货币、期末债券。 -/
structure PCStep where
  yd : ℚ
  c : ℚ
  y : ℚ
  h : ℚ
  b : ℚ

/-- 给定消费 c 的一期演化（会计层，不涉及消费行为）。 -/
def pcStepWith (p : PCParams) (s : PCSnap) (c : ℚ) : PCStep :=
  let y := c + p.g
  let yd := y - p.t + p.r * s.bPrev
  let sv := yd - c
  ⟨yd, c, y, s.hPrev + (1 - p.lam) * sv, s.bPrev + p.lam * sv⟩

/-- 会计恒等式：家庭净贷出 + 政府净贷出 + 企业净贷出 = 0。
对任意消费水平 c 都成立（纯核算，不依赖行为方程）。 -/
theorem pcStepWith_balanced (p : PCParams) (s : PCSnap) (c : ℚ) :
    ((pcStepWith p s c).h - s.hPrev) + ((pcStepWith p s c).b - s.bPrev)
      + (p.t - p.g - p.r * s.bPrev)
      + ((pcStepWith p s c).c + p.g - (pcStepWith p s c).y) = 0 := by
  simp only [pcStepWith]
  ring

/-- 消费行为：C = α1·YD + α2·H（YD 含利息收入）。
求解 YD = (C + G − T + r·B)，可得闭式。 -/
def pcConsumption (p : PCParams) (s : PCSnap) : ℚ :=
  (p.α1 * (p.g - p.t + p.r * s.bPrev) + p.α2 * s.hPrev) / (1 - p.α1)

/-- 完整一期：把行为方程代入核算层。 -/
def pcStep (p : PCParams) (s : PCSnap) : PCStep :=
  pcStepWith p s (pcConsumption p s)

/-- 行为方程自洽性：pcStep 的消费恰好等于 α1·YD + α2·H。 -/
theorem pcStep_consumption_eq (p : PCParams) (s : PCSnap) (hα : p.α1 ≠ 1) :
    (pcStep p s).c = p.α1 * (pcStep p s).yd + p.α2 * s.hPrev := by
  unfold pcStep pcConsumption pcStepWith
  simp only
  have hden : (1 - p.α1) ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
  field_simp [hden]
  ring

/-- 把一期结果转成下一期初始状态。 -/
def PCStep.next (st : PCStep) : PCSnap :=
  { yPrev := st.y
    hPrev := st.h
    bPrev := st.b }

/-- 从初始状态出发逐期演化。 -/
def pcPath (p : PCParams) (s0 : PCSnap) : ℕ → PCSnap
  | 0 => s0
  | n + 1 => PCStep.next (pcStep p (pcPath p s0 n))

/-! ## PC 稳态 -/

/-- PC 稳态：一步之后 y、h、b 都不变。 -/
def IsSteadyPC (p : PCParams) (s : PCSnap) : Prop :=
  (pcStep p s).y = s.yPrev ∧ (pcStep p s).h = s.hPrev ∧ (pcStep p s).b = s.bPrev

/-- 定义：Y = C + G。 -/
lemma pcStep_y_eq (p : PCParams) (s : PCSnap) :
    (pcStep p s).y = (pcStep p s).c + p.g := by
  simp [pcStep, pcStepWith]

/-- 定义：YD = C + G − T + r·B。 -/
lemma pcStep_yd_eq (p : PCParams) (s : PCSnap) :
    (pcStep p s).yd = (pcStep p s).c + p.g - p.t + p.r * s.bPrev := by
  simp [pcStep, pcStepWith]

/-- 货币变化 = (1−λ)·(G − T + r·B)。 -/
lemma pcStep_h_sub (p : PCParams) (s : PCSnap) :
    (pcStep p s).h - s.hPrev
      = (1 - p.lam) * (p.g - p.t + p.r * s.bPrev) := by
  simp only [pcStep, pcStepWith]
  ring

/-- 债券变化 = λ·(G − T + r·B)。 -/
lemma pcStep_b_sub (p : PCParams) (s : PCSnap) :
    (pcStep p s).b - s.bPrev
      = p.lam * (p.g - p.t + p.r * s.bPrev) := by
  simp only [pcStep, pcStepWith]
  ring

/-- PC 稳态的充要条件（0 < λ < 1、α1 ≠ 1）：
    预算含息平衡 T = G + r·B，且消费函数与财富自洽 (1−α1)(Y−G) = α2·H。
直观含义：G + r·B > T 时货币与债券持续累积，无法静止。 -/
theorem pcSteady_iff (p : PCParams) (s : PCSnap)
    (hα : p.α1 ≠ 1) (hlam0 : p.lam ≠ 0) (hlam1 : p.lam ≠ 1) :
    IsSteadyPC p s ↔
      (p.t = p.g + p.r * s.bPrev) ∧
      ((1 - p.α1) * (s.yPrev - p.g) = p.α2 * s.hPrev) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hbs := pcStep_b_sub p s
    have hb0 : (pcStep p s).b - s.bPrev = 0 := by rw [h3]; ring
    rw [hbs] at hb0
    have hX : p.g - p.t + p.r * s.bPrev = 0 :=
      (mul_eq_zero.mp hb0).resolve_left hlam0
    have ht : p.t = p.g + p.r * s.bPrev := by linarith
    have hy := pcStep_y_eq p s
    have hc : (pcStep p s).c = s.yPrev - p.g := by linarith [h1, hy]
    have hyd := pcStep_yd_eq p s
    have hydc : (pcStep p s).yd = (pcStep p s).c := by linarith
    have hbeh := pcStep_consumption_eq p s hα
    rw [hydc] at hbeh
    have hmul : (1 - p.α1) * (pcStep p s).c = p.α2 * s.hPrev := by
      linarith [hbeh]
    constructor
    · exact ht
    · simpa [hc] using hmul
  · rintro ⟨ht, hgap⟩
    have hX : p.g - p.t + p.r * s.bPrev = 0 := by linarith
    have hsubh := pcStep_h_sub p s
    have hsubb := pcStep_b_sub p s
    have hdh : (pcStep p s).h = s.hPrev := by
      have : (pcStep p s).h - s.hPrev = 0 := by rw [hsubh, hX]; ring
      exact sub_eq_zero.mp this
    have hdb : (pcStep p s).b = s.bPrev := by
      have : (pcStep p s).b - s.bPrev = 0 := by rw [hsubb, hX]; ring
      exact sub_eq_zero.mp this
    have hyd := pcStep_yd_eq p s
    have hydc : (pcStep p s).yd = (pcStep p s).c := by linarith
    have hbeh := pcStep_consumption_eq p s hα
    rw [hydc] at hbeh
    have hden : (1 - p.α1) ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
    have hc1 : (1 - p.α1) * (pcStep p s).c = p.α2 * s.hPrev := by
      linarith [hbeh]
    have hc2 : (1 - p.α1) * (pcStep p s).c
        = (1 - p.α1) * (s.yPrev - p.g) := by
      linarith [hc1, hgap]
    have hc : (pcStep p s).c = s.yPrev - p.g :=
      mul_left_cancel₀ hden hc2
    have hy := pcStep_y_eq p s
    exact ⟨by rw [hy, hc]; ring, hdh, hdb⟩

/-! ## 融资恒等式与路径层 -/

/-- 政府融资恒等式：ΔH + ΔB = G + r·B − T（赤字由货币与债券共同融资）。 -/
theorem pcStepWith_financing (p : PCParams) (s : PCSnap) (c : ℚ) :
    ((pcStepWith p s c).h - s.hPrev) + ((pcStepWith p s c).b - s.bPrev)
      = p.g + p.r * s.bPrev - p.t := by
  simp only [pcStepWith]
  ring

/-- 带行为方程的融资恒等式。 -/
theorem pcStep_financing (p : PCParams) (s : PCSnap) :
    ((pcStep p s).h - s.hPrev) + ((pcStep p s).b - s.bPrev)
      = p.g + p.r * s.bPrev - p.t :=
  pcStepWith_financing p s (pcConsumption p s)

/-- 路径中每一期的会计恒等式。 -/
theorem pcPath_balanced (p : PCParams) (s0 : PCSnap) (n : ℕ) :
    ((pcStep p (pcPath p s0 n)).h - (pcPath p s0 n).hPrev)
    + ((pcStep p (pcPath p s0 n)).b - (pcPath p s0 n).bPrev)
    + (p.t - p.g - p.r * (pcPath p s0 n).bPrev)
    + ((pcStep p (pcPath p s0 n)).c + p.g - (pcStep p (pcPath p s0 n)).y) = 0 :=
  pcStepWith_balanced p (pcPath p s0 n) (pcConsumption p (pcPath p s0 n))

/-- 稳态沿路径保持不变：从不动的状态出发，永远不动。 -/
theorem pcPath_of_steady (p : PCParams) (s0 : PCSnap)
    (hs : IsSteadyPC p s0) : ∀ n : ℕ, pcPath p s0 n = s0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pcPath, ih]
      obtain ⟨h1, h2, h3⟩ := hs
      cases s0 with
      | mk y h b =>
          simp only [PCStep.next]
          rw [h1, h2, h3]

/-! ## 债券动态与稳定性 -/

/-- 债券迭代：b' = (1 + λ·r)·b + λ·(G − T)。 -/
lemma pcStep_b_eq (p : PCParams) (s : PCSnap) :
    (pcStep p s).b = (1 + p.lam * p.r) * s.bPrev + p.lam * (p.g - p.t) := by
  simp only [pcStep, pcStepWith]
  ring

/-- 债务缺口：r·B + (G − T)。稳态时它为零（r≠0 时 B* = (T−G)/r）。 -/
def pcBGap (p : PCParams) (s : PCSnap) : ℚ :=
  p.r * s.bPrev + (p.g - p.t)

/-- 缺口的迭代：乘上 (1 + λ·r)。 -/
lemma pcBGap_step (p : PCParams) (s : PCSnap) :
    pcBGap p (PCStep.next (pcStep p s)) = (1 + p.lam * p.r) * pcBGap p s := by
  unfold pcBGap PCStep.next
  rw [pcStep_b_eq]
  ring

/-- 闭式解：沿路径缺口 = 初值 × (1+λr)ⁿ。 -/
lemma pcBGap_path (p : PCParams) (s0 : PCSnap) (n : ℕ) :
    pcBGap p (pcPath p s0 n) = (1 + p.lam * p.r) ^ n * pcBGap p s0 := by
  induction n with
  | zero => simp [pcPath]
  | succ n ih =>
      rw [pcPath, pcBGap_step, ih, pow_succ]
      ring

open Filter in
/-- 稳定性结论：|1 + λ·r| < 1 时，债务缺口按几何速度收敛到零（债务趋于 B* = (T−G)/r）。
    注意：通常 λ>0、r>0 时 1+λr > 1，系统不稳定——这正是需要财政规则（税收随利息调整）的原因。 -/
theorem pcBGap_tendsto_zero (p : PCParams) (s0 : PCSnap)
    (h : |1 + p.lam * p.r| < 1) :
    Tendsto (fun n : ℕ => pcBGap p (pcPath p s0 n)) atTop (nhds 0) := by
  have hpow : Tendsto (fun n : ℕ => (1 + p.lam * p.r) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_iff.mpr h
  have hmul : Tendsto (fun n : ℕ => (1 + p.lam * p.r) ^ n * pcBGap p s0) atTop
      (nhds (0 * pcBGap p s0)) :=
    hpow.mul tendsto_const_nhds
  have hfun : (fun n : ℕ => (1 + p.lam * p.r) ^ n * pcBGap p s0)
      = fun n : ℕ => pcBGap p (pcPath p s0 n) := by
    funext n
    rw [pcBGap_path]
  simpa [hfun, zero_mul] using hmul

end Sfc
