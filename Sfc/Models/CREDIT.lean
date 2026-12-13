import Sfc.Models.BANK
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# 银行信贷周期

两态模型：繁荣期放贷、萧条期核销。

- 状态：贷款 L、权益 E，杠杆率 Λ = L / E；
- 繁荣：L' = L + γ·E（按资本放贷），E' = E + m·L（利差 m 留存利润）；
- 萧条：L' = (1−δ)·L，E' = E − δ·L（核销 δ 比例的贷款，损失由资本吸收）。

核心结论：
1. 繁荣期贷款扩张（γ > 0 时 L 上升）；
2. 繁荣期杠杆上升 ⟺ γ·E² > m·L²，即放贷越激进、利差越小，杠杆越容易攀升；
3. 萧条期核销：安全银行（L < E）杠杆下降，过度杠杆银行（L > E）杠杆上升——
   "损失由资本吸收"对高杠杆银行是放大器。
-/

namespace Sfc

/-- 银行信贷状态：贷款与权益。 -/
structure CreditState where
  loans : ℚ
  equity : ℚ

/-- 杠杆率 Λ = L / E。 -/
def leverage (s : CreditState) : ℚ :=
  s.loans / s.equity

/-- 繁荣期：按资本放贷 γ·E，利差收益 m·L 留存。 -/
def boomStep (γ m : ℚ) (s : CreditState) : CreditState :=
  { loans := s.loans + γ * s.equity
    equity := s.equity + m * s.loans }

/-- 萧条期：核销 δ·L，贷款与权益同时减少。 -/
def bustStep (δ : ℚ) (s : CreditState) : CreditState :=
  { loans := s.loans - δ * s.loans
    equity := s.equity - δ * s.loans }

/-- 繁荣期贷款扩张：资本为正、放贷系数为正时，贷款增加。 -/
theorem boom_loans_up (γ m : ℚ) (s : CreditState)
    (hγ : 0 < γ) (he : 0 < s.equity) :
    (boomStep γ m s).loans > s.loans := by
  simp only [boomStep]
  nlinarith [hγ, he]

/-- 繁荣期杠杆上升的充要条件：γ·E² > m·L²。 -/
theorem boom_leverage_up_iff (γ m : ℚ) (s : CreditState)
    (he : 0 < s.equity) (hden : 0 < s.equity + m * s.loans) :
    leverage (boomStep γ m s) > leverage s
      ↔ γ * s.equity ^ 2 > m * s.loans ^ 2 := by
  simp only [leverage, boomStep]
  have hd : 0 < s.equity + s.loans * m := by simpa [mul_comm] using hden
  constructor
  · intro h
    field_simp at h
    nlinarith [he, hd, h]
  · intro h
    field_simp
    nlinarith [he, hd, h]

/-- 安全银行（L < E）在萧条核销后，杠杆下降。 -/
theorem bust_leverage_down (δ : ℚ) (s : CreditState)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hL : 0 < s.loans) (he : 0 < s.equity)
    (hLE : s.loans < s.equity) (hden : 0 < s.equity - δ * s.loans) :
    leverage (bustStep δ s) < leverage s := by
  simp only [leverage, bustStep]
  have hd : 0 < s.equity - s.loans * δ := by simpa [mul_comm] using hden
  field_simp
  nlinarith [hδ0, hL, he, hLE, hd]

/-- 过度杠杆银行（E < L）在萧条核销后，杠杆反而上升——损失被杠杆放大。 -/
theorem bust_leverage_up (δ : ℚ) (s : CreditState)
    (hδ0 : 0 < δ) (hL : 0 < s.loans) (he : 0 < s.equity)
    (hEL : s.equity < s.loans) (hden : 0 < s.equity - δ * s.loans) :
    leverage (bustStep δ s) > leverage s := by
  simp only [leverage, bustStep]
  have hd : 0 < s.equity - s.loans * δ := by simpa [mul_comm] using hden
  field_simp
  nlinarith [hδ0, hL, he, hEL, hd]

/-! ## 多期路径：阈值触发繁荣/萧条切换 -/

/-- 阈值规则：杠杆率不高于 thr 时放贷（繁荣），否则核销（萧条）。 -/
def creditStep (γ m δ thr : ℚ) (s : CreditState) : CreditState :=
  if leverage s ≤ thr then boomStep γ m s else bustStep δ s

/-- 繁荣分支。 -/
theorem creditStep_boom (γ m δ thr : ℚ) (s : CreditState)
    (h : leverage s ≤ thr) : creditStep γ m δ thr s = boomStep γ m s := by
  unfold creditStep
  rw [if_pos h]

/-- 萧条分支。 -/
theorem creditStep_bust (γ m δ thr : ℚ) (s : CreditState)
    (h : thr < leverage s) : creditStep γ m δ thr s = bustStep δ s := by
  unfold creditStep
  rw [if_neg (not_le.mpr h)]

/-- 逐期路径。 -/
def creditPath (γ m δ thr : ℚ) (s0 : CreditState) : ℕ → CreditState
  | 0 => s0
  | n + 1 => creditStep γ m δ thr (creditPath γ m δ thr s0 n)

/-- 路径不变量：只要每次核销都有资本覆盖（E > δ·L），贷款与权益在路径上始终为正。 -/
theorem creditPath_positive (γ m δ thr : ℚ) (s0 : CreditState)
    (hγ : 0 < γ) (hm : 0 < m) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hL0 : 0 < s0.loans) (hE0 : 0 < s0.equity)
    (hguard : ∀ n : ℕ,
      ¬ leverage (creditPath γ m δ thr s0 n) ≤ thr →
      0 < (creditPath γ m δ thr s0 n).equity - δ * (creditPath γ m δ thr s0 n).loans) :
    ∀ n : ℕ,
      0 < (creditPath γ m δ thr s0 n).loans ∧ 0 < (creditPath γ m δ thr s0 n).equity := by
  intro n
  induction n with
  | zero => exact ⟨hL0, hE0⟩
  | succ n ih =>
      by_cases h : leverage (creditPath γ m δ thr s0 n) ≤ thr
      · have hb : creditStep γ m δ thr (creditPath γ m δ thr s0 n)
            = boomStep γ m (creditPath γ m δ thr s0 n) :=
          creditStep_boom γ m δ thr _ h
        rw [creditPath, hb]
        simp only [boomStep]
        constructor
        · nlinarith [hγ, ih.1, ih.2]
        · nlinarith [hm, ih.1, ih.2]
      · have hb : creditStep γ m δ thr (creditPath γ m δ thr s0 n)
            = bustStep δ (creditPath γ m δ thr s0 n) :=
          creditStep_bust γ m δ thr _ (lt_of_not_ge h)
        rw [creditPath, hb]
        simp only [bustStep]
        have hg := hguard n h
        constructor
        · nlinarith [hδ0, hδ1, ih.1]
        · simpa using hg

/-! ## 政策干预：资本注入与逆周期资本缓冲 -/

/-- 政府注资 Δ：贷款不变、权益增加。 -/
def injectCapital (Δ : ℚ) (s : CreditState) : CreditState :=
  { loans := s.loans, equity := s.equity + Δ }

/-- 注资降低杠杆率。 -/
theorem inject_lowers_leverage (Δ : ℚ) (s : CreditState)
    (hL : 0 < s.loans) (he : 0 < s.equity) (hΔ : 0 < Δ) :
    leverage (injectCapital Δ s) < leverage s := by
  simp only [leverage, injectCapital]
  field_simp
  nlinarith [hL, he, hΔ]

/-- 足够大的注资可以把杠杆压回任意目标 thr 之下（资本重组总是可行的）。 -/
theorem inject_can_restore (s : CreditState) (thr : ℚ)
    (hL : 0 < s.loans) (he : 0 < s.equity) (hthr : 0 < thr) :
    ∃ Δ : ℚ, 0 < Δ ∧ leverage (injectCapital Δ s) ≤ thr := by
  refine ⟨s.loans / thr, by positivity, ?_⟩
  simp only [leverage, injectCapital]
  have hpos : 0 < s.equity + s.loans / thr := by positivity
  rw [div_le_iff₀ hpos]
  have hsplit : thr * (s.equity + s.loans / thr) = thr * s.equity + s.loans := by
    field_simp [hthr.ne']
  rw [hsplit]
  nlinarith [he, hthr]

/-- 注资之后，若杠杆降到阈值以下，信贷将重启（回到繁荣分支）。 -/
theorem rescue_restores_boom (γ m δ thr : ℚ) (s : CreditState)
    (hL : 0 < s.loans) (he : 0 < s.equity) (hthr : 0 < thr) :
    ∃ Δ : ℚ, 0 < Δ ∧
      creditStep γ m δ thr (injectCapital Δ s)
        = boomStep γ m (injectCapital Δ s) := by
  obtain ⟨Δ, hΔ, hlev⟩ := inject_can_restore s thr hL he hthr
  exact ⟨Δ, hΔ, creditStep_boom γ m δ thr _ hlev⟩

/-- 逆周期资本缓冲 κ：繁荣期的放贷系数从 γ 降到 γ − κ。 -/
def boomStepBuffered (γ κ m : ℚ) (s : CreditState) : CreditState :=
  { loans := s.loans + (γ - κ) * s.equity
    equity := s.equity + m * s.loans }

/-- 缓冲不低于放贷系数时，信贷停止扩张。 -/
theorem buffer_stops_lending (γ κ m : ℚ) (s : CreditState)
    (h : κ ≥ γ) (he : 0 < s.equity) :
    (boomStepBuffered γ κ m s).loans ≤ s.loans := by
  simp only [boomStepBuffered]
  nlinarith [h, he]

/-- 缓冲越大，繁荣之后的杠杆越低。 -/
theorem higher_buffer_lowers_leverage (γ κ κ' m : ℚ) (s : CreditState)
    (hκ : κ' > κ) (he : 0 < s.equity) (hden : 0 < s.equity + m * s.loans) :
    leverage (boomStepBuffered γ κ' m s) < leverage (boomStepBuffered γ κ m s) := by
  simp only [leverage, boomStepBuffered]
  exact div_lt_div_of_pos_right (by nlinarith [hκ, he]) hden

end Sfc
