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

end Sfc
