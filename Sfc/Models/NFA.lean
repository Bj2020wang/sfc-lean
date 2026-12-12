import Sfc.Models.OPEN
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# 净外国资产（NFA）的累积与两国镜像

开放经济里，经常账户顺差会累积为对外净资产：

  NFA'(t+1) = NFA(t) + CA(t)

两国模型的世界一致性要求（e 为汇率，外币折算本币）：

  本国 NFA（本币） + e × 外国 NFA（外币） = 0
  本国 CA（本币） + e × 外国 CA（外币） = 0

本文件证明：两条镜像条件在 NFA 累积中保持——世界净外部头寸恒为零。
-/

namespace Sfc

/-- 两国的净外国资产状态：home 为本币计价的对外净资产，foreign 为外币计价的对外净资产。 -/
structure NFAState where
  home : ℚ
  foreign : ℚ

/-- 一期累积：NFA' = NFA + CA。 -/
def nfaStep (e cha chf : ℚ) (s : NFAState) : NFAState :=
  { home := s.home + cha
    foreign := s.foreign + chf }

/-- 单期守恒：若期初世界净头寸为零、当期两国 CA 镜像平衡，则期末仍为零。 -/
theorem nfa_conservation (e cha chf : ℚ) (s : NFAState)
    (hs : s.home + e * s.foreign = 0)
    (hca : cha + e * chf = 0) :
    (nfaStep e cha chf s).home + e * (nfaStep e cha chf s).foreign = 0 := by
  simp only [nfaStep]
  linarith [hs, hca]

/-- 逐期路径。 -/
def nfaPath (e : ℚ) (caH caF : ℕ → ℚ) (s0 : NFAState) : ℕ → NFAState
  | 0 => s0
  | n + 1 => nfaStep e (caH n) (caF n) (nfaPath e caH caF s0 n)

/-- 世界守恒（路径版）：初始镜像 + 每期 CA 镜像 ⇒ 任意期世界净外部头寸为零。 -/
theorem nfaPath_mirror (e : ℚ) (caH caF : ℕ → ℚ) (s0 : NFAState)
    (h0 : s0.home + e * s0.foreign = 0)
    (hca : ∀ n : ℕ, caH n + e * caF n = 0) :
    ∀ n : ℕ, (nfaPath e caH caF s0 n).home + e * (nfaPath e caH caF s0 n).foreign = 0 := by
  intro n
  induction n with
  | zero => simpa [nfaPath] using h0
  | succ n ih =>
      simp only [nfaPath, nfaStep]
      have h := hca n
      linarith [ih, h]

/-- 贸易账户的镜像：本国 CA = X − M，外国的镜像为 M − X（同一货币，e = 1）。 -/
theorem open_ca_mirror (x m : ℚ) : (x - m) + (m - x) = 0 := by
  ring

/-- 含汇率折算的镜像：外国 CA 以外币计价时，取 CA_f = −(X−M)/e 即满足世界平衡（e ≠ 0）。 -/
theorem exchange_adjusted_mirror (e x m : ℚ) (he : e ≠ 0) :
    (x - m) + e * (-(x - m) / e) = 0 := by
  field_simp [he]
  ring

/-- 稳态：CA 为零时 NFA 不变（分国别）。 -/
theorem nfa_home_const_iff (e cha chf : ℚ) (s : NFAState) :
    (nfaStep e cha chf s).home = s.home ↔ cha = 0 := by
  constructor
  · intro h
    simp only [nfaStep] at h
    linarith
  · intro h
    simp [nfaStep, h]

end Sfc
