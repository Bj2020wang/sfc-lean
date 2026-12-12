import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Rat.Defs

/-!
# SFC 核算内核（第一版）

部门（Sector）、交易流（Flow）、工具（Instrument）与两条最基本的会计恒等式：

1. 交易矩阵：每个 flow 在各 sector 之间的净额之和为零（"凡事必有来处，必有去处"）；
2. 资产负债表：每种 instrument 在各 sector 之间的净额之和为零（封闭经济）。

本文件只做核算层，行为方程留给上层 Model 结构体。
-/

open scoped BigOperators

/-- 交易矩阵：某期内每个 flow 在各 sector 间的净额，行和为零。 -/
structure TMatrix (F S : ℕ) where
  val : Fin F → Fin S → ℚ
  balanced : ∀ f : Fin F, ∑ s : Fin S, val f s = 0

/-- 资产负债表：某期末各 sector 在各 instrument 上的净额（资产为正、负债为负），
每种 instrument 的列和为零（封闭经济）。 -/
structure BSheet (S I : ℕ) where
  val : Fin S → Fin I → ℚ
  balanced : ∀ i : Fin I, ∑ s : Fin S, val s i = 0

/-- 部门净值。 -/
def netWorth {S I : ℕ} (B : BSheet S I) (s : Fin S) : ℚ :=
  ∑ i : Fin I, B.val s i

/-- 封闭经济中，各部门净值之和为零（核心守恒定理）。 -/
theorem total_net_worth_zero {S I : ℕ} (B : BSheet S I) :
    ∑ s : Fin S, netWorth B s = 0 := by
  simp only [netWorth]
  rw [Finset.sum_comm]
  simp [B.balanced]

/-- 存量演化账：期初存量 + 本期流量 = 期末存量。 -/
structure Ledger (S I : ℕ) where
  opening : Fin S → Fin I → ℚ
  flows : Fin S → Fin I → ℚ
  closing : Fin S → Fin I → ℚ
  evolves : ∀ s i, closing s i = opening s i + flows s i

/-- 若期初各工具列平衡、本期流量列平衡，则期末仍然平衡：
守恒在存量演化中保持。 -/
theorem closing_balanced {S I : ℕ} (L : Ledger S I)
    (ho : ∀ i : Fin I, ∑ s : Fin S, L.opening s i = 0)
    (hf : ∀ i : Fin I, ∑ s : Fin S, L.flows s i = 0) :
    ∀ i : Fin I, ∑ s : Fin S, L.closing s i = 0 := by
  intro i
  simp [L.evolves, Finset.sum_add_distrib, ho i, hf i]

/-- 部门预算：净贷出（收入 − 支出）等于该部门流量净额之和。 -/
structure Budget (S I : ℕ) where
  ledger : Ledger S I
  income : Fin S → ℚ
  expenditure : Fin S → ℚ
  constraint : ∀ s : Fin S, ∑ i : Fin I, ledger.flows s i = income s - expenditure s

/-- 若每种工具的流量在各部门间平衡（列和为零），
则全经济净贷出之和为零（部门预算恒等式的加总形式）。 -/
theorem total_net_lending_zero {S I : ℕ} (B : Budget S I)
    (hcol : ∀ i : Fin I, ∑ s : Fin S, B.ledger.flows s i = 0) :
    ∑ s : Fin S, (B.income s - B.expenditure s) = 0 := by
  calc ∑ s : Fin S, (B.income s - B.expenditure s)
      = ∑ s : Fin S, ∑ i : Fin I, B.ledger.flows s i := by
          apply Finset.sum_congr rfl
          intro s _
          rw [B.constraint s]
    _ = ∑ i : Fin I, ∑ s : Fin S, B.ledger.flows s i := by
          rw [Finset.sum_comm]
    _ = 0 := by simp [hcol]
