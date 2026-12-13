import Econlib.Math.LinearAlgebra.AggregateFunctional
import Econlib.Equilibrium.MarketClearing
import Sfc.Basic

/-!
# Econlib 对接层：SFC 核算 × 聚合与市场出清

本文件把 SFC 的核算恒等式接到 Econlib 的公开接口上：

- `PositiveLinearFunctional` / `AggregateFunctional`：正线性聚合（Econlib 的期望/计数接口）；
- `ClearsMarket`：单商品市场出清（聚合需求 = 聚合供给）。

Econlib 上游（v0.1.4-rc3）锁定 Lean/Mathlib `v4.29.0`，本项目使用 `v4.37.0-rc2`。
因此这里只**原样引入** Econlib 中与聚合、出清相关的两个模块（Apache-2.0，
见 `Econlib/README.md` 与 `Econlib/LICENSE`），不改动上游命名空间。

已接通的核心事实：

- 资产负债表每种工具的列和为零 ⇒ 该工具的「正头寸聚合 = 负头寸聚合」，
  即 Econlib 意义下的 `ClearsMarket`；
- 交易矩阵每个 flow 的行和为零 ⇒ 同一 flow 的收支两腿在市场出清意义下相等；
- 封闭经济各部门净值之和为零 ⇒ 等权聚合净值为零。
-/

open scoped BigOperators

namespace Sfc.Bridge

/-- 部门等权平均聚合：把有限个部门的统计量聚合成「人均」量。
Econlib 的 `AggregateFunctional` 要求归一化（常数 1 聚合成 1），故用平均而非求和。 -/
noncomputable def sectorAverage (S : ℕ) [NeZero S] : AggregateFunctional (Fin S) where
  aggregate f := (∑ s : Fin S, f s) / (Fintype.card (Fin S) : ℝ)
  positive f hf :=
    div_nonneg (Finset.sum_nonneg fun s _ => hf s) (Nat.cast_nonneg _)
  aggregate_add f g := by
    simp only [Finset.sum_add_distrib]
    ring
  aggregate_smul c f := by
    change (∑ x : Fin S, c * f x) / (Fintype.card (Fin S) : ℝ)
      = c * ((∑ x : Fin S, f x) / (Fintype.card (Fin S) : ℝ))
    rw [← Finset.mul_sum]
    ring
  aggregate_one := by
    have hS : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne S)
    simp only [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact div_self hS

/-- 等权平均聚合的显式表达。 -/
@[simp] lemma sectorAverage_aggregate (S : ℕ) [NeZero S] (f : Fin S → ℝ) :
    (sectorAverage S).aggregate f = (∑ s : Fin S, f s) / (S : ℝ) := by
  simp [sectorAverage, Fintype.card_fin]

/-- 正头寸（资产）。 -/
def assetPart (x : ℚ) : ℚ := max x 0

/-- 负头寸的绝对值（负债）。 -/
def liabPart (x : ℚ) : ℚ := max (-x) 0

/-- 任何净头寸都可分解为资产减负债。 -/
lemma assetPart_sub_liabPart (x : ℚ) : assetPart x - liabPart x = x := by
  unfold assetPart liabPart
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    ring
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
    ring

/-- 净头寸之和为零 ⇒ 资产总和等于负债总和。 -/
lemma sum_asset_eq_sum_liab {S : ℕ} (x : Fin S → ℚ) (hx : ∑ s, x s = 0) :
    ∑ s, assetPart (x s) = ∑ s, liabPart (x s) := by
  have h : ∑ s, assetPart (x s) - ∑ s, liabPart (x s) = 0 := by
    rw [← Finset.sum_sub_distrib]
    simp only [assetPart_sub_liabPart, hx]
  linarith

/-- **资产负债表即市场**：每种工具的列和为零，故其正头寸聚合（需求）
等于负头寸聚合（供给），即 Econlib 的 `ClearsMarket`。 -/
theorem bsheet_instrument_clears {S I : ℕ} [NeZero S] (B : BSheet S I) (i : Fin I) :
    Econlib.Equilibrium.ClearsMarket (sectorAverage S)
      (fun s => (assetPart (B.val s i) : ℝ))
      (fun s => (liabPart (B.val s i) : ℝ)) := by
  unfold Econlib.Equilibrium.ClearsMarket
  simp only [Econlib.Equilibrium.aggregateDemand, Econlib.Equilibrium.aggregateSupply,
    sectorAverage_aggregate]
  have h := sum_asset_eq_sum_liab (fun s => B.val s i) (B.balanced i)
  have hcast : (∑ s : Fin S, (assetPart (B.val s i) : ℝ))
      = ∑ s : Fin S, (liabPart (B.val s i) : ℝ) := by
    exact_mod_cast h
  rw [hcast]

/-- **交易矩阵即市场**：每个 flow 的行和为零，故其正、负两腿在
Econlib 的 `ClearsMarket` 意义下出清。 -/
theorem tmatrix_flow_clears {F S : ℕ} [NeZero S] (T : TMatrix F S) (f : Fin F) :
    Econlib.Equilibrium.ClearsMarket (sectorAverage S)
      (fun s => (assetPart (T.val f s) : ℝ))
      (fun s => (liabPart (T.val f s) : ℝ)) := by
  unfold Econlib.Equilibrium.ClearsMarket
  simp only [Econlib.Equilibrium.aggregateDemand, Econlib.Equilibrium.aggregateSupply,
    sectorAverage_aggregate]
  have h := sum_asset_eq_sum_liab (fun s => T.val f s) (T.balanced f)
  have hcast : (∑ s : Fin S, (assetPart (T.val f s) : ℝ))
      = ∑ s : Fin S, (liabPart (T.val f s) : ℝ) := by
    exact_mod_cast h
  rw [hcast]

/-- 封闭经济净值在 Econlib 聚合接口下的守恒：等权平均净值为零。 -/
theorem sectorAverage_netWorth_zero {S I : ℕ} [NeZero S] (B : BSheet S I) :
    (sectorAverage S).aggregate (fun s => (netWorth B s : ℝ)) = 0 := by
  rw [sectorAverage_aggregate]
  have hreal : (∑ s : Fin S, (netWorth B s : ℝ)) = 0 := by
    exact_mod_cast total_net_worth_zero B
  rw [hreal, zero_div]

end Sfc.Bridge
