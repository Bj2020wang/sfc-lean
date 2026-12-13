import Sfc.Models.RESERVE
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# 银行间市场与利率走廊

## 利率走廊

央行以存款便利利率 iD 为地板、贷款便利利率 iL 为天花板，
银行间利率在走廊内随流动性压力 x ∈ [0,1] 插值：

  i(x) = iD + (iL − iD)·x

已验证：iD ≤ i(x) ≤ iL；压力上升、提高上限或下限都会推高银行间利率。

## 银行间拆借与最后贷款人

- 银行间转移准备金：总量不变（transfer_total）；
- 若盈余行的超额准备金不足，央行按走廊上限提供最后贷款：

  cbLend = max(0, need − surplus)

  盈余 + 最后贷款恰好覆盖缺口。
-/

namespace Sfc

/-- 利率走廊内的银行间利率（x 为流动性压力，0 为地板、1 为天花板）。 -/
def corridorRate (iD iL x : ℚ) : ℚ :=
  iD + (iL - iD) * x

/-- 走廊约束：银行间利率始终位于 [iD, iL]。 -/
theorem corridor_bounds (iD iL x : ℚ)
    (hD : iD ≤ iL) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    iD ≤ corridorRate iD iL x ∧ corridorRate iD iL x ≤ iL := by
  unfold corridorRate
  constructor <;> nlinarith [hD, hx0, hx1]

/-- 流动性压力上升，银行间利率上升（iL > iD）。 -/
theorem corridor_increases_with_pressure (iD iL x x' : ℚ)
    (h : iD < iL) (hxx : x < x') :
    corridorRate iD iL x < corridorRate iD iL x' := by
  unfold corridorRate
  nlinarith [h, hxx]

/-- 提高走廊上限推高银行间利率（x > 0）。 -/
theorem corridor_increases_with_ceiling (iD iL iL' x : ℚ)
    (h : iL < iL') (hx : 0 < x) :
    corridorRate iD iL x < corridorRate iD iL' x := by
  unfold corridorRate
  nlinarith [h, hx]

/-- 提高走廊下限推高银行间利率（x < 1）。 -/
theorem corridor_increases_with_floor (iD iD' iL x : ℚ)
    (h : iD < iD') (hx : x < 1) :
    corridorRate iD iL x < corridorRate iD' iL x := by
  unfold corridorRate
  nlinarith [h, hx]

/-! ## 银行间拆借 -/

/-- 两家银行的准备金状态。 -/
structure InterbankState where
  reservesA : ℚ
  reservesB : ℚ

/-- 银行 A 从银行 B 拆入 Δ 准备金。 -/
def transfer (Δ : ℚ) (m : InterbankState) : InterbankState :=
  { reservesA := m.reservesA + Δ
    reservesB := m.reservesB - Δ }

/-- 拆借不改变系统准备金总量。 -/
theorem transfer_total (Δ : ℚ) (m : InterbankState) :
    (transfer Δ m).reservesA + (transfer Δ m).reservesB
      = m.reservesA + m.reservesB := by
  simp only [transfer]
  ring

/-- 最后贷款人：央行补足缺口（不超过 0 则不贷）。 -/
def cbLend (need surplus : ℚ) : ℚ :=
  if surplus < need then need - surplus else 0

/-- 最后贷款不为负。 -/
theorem cbLend_nonneg (need surplus : ℚ) (h : 0 ≤ need) :
    0 ≤ cbLend need surplus := by
  unfold cbLend
  split_ifs with hlt
  · linarith
  · exact le_refl 0

/-- 盈余 + 最后贷款恰好（至少）覆盖缺口。 -/
theorem cbLend_covers (need surplus : ℚ) :
    surplus + cbLend need surplus ≥ need := by
  unfold cbLend
  split_ifs with hlt
  · linarith
  · linarith

/-- 盈余不足时，最后贷款金额等于缺口差额。 -/
theorem cbLend_eq_deficit (need surplus : ℚ) (h : surplus < need) :
    cbLend need surplus = need - surplus := by
  unfold cbLend
  rw [if_pos h]

/-- 最后贷款后，缺口被恰好填平：surplus + cbLend = need。 -/
theorem last_resort_fills_gap (need surplus : ℚ) (h : surplus < need) :
    surplus + cbLend need surplus = need := by
  rw [cbLend_eq_deficit need surplus h]
  ring

end Sfc
