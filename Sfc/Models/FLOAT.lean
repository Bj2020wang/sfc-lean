import Sfc.Models.NFA
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# 浮动汇率：估值效应与利率平价

两条互补的机制：

## 一、估值效应（存量）

汇率变动会重估本国对外净资产的本币价值，从而保持世界净头寸为零：

  revalue(e → e') = X − (e' − e)·Y
  X + e·Y = 0  ⇒  revalue + e'·Y = 0

## 二、市场出清与 UIP（决定汇率）

- 资产市场出清：给定两国的外国资产存量 X（本币）、Y（外币），
  唯一的出清汇率是 e* = −X/Y；
- 无抛补利率平价（UIP）：e = e' · (1+i_f)/(1+i_h)，
  本国利率上升 ⇒ 本币升值（e 下降）；外国利率上升或预期贬值 ⇒ 本币贬值（e 上升）。
-/

namespace Sfc

/-- 汇率变动下的估值效应：本币贬值（e 上升）时，外国持有本国资产的本币价值上升，
    本国对外净资产的本币价值相应下调。 -/
def revalue (e e' X Y : ℚ) : ℚ := X - (e' - e) * Y

/-- 估值效应保持世界净头寸为零。 -/
theorem revalue_conserves_world (e e' X Y : ℚ)
    (h : X + e * Y = 0) :
    revalue e e' X Y + e' * Y = 0 := by
  unfold revalue
  nlinarith [h]

/-- 浮动汇率下的资产市场出清汇率：e* = −X/Y。 -/
def clearingRate (X Y : ℚ) : ℚ := -X / Y

/-- 出清汇率使世界净头寸为零。 -/
theorem clearingRate_world (X Y : ℚ) (hY : Y ≠ 0) :
    X + clearingRate X Y * Y = 0 := by
  unfold clearingRate
  field_simp [hY]
  ring

/-- 出清汇率唯一。 -/
theorem clearingRate_unique (X Y e : ℚ) (hY : Y ≠ 0)
    (h : X + e * Y = 0) : e = clearingRate X Y := by
  unfold clearingRate
  rw [eq_div_iff hY]
  linarith

/-- 无抛补利率平价（UIP）决定的当前汇率：e = e'·(1+i_f)/(1+i_h)。 -/
def uipRate (ih i_f e' : ℚ) : ℚ := e' * (1 + i_f) / (1 + ih)

/-- UIP 恒等式：(1+i_h)·e = (1+i_f)·e'。 -/
theorem uip_holds (ih i_f e' : ℚ) (h : 1 + ih ≠ 0) :
    (1 + ih) * uipRate ih i_f e' = (1 + i_f) * e' := by
  unfold uipRate
  field_simp [h]

/-- 本国利率上升 ⇒ 本币升值（e 下降）。 -/
theorem home_rate_appreciates (ih ih' i_f e' : ℚ)
    (hnum : 0 < e' * (1 + i_f)) (h₁ : 0 < 1 + ih) (h₂ : 0 < 1 + ih')
    (hih : ih' > ih) :
    uipRate ih' i_f e' < uipRate ih i_f e' := by
  unfold uipRate
  field_simp [h₁.ne', h₂.ne']
  nlinarith [hnum, hih]

/-- 外国利率上升 ⇒ 本币贬值（e 上升）。 -/
theorem foreign_rate_depreciates (ih i_f i_f' e' : ℚ)
    (hnum : 0 < e') (h₁ : 0 < 1 + ih) (hif : 0 < 1 + i_f) (hif' : 0 < 1 + i_f')
    (h : i_f' > i_f) :
    uipRate ih i_f' e' > uipRate ih i_f e' := by
  unfold uipRate
  field_simp [h₁.ne']
  nlinarith [hnum, h, hif, hif']

/-- 预期未来汇率上升（预期贬值）⇒ 当前汇率上升。 -/
theorem expected_depreciation_raises_spot (ih i_f e' e'' : ℚ)
    (hden : 0 < 1 + ih) (hnum : 0 < 1 + i_f) (h : e'' > e') :
    uipRate ih i_f e'' > uipRate ih i_f e' := by
  unfold uipRate
  field_simp [hden.ne']
  nlinarith [hnum, h, hden]

end Sfc
