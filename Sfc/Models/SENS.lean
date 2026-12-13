import Sfc.Models.MACROB
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# 参数扫描与敏感性分析

## 财政参数

稳态债务（无除法形式）：
- 提高税率 ⇒ 可支撑的稳态债务上升；
- 提高政府支出 ⇒ 稳态债务下降（基本盈余被侵蚀）。

## 行为参数

消费函数 C = (α1·X + α2·D) / (1−α1)：
- α1 越大，消费越高（给定 X + α2·D > 0 且 α1 < 1）。

这些结论与 `scripts/sensitivity_scan.py` 的数值扫描相互验证。
-/

namespace Sfc

/-- 提高税率（r > 0）提高可支撑的稳态债务。 -/
theorem steady_bills_up_with_tax (g t t' r : ℚ)
    (h : t < t') (hr : 0 < r) :
    (t - g) * r < (t' - g) * r := by
  nlinarith [h, hr]

/-- 提高政府支出（r > 0）压低稳态债务。 -/
theorem steady_bills_down_with_spending (g g' t r : ℚ)
    (h : g < g') (hr : 0 < r) :
    (t - g') * r < (t - g) * r := by
  nlinarith [h, hr]

/-- 消费函数对边际消费倾向 α1 递增（给定 X + α2·D > 0、α1 < 1）。 -/
theorem consumption_increases_with_mpc (X D α2 α1 α1' : ℚ)
    (hnum : 0 < X + α2 * D) (h1 : α1 < 1) (h1' : α1' < 1) (h : α1 < α1') :
    (α1 * X + α2 * D) / (1 - α1)
      < (α1' * X + α2 * D) / (1 - α1') := by
  have hd : 0 < 1 - α1 := by linarith
  have hd' : 0 < 1 - α1' := by linarith
  field_simp
  nlinarith [hnum, h, h1, h1']

end Sfc
