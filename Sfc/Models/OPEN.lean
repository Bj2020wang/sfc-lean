import Sfc.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# 开放经济：四部门核算与三部门平衡

部门：0 = 家庭 H、1 = 企业 F、2 = 政府 G、3 = 国外 R。

流量：
- 0 工资 W：F → H
- 1 税收 T：H → G
- 2 消费 C：H → F
- 3 政府支出 Gsp：G → F
- 4 出口 X：R → F（外国购买本国产品）
- 5 进口 M：F → R（本国购买外国产品）

已验证的恒等式：
1. 每个流量行和为零（世界范围会计闭合）；
2. 三部门平衡：经常账户 CA = X − M = 私人净贷出 + 政府净贷出；
3. 四部门净贷出之和为零（世界封闭）。
-/

namespace Sfc

/-- 开放经济交易矩阵的取值：行 = flow，列 = sector。 -/
def openVal (w t c g x m : ℚ) (f : Fin 6) (s : Fin 4) : ℚ :=
  if f = 0 ∧ s = 0 then w
  else if f = 0 ∧ s = 1 then -w
  else if f = 1 ∧ s = 0 then -t
  else if f = 1 ∧ s = 2 then t
  else if f = 2 ∧ s = 0 then -c
  else if f = 2 ∧ s = 1 then c
  else if f = 3 ∧ s = 1 then g
  else if f = 3 ∧ s = 2 then -g
  else if f = 4 ∧ s = 1 then x
  else if f = 4 ∧ s = 3 then -x
  else if f = 5 ∧ s = 1 then -m
  else if f = 5 ∧ s = 3 then m
  else 0

/-- 每个流量在世界范围内平衡（行和为零）。 -/
theorem open_balanced (w t c g x m : ℚ) (f : Fin 6) :
    ∑ s : Fin 4, openVal w t c g x m f s = 0 := by
  fin_cases f <;> simp [openVal, Fin.sum_univ_four]

/-- 开放经济交易矩阵实例。 -/
def openMatrix (w t c g x m : ℚ) : TMatrix 6 4 where
  val := openVal w t c g x m
  balanced := open_balanced w t c g x m

/-- 各部门净贷出：按列汇总各流量。 -/
def openNL (w t c g x m : ℚ) (s : Fin 4) : ℚ :=
  ∑ f : Fin 6, openVal w t c g x m f s

/-- 家庭净贷出 = W − T − C。 -/
theorem openNL_H (w t c g x m : ℚ) :
    openNL w t c g x m 0 = w - t - c := by
  simp [openNL, openVal, Fin.sum_univ_six]
  ring

/-- 企业净贷出 = C + G + X − W − M。 -/
theorem openNL_F (w t c g x m : ℚ) :
    openNL w t c g x m 1 = c + g + x - w - m := by
  simp [openNL, openVal, Fin.sum_univ_six]
  ring

/-- 政府净贷出 = T − G。 -/
theorem openNL_G (w t c g x m : ℚ) :
    openNL w t c g x m 2 = t - g := by
  simp [openNL, openVal, Fin.sum_univ_six]
  ring

/-- 国外净贷出 = M − X（即本国经常账户的镜像）。 -/
theorem openNL_R (w t c g x m : ℚ) :
    openNL w t c g x m 3 = m - x := by
  simp [openNL, openVal, Fin.sum_univ_six]
  ring

/-- 三部门平衡恒等式：
    经常账户 CA = X − M = 私人部门净贷出（家庭 + 企业）+ 政府净贷出。 -/
theorem open_three_balances (w t c g x m : ℚ) :
    (openNL w t c g x m 0 + openNL w t c g x m 1) + openNL w t c g x m 2
      = x - m := by
  rw [openNL_H, openNL_F, openNL_G]
  ring

/-- 世界封闭：四部门净贷出之和为零。 -/
theorem open_world_balanced (w t c g x m : ℚ) :
    ∑ s : Fin 4, openNL w t c g x m s = 0 := by
  rw [Fin.sum_univ_four, openNL_H, openNL_F, openNL_G, openNL_R]
  ring

end Sfc
