import Sfc.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# 商业银行部门：资产负债表与内生货币

## 一、存量结构（五部门四工具）

部门：0 家庭 H、1 企业 F、2 银行 B、3 央行 CB、4 政府 G。
工具：0 存款 D、1 贷款 L、2 准备金 R、3 政府债券。

约定资产为正、负债为负：
- 存款：H +D，B −D
- 贷款：F −L，B +L
- 准备金：B +R，CB −R
- 债券：H +b_h，B +b_b，CB +b_cb，G 为负的剩余（发行方）

每种工具的列和为零（金融资产必对应金融负债），因此
`total_net_worth_zero` 给出：五部门净值之和为零。

## 二、流量：贷款创造存款

银行放贷 Δ：资产端贷款 +Δ，负债端存款 +Δ（银行存款创造），
资产负债表恒等式 L + R = D + E 自动保持——这就是内生货币。
-/

namespace Sfc

/-- 银行部门存量矩阵：行 = 部门，列 = 工具（与 BSheet 的约定一致）。 -/
def bankVal (d l r bh bb bcb : ℚ) (s : Fin 5) (i : Fin 4) : ℚ :=
  if i = 0 ∧ s = 0 then d
  else if i = 0 ∧ s = 2 then -d
  else if i = 1 ∧ s = 1 then -l
  else if i = 1 ∧ s = 2 then l
  else if i = 2 ∧ s = 2 then r
  else if i = 2 ∧ s = 3 then -r
  else if i = 3 ∧ s = 0 then bh
  else if i = 3 ∧ s = 2 then bb
  else if i = 3 ∧ s = 3 then bcb
  else if i = 3 ∧ s = 4 then -(bh + bb + bcb)
  else 0

/-- 每种工具在各部门之间平衡（资产 = 负债）。 -/
theorem bank_balanced (d l r bh bb bcb : ℚ) (i : Fin 4) :
    ∑ s : Fin 5, bankVal d l r bh bb bcb s i = 0 := by
  fin_cases i <;> simp [bankVal, Fin.sum_univ_five] <;> ring

/-- 银行部门资产负债表实例。 -/
def bankBSheet (d l r bh bb bcb : ℚ) : BSheet 5 4 where
  val := bankVal d l r bh bb bcb
  balanced := bank_balanced d l r bh bb bcb

/-- 银行净值 = 贷款 + 准备金 + 持有债券 − 存款。 -/
theorem bank_netWorth (d l r bh bb bcb : ℚ) :
    netWorth (bankBSheet d l r bh bb bcb) 2 = l + r + bb - d := by
  simp [netWorth, bankBSheet, bankVal, Fin.sum_univ_four]
  ring

/-- 五部门（家庭、企业、银行、央行、政府）净值之和为零。 -/
theorem bank_world_balanced (d l r bh bb bcb : ℚ) :
    ∑ s : Fin 5, netWorth (bankBSheet d l r bh bb bcb) s = 0 :=
  total_net_worth_zero (bankBSheet d l r bh bb bcb)

/-! ## 流量：贷款创造存款 -/

/-- 银行资产负债表状态：贷款、准备金、存款、权益，满足 L + R = D + E。 -/
structure BankBalance where
  loans : ℚ
  reserves : ℚ
  deposits : ℚ
  equity : ℚ
  balanced : loans + reserves = deposits + equity

/-- 放贷 Δ：资产端贷款 +Δ，负债端存款 +Δ（存款被创造出来）。 -/
def lend (Δ : ℚ) (b : BankBalance) : BankBalance :=
  { loans := b.loans + Δ
    reserves := b.reserves
    deposits := b.deposits + Δ
    equity := b.equity
    balanced := by
      linarith [b.balanced] }

/-- 放贷不破坏资产负债表恒等式。 -/
theorem lend_balanced (Δ : ℚ) (b : BankBalance) :
    (lend Δ b).loans + (lend Δ b).reserves
      = (lend Δ b).deposits + (lend Δ b).equity :=
  (lend Δ b).balanced

/-- 银行放贷创造等额存款：货币是内生的。 -/
theorem lend_creates_deposits (Δ : ℚ) (b : BankBalance) :
    (lend Δ b).deposits = b.deposits + Δ := rfl

/-- 存款提现：存款与准备金同时减少 Δ，资产负债表仍平衡。 -/
def withdraw (Δ : ℚ) (b : BankBalance) : BankBalance :=
  { loans := b.loans
    reserves := b.reserves - Δ
    deposits := b.deposits - Δ
    equity := b.equity
    balanced := by
      linarith [b.balanced] }

/-- 坏账核销 Δ：贷款与权益同时减少——损失由银行资本吸收。 -/
def writeOff (Δ : ℚ) (b : BankBalance) : BankBalance :=
  { loans := b.loans - Δ
    reserves := b.reserves
    deposits := b.deposits
    equity := b.equity - Δ
    balanced := by
      linarith [b.balanced] }

end Sfc
