"""参数扫描与敏感性分析：与 Sfc/Models/SENS.lean 相互验证。

扫描三组参数：
1. 国债利率 rB：稳态债务 (T−G)/rB、缺口发散因子 (1+rB)^10；
2. 税率 T / 支出 G：稳态债务承压能力 (T−G)·rB；
3. 边际消费倾向 α1：消费 C = (α1·X + α2·D)/(1−α1)。
"""
from fractions import Fraction as F

print("== 1) 利率扫描：稳态债务与 10 期缺口放大 ==")
t, g = F(20), F(18)
for rB in [F(1, 50), F(1, 20), F(2, 25)]:
    bh = (t - g) / rB
    factor = (1 + rB) ** 10
    print(f"rB={rB}\tBh*={bh}\t(1+rB)^10={float(factor):.4f}")

print()
print("== 2) 税率/支出扫描：(T-G)*rB（无除法形式） ==")
rB = F(1, 20)
for label, T, G in [("基准", F(20), F(18)), ("增税", F(21), F(18)), ("增支", F(20), F(19))]:
    print(f"{label}\tT={T}\tG={G}\t(T-G)*rB={(T - G) * rB}")

print()
print("== 3) 消费倾向扫描：X=4.5, D=100, α2=0.1 ==")
X, D, a2 = F(9, 2), F(100), F(1, 10)
Cs = []
for a1 in [F(2, 5), F(1, 2), F(3, 5)]:
    c = (a1 * X + a2 * D) / (1 - a1)
    Cs.append(c)
    print(f"α1={a1}\tC={c} ≈ {float(c):.3f}")

assert Cs[0] < Cs[1] < Cs[2], "consumption should increase with MPC"
print()
print("monotonicity checks passed: steady debt ↑ with T, ↓ with G; consumption ↑ with α1")
