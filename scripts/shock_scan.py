"""冲击级数值测试：一次性支出、一次性税收与永久支出的脉冲响应。

与 Lean 定理交叉验证：
- shock_effect：一次性支出 +Δ → r·Δ·(1+r)ⁿ；
- taxShock_effect：一次性增税 +Δ → −r·Δ·(1+r)ⁿ；
- permanentShock_effect：永久支出 +Δ → Δ·[(1+r)ⁿ − 1]。

参数与 Sfc/Tests.lean 的 macroBP2 一致（g=18, t=20, rB=5%）。
"""
from fractions import Fraction as F

base = dict(g=F(18), t=F(20), rB=F(1, 20), shareH=F(1, 2),
            ca=F(0), retain=F(0), a1=F(1, 2), a2=F(1, 10))
DELTA = F(2)
N = 10


def state(d, l, r, bh, bb, bcb, fa, e):
    assert l + bb + r + fa == d + e, "bank identity violated"
    return dict(D=d, L=l, R=r, Bh=bh, Bb=bb, Bcb=bcb, FA=fa, E=e)


def gap(p, s):
    return p["rB"] * (s["Bh"] + s["Bb"] + s["Bcb"]) + (p["g"] - p["t"])


def step(p, s):
    dg = p["g"] + p["rB"] * (s["Bh"] + s["Bb"] + s["Bcb"]) - p["t"]
    dH = p["shareH"] * dg
    dB = (1 - p["shareH"]) * dg
    dF = p["ca"]
    dE = p["retain"] * (p["rB"] * s["L"])
    x = p["g"] + p["ca"] - p["t"] + p["rB"] * s["Bh"]
    c = (p["a1"] * x + p["a2"] * s["D"]) / (1 - p["a1"])
    saving = x  # YD - C = x
    dD = saving - dH
    dL = dD - dB - dF + dE
    return state(s["D"] + dD, s["L"] + dL, s["R"],
                 s["Bh"] + dH, s["Bb"] + dB, s["Bcb"],
                 s["FA"] + dF, s["E"] + dE)


def path(s0, shock_periods, p_shock):
    """前 shock_periods 期用 p_shock，之后回到 base。"""
    s, out = s0, [s0]
    for k in range(N):
        s = step(p_shock if k < shock_periods else base, s)
        out.append(s)
    return out


s0 = state(F(90), F(80), F(10), F(30), F(0), F(0), F(0), F(0))
baseline = path(s0, 0, base)

spending_shock = dict(base, g=base["g"] + DELTA)
tax_shock = dict(base, t=base["t"] + DELTA)

spending = path(s0, 1, spending_shock)
tax = path(s0, 1, tax_shock)
permanent = path(s0, N, spending_shock)

r = base["rB"]


def effects(p):
    return [gap(base, s) - gap(base, b) for s, b in zip(p, baseline)]


spending_eff, tax_eff, permanent_eff = effects(spending), effects(tax), effects(permanent)

pred_spending = [F(0)] + [r * DELTA * (1 + r) ** (n - 1) for n in range(1, N + 1)]
pred_tax = [-x for x in pred_spending]
pred_permanent = [DELTA * ((1 + r) ** n - 1) for n in range(N + 1)]

print("== 一次性支出 Δ=2：缺口相对基线的脉冲响应 ==")
for n in range(1, 6):
    print(f"n={n}\t模拟={spending_eff[n]}\t闭式={pred_spending[n]}")
assert spending_eff == pred_spending, "spending IRF mismatch"

print()
print("== 一次性增税 Δ=2：脉冲响应 ==")
for n in range(1, 6):
    print(f"n={n}\t模拟={tax_eff[n]}\t闭式={pred_tax[n]}")
assert tax_eff == pred_tax, "tax IRF mismatch"

print()
print("== 永久支出 Δ=2：累积效应 ==")
for n in range(0, 6):
    print(f"n={n}\t模拟={permanent_eff[n]}\t闭式={pred_permanent[n]}")
assert permanent_eff == pred_permanent, "permanent shock mismatch"

print()
print("n=2 同期比较：永久", permanent_eff[2], "> 一次性", spending_eff[2])
assert permanent_eff[2] > spending_eff[2]
print("全部交叉验证通过；每一期银行恒等式成立。")
