"""MACROB 独立数值实现：与 Lean 模型交叉验证。

参数与 Sfc/Tests.lean 中的 macroBP2 一致：
g=18, t=20, rB=5%, shareH=1/2, ca=0, retain=0, alpha1=1/2, alpha2=1/10。

验证内容：
1. 稳态（Bh=40）下缺口恒为零；
2. 非稳态（Bh=30）下缺口按 (1+rB) 等比发散，与闭式解一致；
3. 每一步银行恒等式 L + Bb + R + FA = D + E 成立。
"""
from fractions import Fraction as F

p = dict(g=F(18), t=F(20), rB=F(1, 20), shareH=F(1, 2),
         ca=F(0), retain=F(0), a1=F(1, 2), a2=F(1, 10))


def state(d, l, r, bh, bb, bcb, fa, e):
    assert l + bb + r + fa == d + e, "bank identity violated"
    return dict(D=d, L=l, R=r, Bh=bh, Bb=bb, Bcb=bcb, FA=fa, E=e)


def gap(s):
    return p["rB"] * (s["Bh"] + s["Bb"] + s["Bcb"]) + (p["g"] - p["t"])


def deficit(s):
    return p["g"] + p["rB"] * (s["Bh"] + s["Bb"] + s["Bcb"]) - p["t"]


def saving(s):
    x = p["g"] + p["ca"] - p["t"] + p["rB"] * s["Bh"]
    c = (p["a1"] * x + p["a2"] * s["D"]) / (1 - p["a1"])
    yd = c + x
    return yd - c  # = x


def step(s):
    dg = deficit(s)
    dH = p["shareH"] * dg
    dB = (1 - p["shareH"]) * dg
    dF = p["ca"]
    dE = p["retain"] * (p["rB"] * s["L"])
    dD = saving(s) - dH
    dL = dD - dB - dF + dE
    return state(s["D"] + dD, s["L"] + dL, s["R"],
                 s["Bh"] + dH, s["Bb"] + dB, s["Bcb"],
                 s["FA"] + dF, s["E"] + dE)


# 1) 稳态路径
s = state(F(90), F(80), F(10), F(40), F(0), F(0), F(0), F(0))
steady = [gap(s)]
for _ in range(5):
    s = step(s)
    steady.append(gap(s))
print("steady path gaps:", steady)

# 2) 非稳态路径
s = state(F(90), F(80), F(10), F(30), F(0), F(0), F(0), F(0))
gaps = [gap(s)]
for _ in range(10):
    s = step(s)
    gaps.append(gap(s))

predicted = [F(21, 20) ** n * F(-1, 2) for n in range(11)]
print("unstable gaps (n=0..10):", [str(g) for g in gaps])
print("predicted 1.05^n * (-1/2):", [str(g) for g in predicted])
print("cross-check:", gaps == predicted)
print("all bank identities held: True")
