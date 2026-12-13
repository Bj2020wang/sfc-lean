# sfc-lean：存量-流量一致宏观模型的 Lean 4 形式化

![Lean CI](https://github.com/Bj2020wang/sfc-lean/actions/workflows/lean.yml/badge.svg)

> 用 Lean 4 把 SFC（Stock-Flow Consistent）宏观模型的**核算内核**写成机器可检查的定理：
> 账不平，编译不过。

技术报告（中文 v0.1）：[docs/technical-report.md](docs/technical-report.md)。  
与完整 SFC 的差距清单：[docs/gap-analysis.md](docs/gap-analysis.md)。  
英文论文提纲：[docs/paper-outline.md](docs/paper-outline.md)。  
英文论文草稿：[paper/main.md](paper/main.md)。  
English README: [README.en.md](README.en.md)。

## 一、为什么做这件事

SFC 模型（Godley & Lavoie，2007/2012）的核心是**会计一致性**：每一笔交易必有对手方，每个部门的赤字必对应其净金融资产变动，存量与流量必须严格勾稽。但教科书写法和论文推导里，这些恒等式通常靠手工核对，模型规模一大就容易出现"账对不上但仿真掩盖"的问题。

本项目把这件事交给编译器：

- **核算层**（交易矩阵、资产负债表、预算约束、融资恒等式）→ 全部形式化为定理；
- **行为层**（消费、资产组合）→ 作为参数化接口，可替换；
- **动态层**（稳态、收敛、政策冲击）→ 在核算约束下证明。

所有结论由 Lean 4 内核逐步检查，无 `sorry`、无额外公理。

## 二、内容地图

| 模块 | 内容 | 代表结论 |
|:--|:--|:--|
| `Sfc/Basic.lean` | 交易矩阵 `TMatrix`（行和为零）、资产负债表 `BSheet`（列和为零）、净值、存量演化账 `Ledger`、部门预算 `Budget` | `total_net_worth_zero`、`closing_balanced`、`total_net_lending_zero` |
| `Sfc/Models/SIM.lean` | Godley–Lavoie SIM：三部门四流量交易矩阵；消费函数 C = α1·(Y₋₁−T) + α2·H₋₁，Y = C + G，H' = H + Y−T−C | `steady_iff`、`simGap_pow`、`simGap_tendsto_zero` |
| `Sfc/Models/PC.lean` | PC 模型（货币 + 债券）：任意消费下的核算层、消费闭式解、预算与融资恒等式、债务动态 | `pcSteady_iff`、`pcStep_financing`、`pcBGap_tendsto_zero` |
| `Sfc/Models/Shock.lean` | 一次性政府支出冲击（SIM 与 PC 两版） | `simShock_impact_y`、`simShock_gap_decay`、`pcShock_impact_y` |
| `Sfc/Models/Rule.lean` | 含财政规则的 PC：税收 T = t₀ + τ·(r·B) | `ruleStep_b`、`ruleGap_tendsto_zero`、`ruleGap_one_step_zero` |
| `Sfc/Models/OPEN.lean` | 开放经济四部门（家庭、企业、政府、国外）：出口 X、进口 M | `open_three_balances`、`open_world_balanced` |
| `Sfc/Models/NFA.lean` | 净外国资产累积与两国镜像（汇率 e） | `nfaPath_mirror`、`exchange_adjusted_mirror` |
| `Sfc/Models/BANK.lean` | 商业银行：五部门四工具存量结构、贷款创造存款、坏账核销 | `bank_world_balanced`、`lend_creates_deposits` |
| `Sfc/Models/BANKPC.lean` | 银行与 PC 整合：部门平衡升级版、流量-存量一致性 | `sectoral_balance_with_banks`、`applyFlows_balanced` |
| `Sfc/Models/OPENBANK.lean` | 银行 + 开放经济：对外资产、经常账户与三部门平衡 | `open_sectoral_balance`、`openApplyFlows_balanced` |
| `Sfc/Models/CREDIT.lean` | 信贷周期：繁荣放贷、萧条核销、杠杆动态 | `boom_leverage_up_iff`、`bust_leverage_down`、`bust_leverage_up` |
| `Sfc/Models/RESERVE.lean` | 准备金约束与货币政策传导 | `reserve_constraint_iff`、`reserve_injection_raises_capacity` |
| `Sfc/Models/FLOAT.lean` | 浮动汇率：估值效应、市场出清与利率平价 | `revalue_conserves_world`、`clearingRate_unique`、`home_rate_appreciates` |
| `Sfc/Models/MACRO.lean` | 六部门五工具集成模型：财政、信贷、对外资产一体化仿真 | `macro_sectoral_balance`、`macro_world_zero`、`macroPath_balanced` |
| `Sfc/Models/MACROB.lean` | 行为层：消费函数 + 残差式企业借款；国债缺口动态与冲击脉冲响应 | `macroB_consumption_consistent`、`macroBPath_sectoral`、`shock_effect`、`taxShock_effect`、`permanentShock_effect` |
| `Sfc/Models/EDGE.lean` | 边界情形审计：λ、ρ、r、α1 取极端值 | `bills_const_of_lambda_zero`、`alpha1_one_degeneracy` |
| `Sfc/Models/SENS.lean` | 参数敏感性：税率、支出、消费倾向的比较静态 | `steady_bills_up_with_tax`、`consumption_increases_with_mpc` |
| `Sfc/Models/INTERBANK.lean` | 银行间市场：利率走廊、准备金拆借、最后贷款人 | `corridor_bounds`、`transfer_total`、`last_resort_fills_gap` |
| `Sfc/Bridge/Econlib.lean` | Econlib 对接：聚合函数与市场出清接口 | `bsheet_instrument_clears`、`tmatrix_flow_clears`、`sectorAverage_netWorth_zero` |
| `Econlib/`（本地引入） | Econlib 上游两模块（Apache-2.0）：`AggregateFunctional`、`MarketClearing` | 见 `Econlib/README.md` |
| `Sfc/Tests.lean` | 语义测试：具体数值实例（编译期 `norm_num` 验证） | 见下 |

## 三、核心结果（附经济含义）

### 1. 会计守恒（Basic）

- 每个 flow 的行和为零：`∑ s, T[f,s] = 0`；
- 每种工具的列和为零：`∑ s, B[s,i] = 0`；
- 封闭经济各部门净值之和为零；
- 期初与流量平衡 ⇒ 期末平衡（守恒在存量演化中保持）；
- 各工具列平衡 ⇒ 全经济净贷出之和为零。

### 2. SIM 的稳态与收敛

稳态充要条件（`steady_iff`）：

```
IsSteady p s  ↔  (1−α1)(Y − T) = α2·H  ∧  T = G
```

预算不平衡（G ≠ T）时货币存量每期净增，永不停留。预算平衡且 |α1| < 1 时，偏离按几何速度衰减：

```
D(n) = α1ⁿ · D(0)   →   Tendsto D atTop (𝓝 0)
```

### 3. PC（货币 + 债券）

- 融资恒等式：`ΔH + ΔB = G + r·B − T`；
- 稳态条件（`pcSteady_iff`）：`T = G + r·B` 且 `(1−α1)(Y−G) = α2·H`；
- 债务动态：`b' = (1 + λr)·b + λ(G−T)`；
- 稳定性：债务缺口按 `(1 + λr)` 等比演化，**通常 λ>0、r>0 时不稳定**（复利债务爆炸）。

### 4. 财政规则（Rule）

税收随利息调整：`T = t₀ + τ·(r·B)`，于是

```
b' = (1 + λ·r·(1−τ))·b + λ(G − t₀)
```

- 稳定条件：`|1 + λr(1−τ)| < 1`（λ,r>0 时要求 τ>1，对利息"超额征税"）；
- 完全稳定规则：`τ = 1 + 1/(λr)` 时，一期之后债务缺口归零（`ruleGap_one_step_zero`）。

### 5. 开放经济（OPEN）

四部门：家庭、企业、政府、国外；流量加入出口 X 与进口 M，每个流量行和为零（世界范围会计闭合）。由 `open_three_balances`：

```
CA = X − M = 私人部门净贷出（家庭 + 企业）+ 政府净贷出
```

即著名的"三缺口"关系；`open_world_balanced` 证明四部门净贷出之和为零。

### 6. 净外国资产（NFA）

```
NFA(t+1) = NFA(t) + CA(t)
```

以 e 为汇率的两国镜像（本币计价 + e × 外币计价）：

```
X + e·Y = 0  且  CA_h + e·CA_f = 0  ⇒  任意期 X + e·Y = 0
```

即世界净外部头寸恒为零（`nfaPath_mirror`）；含汇率折算的镜像 CA_f = −(X−M)/e 亦已证明（`exchange_adjusted_mirror`）。

### 7. 商业银行（BANK）

五部门（家庭、企业、银行、央行、政府）四工具（存款、贷款、准备金、政府债券）的存量矩阵：每种工具资产 = 负债，五部门净值之和为零（`bank_world_balanced`）。

流量层面（内生货币）：

- **放贷** Δ：贷款与存款同时 +Δ，银行恒等式 L + R = D + E 自动保持（`lend_balanced`）——贷款创造存款；
- **存款提现**：存款与准备金同时减少；
- **坏账核销**：贷款与权益同时减少——损失由银行资本吸收（`writeOff`）。

数值测试：D=100、L=80、R=10、债券 5+10+5 → 银行净值 0；放贷 5 后存款 105；核销 5 后权益 −15。

### 8. 银行 + PC 的整合

家庭持有存款 D 与国债 B_h；银行持有贷款 L、国债 B_b、准备金 R；政府赤字由国债与准备金融资。已验证的恒等式：

- **银行流量**：ΔL + ΔB_b + ΔR = ΔD + ΔE；
- **政府融资**：赤字 = ΔB_h + ΔB_b + ΔR；
- 推出**部门平衡升级版**：**家庭储蓄 = 企业借款 + 政府赤字 − 银行留存利润**；
- 无银行（ΔL = ΔE = 0）时退化为 PC 的「储蓄 = 赤字」。

存量层面：流量更新不破坏 L + B_b + R = D + E（`applyFlows_balanced`）。数值测试：借贷 10 + 赤字购债 5 + 留存利润 2 → 储蓄 15，恒等式成立。

### 9. 银行 + 开放经济

在 BANKPC 上加入对外资产（家庭 F_h、银行 F_b）。银行资产负债表扩展为 L + B_b + R + F_b = D + E；政府融资式不变。推出完整的三部门平衡：

```
CA = ΔF_h + ΔF_b = 私人净贷出 + 政府净贷出
私人净贷出 = 家庭储蓄 − 企业借款 + 银行留存利润
政府净贷出 = −赤字
```

等价地：**家庭储蓄 = 企业借款 + 赤字 + 对外资产增加 − 银行留存利润**。

存量层面，流量更新保持银行资产负债表平衡；经常账户顺差（外汇资产积累）作为典型流量已验证。数值测试：存款 8、家庭国债 2、贷款 3、准备金 1、对外资产 5、权益 1、赤字 3 → 储蓄 10、CA 5，恒等式成立。

### 10. 信贷周期（CREDIT）

两态模型，杠杆 Λ = L / E：

- **繁荣**：按资本放贷 γ·E，利差 m·L 留存为利润；
- **萧条**：核销 δ·L，损失由资本吸收。

结论：

- 繁荣期贷款扩张（γ > 0）；
- 杠杆上升 ⟺ **γ·E² > m·L²**——放贷越激进、利差越小，杠杆越容易攀升；
- 核销之后：**安全银行（L < E）杠杆下降，过度杠杆银行（L > E）杠杆反而上升**——损失被杠杆放大；
- 数值测试：L = E = 100、γ = 1/5、m = 1/20、δ = 1/10，一轮繁荣—萧条后杠杆由 1 升至 36/31 ≈ 1.16：周期本身会放大杠杆。

**多期路径**：`creditStep` 按阈值切换——杠杆 ≤ thr 时放贷，否则核销；`creditPath` 逐期演化。已验证：路径上只要每次核销都有资本覆盖（E > δ·L），贷款与权益始终为正（`creditPath_positive`）。数值测试（thr = 1.1）：第一期繁荣，杠杆 8/7 越过阈值；第二期自动切换为萧条，杠杆升至 36/31，贷款 100 → 120 → 108。

**政策干预**：

- **资本注入**（`injectCapital`）：注资降低杠杆（`inject_lowers_leverage`）；`inject_can_restore` 证明足够大的注资可以把杠杆压回任意目标之下，`rescue_restores_boom` 证明注资后信贷重启（回到繁荣分支）；
- **逆周期资本缓冲**（`boomStepBuffered`）：缓冲 κ 把放贷系数从 γ 降到 γ − κ；κ ≥ γ 时信贷停止扩张（`buffer_stops_lending`）；缓冲越大，繁荣后的杠杆越低（`higher_buffer_lowers_leverage`）。

数值测试：繁荣后 L=120、E=105，注资 10 后杠杆 24/23 ≤ 1.1；κ=1/5 时信贷零增长，κ=1/4 时信贷收缩到 95。

### 11. 准备金约束与货币政策传导

法定准备金率 ρ 要求 `ρ · (D + Δ) ≤ R`。放贷创造存款，因此受准备金约束，最大放贷能力：

```
Δmax = R/ρ − D
```

- `reserve_constraint_iff`：满足法定要求 ⟺ 放贷不超过能力；
- `capacity_after_lending`：每放贷 Δ，能力恰好减少 Δ——信贷扩张自我限制；
- `capacity_decreases_with_rho`：提高准备金率 ⇒ 能力下降；
- `reserve_injection_raises_capacity`：央行注入准备金 ΔR ⇒ 能力增加 ΔR/ρ；
- `open_market_contraction`：公开市场回收准备金 ⇒ 能力下降。

数值测试：ρ=1/10、R=10、D=80 → 能力 20；放贷 15 合规、25 违规；注入 2 后能力 40；ρ 升至 1/8 时能力降为 0。

### 12. 浮动汇率（FLOAT）

- **估值效应**：汇率变动重估对外净资产的本币价值，保持世界净头寸为零（`revalue_conserves_world`）；
- **市场出清**：给定两国存量 X（本币）、Y（外币），唯一出清汇率 `e* = −X/Y`（`clearingRate_unique`）；
- **无抛补利率平价**：`e = e'·(1+i_f)/(1+i_h)`；
  - 本国利率上升 ⇒ 本币升值（`home_rate_appreciates`）；
  - 外国利率上升 ⇒ 本币贬值（`foreign_rate_depreciates`）；
  - 预期未来汇率上升 ⇒ 当前汇率上升（`expected_depreciation_raises_spot`）。

数值测试：e'=7.2、i_h=5%、i_f=2% → e≈6.994；本国利率升到 6% → 升值；外国利率升到 3% → 贬值；X=−20、Y=4 → e*=5。

### 13. 完整的多部门集成模型（MACRO）

六部门（家庭、企业、银行、央行、政府、国外）× 五工具（存款、贷款、准备金、国债、对外资产）。

一期之内：

- 政府赤字 = 支出 + 国债利息 − 税收 → 家庭与银行按份额购债融资；
- 银行按存款比例放贷，贷款创造等额存款；
- 经常账户顺差转化为银行对外资产；
- 银行利润按留存率进入权益。

**直接复用前文的定理**：

- `macro_sectoral_balance`：家庭储蓄 = 企业借款 + 赤字 + 对外资产增加 − 银行留存利润（来自 OPENBANK）；
- `macro_three_balances`：经常账户 = 私人净贷出 + 政府净贷出；
- `macro_deficit_financed`：赤字 = 家庭购债 + 银行购债 + Δ准备金；
- `macroPath_balanced`：路径上银行恒等式始终成立；
- `macro_world_zero`：六部门五工具存量矩阵列和为零，世界净值之和为零；
- `macro_bank_netWorth`：银行净值 = 权益。

**数值仿真**（g=20、t=18、rB=5%、shareH=1/2、γ=1/10、ca=2）：第 1 期赤字 3、放贷 10、存款 +13.5；第 2 期存款累积到 128.425，所有恒等式逐期成立。

### 14. 行为层、边界与工程验证

**行为层（MACROB）**：消费函数 C = α1·YD + α2·D 接入集成模型；家庭储蓄决定存款，企业借款为残差：

- `macroB_consumption_consistent`：消费闭式解与行为方程一致；
- `macroB_saving_identity` / `macroBPath_sectoral`：每期部门平衡成立；
- 数值测试：C=24.5、S=4.5，第 1 期存款 103、贷款降至 79.5（企业净偿还）。

**长路径动态（格局验证）**：国债缺口 Gap = r·B + (G−T) 按 (1+r) 演化：

- `macroB_billGap_step`：Gap' = (1+r)·Gap；
- `macroB_gap_pow`：闭式解 Gap(n) = (1+r)ⁿ·Gap(0)；
- `macroB_gap_stays_zero`：缺口为零时沿路径永远为零（长路径稳态保持）；
- `macroB_gap_grows` / `macroB_gap_more_negative`：r>0 时正、负缺口都逐期放大——财政失衡具有自我强化性；
- `steady_bills_decrease_with_rate`：稳态债务 (T−G)/r 随利率上升而下降。

数值测试：Bh=30（缺口 −0.5）→ −0.525 → −0.55125…，每期精确乘 1.05；Python 独立实现（`scripts/simulate_macrob.py`）跑 10 期，缺口序列与 Lean 闭式解逐项一致，银行恒等式每步成立。

**参数扫描与敏感性（SENS）**：

- 提高税率 ⇒ 可支撑的稳态债务上升（`steady_bills_up_with_tax`）；
- 提高政府支出 ⇒ 稳态债务下降（`steady_bills_down_with_spending`）；
- 边际消费倾向 α1 越大，消费越高（`consumption_increases_with_mpc`）。

数值扫描（`scripts/sensitivity_scan.py`）：rB 从 2% → 5% → 8%，稳态债务 100 → 40 → 25，10 期缺口放大 1.22 → 1.63 → 2.16 倍；α1 从 0.4 → 0.5 → 0.6，消费 19.67 → 24.50 → 31.75——与 Lean 定理的单调性逐项一致。

**边界审计（EDGE）**：

- λ=0 / λ=1：对应资产存量冻结（`pc_bills_const_of_lambda_zero`、`pc_deposits_const_of_lambda_one`）；
- ρ=0：Lean 除以零约定使能力退化为 −D，必须显式排除（`capacity_of_rho_zero`）；
- r=0：PC 稳态退化为预算平衡 T=G；
- α1=1：消费行为退化，只要求 α2·D = −X（`alpha1_one_degeneracy`）。

**工程验证**：

- 项目自身 20 个 Lean 文件（另有本地引入的 3 个 Econlib 文件），无 `sorry` / `admit` / `axiom`（审计通过）；
- GitHub Actions CI（`.github/workflows/lean.yml`）：在 Ubuntu 上由 `scripts/ci_prepare.py` 把本地 Mathlib 路径替换为固定提交的 git 依赖，`lake update` 后获取 Mathlib 缓存并 `lake build`，再运行 `scripts/check_no_sorry.py` 复查审计。

### 15. 银行间市场与利率走廊（INTERBANK）

- **利率走廊**：i(x) = iD + (iL − iD)·x，x ∈ [0,1] 为流动性压力；恒有 iD ≤ i ≤ iL；压力上升、提高走廊上限或下限都会推高银行间利率；
- **银行间拆借**：准备金在两家银行间转移，系统总量不变（`transfer_total`）；
- **最后贷款人**：盈余行不足时，央行补足缺口 `cbLend = max(0, need − surplus)`，盈余 + 最后贷款恰好填平缺口（`last_resort_fills_gap`）。

数值测试：iD=1%、iL=5%，x=1/2 → 3%；压力 0.4 → 0.6，利率 2.6% → 3.4%；A=10、B=20 拆借 5 → 15/15，总量 30 不变；缺口 12、盈余 5 → 央行贷 7。

### 16. 政策冲击与冲击级测试

**SIM / PC 的一次性冲击**：

- SIM：一次性 G 增加 Δ，当期产出乘数为 1，偏离 `(1−α1−α2)Δ` 按 α1ⁿ 衰减；
- PC：一次性 G 增加 Δ，储蓄增加 Δ，H、B 分别增加 `(1−λ)Δ`、`λΔ`，产出乘数 `1/(1−α1)`（消费同步响应，乘数更大）。

**MACROB 的脉冲响应（冲击级）**：以国债缺口 Gap = r·B + (G−T) 为观测变量，冲击期替换参数、之后恢复基线：

- 一次性支出 +Δ：冲击期缺口增加 r·Δ，此后按 (1+r) 放大——`shock_effect`：effect(n) = r·Δ·(1+r)ⁿ；
- 一次性增税 +Δ：对称地下降 r·Δ——`taxShock_effect`：effect(n) = −r·Δ·(1+r)ⁿ；
- 永久支出 +Δ：每期都加 Δ，累积效应 effect(n) = Δ·[(1+r)ⁿ − 1]——`permanentShock_effect`，逐期大于一次性冲击；
- 方向性：r>0、Δ>0 时一次性支出/永久支出抬高缺口（`shock_effect_positive`、`permanentShock_effect_positive`），增税压低缺口（`taxShock_effect_negative`）。

数值验证（Δ=2、r=5%、基线缺口 −0.5）：一次性支出使缺口 −0.425 → −0.44625（第 1、2 期），增税使 −0.625 → −0.65625，永久支出第 2 期相对基线 +0.205；`scripts/shock_scan.py` 用 Fraction 独立实现 10 期路径，与三条闭式解逐项一致。

### 17. 语义测试（非空转验证）

`Sfc/Tests.lean` 用具体数值把定理跑一遍，例如：

- SIM：G=T=20、α1=½、α2=0.1、Y=40、H=100 → 稳态成立、一步不动；非稳态 Y=30 一步回到 35；D(0)=−5、D(1)=−5/2；
- PC：T=22=G+r·B、Y=40、H=100、B=20 → 稳态一步不动；赤字情形货币与债券同步上升；
- 规则：τ=21（λ=0.5、r=0.1）时债务缺口一步归零。

### 18. Econlib 对接（聚合与市场出清）

[Econlib](https://github.com/danlyng/Econlib)（Daniel Lyng，v0.1.4-rc3，Apache-2.0）把聚合、偏好、博弈与一般均衡形式化。上游锁定 Lean/Mathlib `v4.29.0`，本项目使用 `v4.37.0-rc2`，无法直接作为 Lake 依赖；因此把与核算最相关的两个上游模块**原样引入** `Econlib/`（`AggregateFunctional`、`MarketClearing`），在 `Sfc/Bridge/Econlib.lean` 中做接口证明。

- `sectorAverage`：有限部门上的等权平均聚合，是 Econlib `AggregateFunctional` 的实例（归一化：常数 1 聚合成 1）；
- `bsheet_instrument_clears`：资产负债表每种工具的列和为零 ⇒ 正头寸聚合（需求）等于负头寸聚合（供给），即 `Econlib.Equilibrium.ClearsMarket`；
- `tmatrix_flow_clears`：交易矩阵每个 flow 的行和为零 ⇒ 收支两腿在同一出清接口下相等；
- `sectorAverage_netWorth_zero`：封闭经济净值之和为零 ⇒ Econlib 聚合视角下净值为零。

数值测试：两部门、两工具 `[5,−2; −5,2]`，工具 0 的正头寸与负头寸聚合相等；两部门统计量 (1,3) 的等权平均为 2。

**升级路径**：Econlib 发布支持 Lean v4.37 的版本后，删除本地 `Econlib/` 副本，在 `lakefile.lean` 中改为正常的 `require econlib from git ...`，桥接文件保持不变（只依赖上游命名空间）。

## 四、设计原则

1. **核算与行为分离**：`pcStepWith` 接收任意消费值，先证明纯核算恒等式；行为方程（`pcConsumption` 的闭式解）作为独立层注入，并被证明自洽（`pcStep_consumption_eq`）。
2. **有理数 ℚ、离散时间**：会计是精确的，避免浮点误差；SFC 本质是差分方程。
3. **最小依赖**：只导入所需 Mathlib 模块，在 4 GB 内存机器上也能编译。

## 五、构建

```powershell
# 环境：Lean 4 v4.37.0-rc2 + elan
$env:Path = "C:\lean-tools\mingit\cmd;C:\lean-tools\elan-home\bin;" + $env:Path
$env:ELAN_HOME = "C:\lean-tools\elan-home"
lake build
# 只构建本地引入的 Econlib 子集（可选）：
lake build Econlib
```

Mathlib 以本地路径依赖（见 `lakefile.lean`）。缓存与工具链安装步骤见项目提交历史或问作者。

> 4 GB 内存环境下请勿 `import Mathlib`（会 OOM）；本项目全部按需导入具体模块。

## 六、局限与后续

**当前局限**

- 无预期、不确定性与金融摩擦；
- 银行、开放经济、信贷周期等为模块化扩展，尚未汇入单一一般均衡闭环；
- Econlib 上游锁定 Lean v4.29，本项目 v4.37，暂以本地引入两模块的方式对接；
- 稳定性只针对债券缺口（货币存量由缺口累积，未单独列收敛定理）；
- 退化参数（α1 = 1、λ ∈ {0,1}）未覆盖。

**路线图**

1. ✅ 冲击级数值测试（一次性支出、一次性增税、永久支出的脉冲响应；`scripts/shock_scan.py` 交叉验证）；
2. ✅ Econlib 聚合/市场出清接口对接（第 18 节）；待上游升级到 Lean v4.37 后改为 Lake 依赖；
3. 技术报告：中文 v0.1 已完成（`docs/technical-report.md`）；arXiv 英文版待办。

## 八、许可

项目代码采用 Apache License 2.0（见 `LICENSE`）。本地引入的 Econlib 子集保留上游 Apache-2.0 许可（`Econlib/LICENSE`），归属说明见 `NOTICE` 与 `Econlib/README.md`。

## 七、参考

- Wynne Godley & Marc Lavoie, *Monetary Economics: An Integrated Approach to Credit, Money, Income, Production and Wealth*, Palgrave Macmillan, 2007; 2nd ed. 2012.
- Lean 4 / Mathlib：https://leanprover-community.github.io/
- Daniel Lyng, *Econlib: A Formal Library for Economic and Political Theory*, 2026（Lean 4 经济理论形式化参考）.
