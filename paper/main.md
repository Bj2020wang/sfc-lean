# A Machine-Checked Accounting Kernel for Stock-Flow Consistent Macroeconomics

**Draft v0.1 — 2026-12-13 — comments welcome. Not submitted to arXiv.**

**Author:** Bj2020wang (affiliation to be added)

**Artifact:** <https://github.com/Bj2020wang/sfc-lean> (v0.1.0, Apache-2.0)

---

## Abstract

We present **sfc-lean**, a Lean 4 formalization of the accounting core of stock-flow consistent (SFC) macroeconomic models. The library encodes transaction matrices, balance sheets, ledgers, and sectoral budgets as dependent structures; conservation, closing, and net-lending identities then follow from the structures rather than from hand-checked algebra. On this kernel we formalize selected behavioral and dynamic models: SIM, PC (money and bonds), fiscal rules, open-economy accounting, commercial banking and endogenous money, credit cycles, reserve requirements, floating exchange rates, a six-sector integrated model, and fiscal shock responses. All stocks, flows, and parameters are exact rationals. The development contains 147 theorem and lemma declarations and 97 compile-time numerical examples, checked by Lean's kernel with no `sorry` or custom axioms. We derive closed-form impulse responses for one-off spending, one-off tax, and permanent spending shocks, and cross-validate them with independent exact-arithmetic simulations. Finally, we connect SFC balance-sheet columns and transaction rows to Econlib's aggregation and market-clearing interface, showing that zero-sum accounting identities are market-clearing statements. The contribution is a reusable, auditable accounting kernel, not a calibrated forecasting model.

**Keywords:** stock-flow consistent models; Lean 4; formal verification; macroeconomic accounting; fiscal shocks; Econlib

---

## 1. Introduction

Stock-flow consistent (SFC) models are built on a simple promise: every transaction has a counterparty, every sectoral deficit corresponds to a change in net financial assets, and every balance sheet closes. In the Godley–Lavoie tradition, this promise is enforced through a transaction-flow matrix, a balance-sheet matrix, and a set of sectoral budget constraints [1, 2]. The promise is also the main source of fragility. As a model grows, three error classes appear: flows and stocks fail to reconcile; a sectoral deficit does not match the implied financial-asset change; or a simulation drifts because a numerical residual silently absorbs an accounting mistake.

In practice, these identities are checked by hand or hidden inside simulation code. Neither approach scales. A hand check is only as reliable as the person doing it, and a simulation that “looks plausible” cannot distinguish a correct model from one whose accounts do not balance. The result is a gap between what an SFC model claims—accounting coherence—and what its implementation guarantees.

This paper closes that gap for the accounting layer by treating it as a typed kernel in Lean 4 [3]. If the books do not balance, the proof does not compile. The kernel is deliberately small: transaction matrices, balance sheets, ledgers, and sectoral budgets. On top of it we formalize selected behavioral and dynamic models, prove steady states and closed-form paths, derive fiscal impulse responses, and connect the accounting objects to an existing formal economics library.

### 1.1 Contributions

**C1 (accounting).** We encode the SFC accounting layer so that a violation of stock-flow consistency is a type error or an unprovable goal. The kernel is reusable across models; later modules instantiate it instead of re-proving accounting identities.

**C2 (dynamics).** We prove selected SFC dynamic results exactly over the rationals: steady-state conditions, closed-form paths, convergence or divergence of debt gaps, and fiscal shock responses.

**C3 (interoperability).** We show that SFC balance-sheet columns and transaction-matrix rows instantiate Econlib's `ClearsMarket` interface [5] after splitting net positions into asset and liability parts.

**C4 (trust).** The artifact is machine-checked (no `sorry`, `admit`, or custom axioms), exercised by compile-time numerical instances, cross-validated by independent exact-arithmetic scripts, and built in continuous integration.

### 1.2 Artifact and scope

The artifact is public at <https://github.com/Bj2020wang/sfc-lean> under Apache-2.0, with a v0.1.0 release, a Chinese technical report with an English abstract, and a gap analysis. The present paper is a focused English draft; it does not claim to cover the full Godley–Lavoie model family, and it does not claim empirical validity. Section 8 states the scope precisely.

The paper is organized as follows. Section 2 situates the work in the SFC and formal-economics literatures. Section 3 presents the kernel and design principles. Section 4 summarizes representative model results. Section 5 derives the shock-level impulse responses. Section 6 describes the Econlib interface. Section 7 reports the verification methodology. Section 8 discusses limitations, and Section 9 concludes.

---

## 2. Background and Related Work

### 2.1 Stock-flow consistent models

SFC models represent an economy as a set of sectors and instruments. A transaction-flow matrix records, for each flow, the net amount received or paid by each sector; its rows sum to zero. A balance-sheet matrix records, for each instrument, each sector’s net position; its columns sum to zero in a closed economy. Sectoral budget constraints connect flows to changes in stocks. Godley and Lavoie [1] develop the framework through a sequence of benchmark models, from the simple SIM model to open-economy, banking, and portfolio models; Nikiforos and Zezza [2] survey the literature and its methodological commitments.

The accounting layer is analytically prior to behavior: it says what must be true for any behavioral specification. This is exactly the layer that benefits most from machine checking, because it is combinatorial, repetitive, and easy to get wrong as models grow.

### 2.2 Formal economics and Lean

Econlib [5] is a Lean 4 library for formal political economy. It covers preferences, probability, optimization, game theory, mechanism design, social choice, and general equilibrium, and includes machine-checked versions of central results such as Arrow's impossibility theorem and Arrow–Debreu existence. Econlib is built on Mathlib [4] and pins a specific Lean/Mathlib toolchain.

Lean 4 [3] is a dependent type theory with a small trusted kernel; proofs are terms checked by the kernel. Mathlib provides the mathematical library—ordered fields, finite sums, topology, limits—needed for both accounting identities and convergence statements. The choice of Lean is an engineering choice, not a claim of superiority over Coq or Isabelle; it reflects the availability of Mathlib and of an active formal-economics library.

### 2.3 The gap

The SFC literature supplies the accounting objects and the benchmark models. The formal-economics literature supplies reusable libraries and general-equilibrium results. What is missing is a reusable, machine-checked **SFC accounting kernel** that (i) makes stock-flow consistency a proof obligation, (ii) supports selected dynamic results, and (iii) connects to an existing formal-economics library. This paper reports an artifact that fills part of that gap.

A systematic literature check for prior Coq/Isabelle/Lean formalizations of SFC or national accounting is pending. This draft therefore does not claim to be the first formalization of accounting identities; it claims a specific, reusable Lean 4 kernel and a set of machine-checked SFC results.

---

## 3. Formalization Design

### 3.1 The kernel

The kernel consists of four structures. A transaction matrix records a finite set of flows across a finite set of sectors; each flow’s row sums to zero. A balance sheet records each sector’s net position in each instrument; each instrument’s column sums to zero in a closed economy. A ledger records opening stocks, flows, and closing stocks, with a pointwise evolution equation. A budget connects a sector’s net lending to its income and expenditure.

```lean
structure TMatrix (F S : ℕ) where
  val : Fin F → Fin S → ℚ
  balanced : ∀ f : Fin F, ∑ s : Fin S, val f s = 0

structure BSheet (S I : ℕ) where
  val : Fin S → Fin I → ℚ
  balanced : ∀ i : Fin I, ∑ s : Fin S, val s i = 0
```

Three theorems form the accounting base:

- `total_net_worth_zero`: in a closed economy, the sum of sectoral net worth is zero;
- `closing_balanced`: if opening stocks and current flows are column-balanced, closing stocks are column-balanced;
- `total_net_lending_zero`: if every instrument’s flow column sums to zero, the sum of sectoral net lending is zero.

Later modules reuse these structures or prove instances of them. They do not re-derive the accounting identities.

### 3.2 Three layers

The development separates three layers.

1. **Accounting.** Given an arbitrary behavioral input, how do the books move? For example, `pcStepWith` accepts an arbitrary consumption value and proves that sectoral net lending sums to zero and that the bank identity is preserved.
2. **Behavior.** Consumption, portfolio allocation, and credit rules are injected as explicit functions. For example, `pcConsumption` gives a closed-form consumption rule and `pcStep_consumption_eq` proves that the rule is consistent with the behavioral equation.
3. **Dynamics.** A one-period map is iterated into a path, and steady states, closed-form solutions, and convergence or divergence are proved.

This separation localizes errors: accounting theorems hold for any behavior, and behavioral theorems depend only on explicit parameters and hypotheses.

### 3.3 Exact rationals and discrete time

All stocks, flows, and parameters are rational numbers. SFC models are discrete-time difference equations, and rational arithmetic is exact: addition, multiplication, and comparison introduce no floating-point error. This makes `norm_num` a useful compile-time oracle for concrete instances and lets the Python cross-checks use `fractions.Fraction` and compare exactly with the Lean closed forms. Real analysis is used only where a convergence statement requires a topological limit (for example, `pcBGap_tendsto_zero`).

### 3.4 Module map

| Layer | Modules | Content |
|:---|:---|:---|
| Kernel | `Basic` | transaction matrix, balance sheet, ledger, budget |
| Closed economy | `SIM`, `PC`, `Rule`, `Shock` | SIM, money and bonds, fiscal rules, one-off shocks |
| Open economy | `OPEN`, `NFA`, `FLOAT` | three balances, net foreign assets, floating exchange rates and UIP |
| Banking | `BANK`, `BANKPC`, `OPENBANK` | endogenous money, bank + PC, bank + open economy |
| Finance | `CREDIT`, `RESERVE`, `INTERBANK` | credit boom/bust, reserve requirements, interest-rate corridor |
| Integration | `MACRO`, `MACROB` | six sectors × five instruments, behavior, debt dynamics, shocks |
| Audit | `EDGE`, `SENS`, `Tests` | degenerate parameters, comparative statics, numerical instances |
| Interface | `Bridge/Econlib` | Econlib aggregation and market-clearing bridge |

The artifact contains 20 Lean files in the `Sfc` library (2,561 lines), plus a vendored three-file Econlib subset. The 147 theorem and lemma declarations include auxiliary lemmas; the 97 `example`s are compile-time numerical instances.

---

## 4. Selected Model Results

We do not catalogue all 17 model modules. We select four threads that illustrate the kernel: closed-economy dynamics, fiscal rules, banking and open-economy accounting, and the integrated six-sector model.

### 4.1 SIM and PC

The SIM model has consumption

$$
C = \alpha_1 (Y_{-1}-T) + \alpha_2 H_{-1}, \qquad Y = C + G, \qquad H' = H + Y - T - C.
$$

The steady state is characterized by `steady_iff`: $(1-\alpha_1)(Y-T)=\alpha_2 H$ and $T=G$. Off steady state, the deviation follows $D(n)=\alpha_1^n D(0)$ (`simGap_pow`), and it converges to zero when $|\alpha_1|<1$ (`simGap_tendsto_zero`). Budget imbalance means the money stock changes every period; budget balance plus a marginal propensity below one means deviations decay geometrically.

The PC model adds government bonds. The financing identity is

$$
\Delta H + \Delta B = G + rB - T.
$$

The steady state (`pcSteady_iff`) requires $T=G+rB$ and $(1-\alpha_1)(Y-G)=\alpha_2 H$. Debt evolves as

$$
b' = (1+\lambda r)b + \lambda(G-T),
$$

and the debt gap follows `pcBGap_path`: $Gap(n)=(1+\lambda r)^n Gap(0)$. Convergence holds exactly when $|1+\lambda r|<1$ (`pcBGap_tendsto_zero`). With $\lambda,r>0$, the gap compounds—this is the formal reason a fiscal rule is needed.

### 4.2 Fiscal rules

A tax rule that responds to interest payments,

$$
T = t_0 + \tau(rB),
$$

changes debt dynamics to

$$
b' = \bigl(1+\lambda r(1-\tau)\bigr)b + \lambda(G-t_0).
$$

The stability condition is $|1+\lambda r(1-\tau)|<1$ (`ruleGap_tendsto_zero`); with $\lambda,r>0$ it requires $\tau>1$, i.e. taxing interest more than one-for-one. The rule $\tau=1+\frac{1}{\lambda r}$ closes the gap in one period (`ruleGap_one_step_zero`).

### 4.3 Banking and the open economy

The banking module uses five sectors (households, firms, banks, the central bank, and the government) and four instruments (deposits, loans, reserves, and government bonds). Each instrument’s assets equal its liabilities, and sectoral net worth sums to zero (`bank_world_balanced`). At the flow level, lending creates deposits: an increase $\Delta$ in loans is matched by an increase $\Delta$ in deposits, and the bank identity $L+R=D+E$ is preserved (`lend_balanced`, `lend_creates_deposits`). A loan write-off reduces loans and equity together.

Integrating banks with PC yields the upgraded sectoral balance

$$
\text{household saving} = \text{firm borrowing} + \text{government deficit} - \text{retained bank profits}
$$

(`sectoral_balance_with_banks`). Adding foreign assets yields

$$
CA = \Delta F_h + \Delta F_b = \text{private net lending} + \text{government net lending},
$$

equivalently, household saving equals firm borrowing plus the deficit plus the change in foreign assets minus retained bank profits (`open_household_saving_eq`). These are the SFC identities that the kernel makes routine.

### 4.4 Six-sector integration and behavior

The `MACRO` module combines six sectors (households, firms, banks, the central bank, the government, and the rest of the world) with five instruments (deposits, loans, reserves, government bonds, and foreign assets). It reuses the earlier accounting theorems as instances: `macro_sectoral_balance`, `macro_three_balances`, `macro_deficit_financed`, `macroPath_balanced`, and `macro_world_zero`.

The `MACROB` module adds a consumption function $C=\alpha_1 YD+\alpha_2 D$, lets household saving determine deposits, and treats firm borrowing as the residual. The government debt gap

$$
Gap = rB + (G-T)
$$

satisfies `macroB_billGap_step`: $Gap'=(1+r)Gap$, with closed form $Gap(n)=(1+r)^n Gap(0)$ (`macroB_gap_pow`). A zero gap stays zero along the path (`macroB_gap_stays_zero`); positive and negative gaps both grow in absolute value when $r>0$ (`macroB_gap_grows`, `macroB_gap_more_negative`).

| Thread | Key theorem | Economic reading |
|:---|:---|:---|
| SIM | `steady_iff`, `simGap_pow` | budget balance plus MPC below one gives geometric decay |
| PC | `pcSteady_iff`, `pcBGap_path` | interest-bearing debt compounds unless the primary balance offsets it |
| Fiscal rule | `ruleGap_one_step_zero` | an interest-responsive tax rule can close the gap in one period |
| Banking | `lend_creates_deposits` | loans create deposits; the bank identity is preserved |
| Open economy | `open_household_saving_eq` | saving = investment + deficit + NFA change − retained profits |
| Integration | `macro_world_zero` | the six-sector balance-sheet matrix has zero column sums |

---

## 5. Shock-Level Impulse Responses

The integrated model gives a clean laboratory for fiscal shocks. We observe the government debt gap

$$
Gap = rB + (G-T),
$$

where $B$ is the stock of government bonds and $r$ is the interest rate. We compare a shocked path with the baseline path and measure the difference in the gap at each horizon.

### 5.1 One-off spending shock

In the shock period, government spending is increased by $\Delta$; afterwards parameters return to baseline. The shock raises the deficit by $\Delta$, hence the bond stock by $\Delta$, and the gap (measured with baseline parameters) by $r\Delta$. Thereafter the gap compounds at $1+r$:

$$
\text{effect}(n) = r\Delta(1+r)^n, \qquad n=0,1,2,\dots
$$

This is `shock_effect`; positivity follows from $r>0,\Delta>0$ (`shock_effect_positive`), and the effect grows over time (`shock_effect_grows`).

### 5.2 One-off tax shock

A one-off tax increase of $\Delta$ is symmetric: the deficit falls by $\Delta$, the bond stock falls by $\Delta$, and the gap falls by $r\Delta$ in the shock period, then compounds:

$$
\text{effect}(n) = -r\Delta(1+r)^n.
$$

This is `taxShock_effect`; the sign theorem is `taxShock_effect_negative`.

### 5.3 Permanent spending shock

If spending is increased by $\Delta$ in every period, the debt difference $D_j$ between the shocked and baseline paths satisfies

$$
D_{j+1} = (1+r)D_j + \Delta, \qquad D_0=0.
$$

Solving the recurrence gives $D_n=\Delta\frac{(1+r)^n-1}{r}$, and the gap effect is

$$
\text{effect}(n) = rD_n = \Delta\bigl((1+r)^n-1\bigr).
$$

This is `permanentShock_effect`; positivity for $n>0$ is `permanentShock_effect_positive`. For $n\ge 2$ the permanent effect strictly exceeds the one-off effect at the same horizon.

### 5.4 Numerical cross-validation

Set $r=5\%$ and $\Delta=2$, with a baseline gap of $-0.5$. Table 1 reports the effects. `scripts/shock_scan.py` implements the same model with `fractions.Fraction` and asserts equality with the three closed forms for ten periods; every bank identity is checked at every step.

**Table 1. Fiscal impulse responses (effect on the debt gap).**

| Period $n$ | One-off spending | One-off tax | Permanent spending |
|:---:|:---:|:---:|:---:|
| 1 | $0.1$ | $-0.1$ | $0.1$ |
| 2 | $0.105$ | $-0.105$ | $0.205$ |
| 3 | $0.11025$ | $-0.11025$ | $0.31525$ |
| 4 | $0.1157625$ | $-0.1157625$ | $0.4310125$ |

The shock-period gap levels are $-0.425$ (spending) and $-0.625$ (tax); the second-period levels are $-0.44625$ and $-0.65625$. These values appear in `Sfc/Tests.lean` as compile-time examples.

The economic reading is deliberately narrow. In this closure, debt-financed spending has no self-correcting term: a one-off shock leaves a permanently higher debt stock, and the gap effect grows because interest compounds. A permanent shock accumulates a larger debt stock and therefore dominates a transitory shock from the second period onward. The result is a statement about the accounting–dynamic closure, not an empirical estimate.

---

## 6. Econlib Interface

### 6.1 Motivation and version constraint

Econlib [5] provides reusable formal infrastructure for preferences, game theory, mechanism design, social choice, and general equilibrium. Connecting SFC accounting to that infrastructure would let SFC models reuse definitions and theorems rather than reinvent them.

The obstacle is a toolchain mismatch. Econlib v0.1.4-rc3 pins Lean and Mathlib v4.29.0, while `sfc-lean` uses Lean v4.37.0-rc2. A direct Lake dependency would force a toolchain downgrade and a full Mathlib rebuild. We therefore vendor two small, self-contained Econlib modules unchanged—`AggregateFunctional` and `MarketClearing`—under Apache-2.0, record the upstream commit, and keep the bridge file dependent only on their public namespaces. When Econlib supports Lean v4.37, the vendored directory can be replaced by a normal dependency; the bridge file should remain unchanged.

### 6.2 Aggregation and market clearing

Econlib’s `PositiveLinearFunctional` is a positive, additive, homogeneous functional on real-valued statistics. Its unital refinement, `AggregateFunctional`, sends the constant $1$ to $1$. For a scalar good, `ClearsMarket A demand supply` means that aggregate demand equals aggregate supply:

$$
A.\text{aggregate}(\text{demand}) = A.\text{aggregate}(\text{supply}).
$$

### 6.3 The SFC bridge

We define an equal-weight aggregation functional on a finite set of sectors and split each net position $x$ into an asset part $\max(x,0)$ and a liability part $\max(-x,0)$. The identity

$$
\max(x,0) - \max(-x,0) = x
$$

gives, for any zero-sum vector $x$,

$$
\sum_s \max(x_s,0) = \sum_s \max(-x_s,0).
$$

Aggregating with the equal-weight functional yields `ClearsMarket`. The bridge theorems are:

- `bsheet_instrument_clears`: each zero-sum balance-sheet column clears as a market;
- `tmatrix_flow_clears`: each zero-sum transaction-matrix row clears as a market;
- `sectorAverage_netWorth_zero`: aggregate net worth is zero in a closed economy.

The bridge coerces rational net positions to real numbers at the Econlib boundary; the SFC side remains exact. The construction is interface-level: it shows that SFC accounting identities are market-clearing statements in Econlib’s sense. It does not claim a full embedding of SFC models into Econlib’s preference–general-equilibrium framework. That is a natural next step, not a current result.

### 6.4 Upstream contribution

We opened a pull request to Econlib adding a self-contained SFC accounting example under `EconlibExamples/Equilibrium/` [6]. The example reproduces the bridge construction for two sectors and two instruments, including a transaction row, and proves `ClearsMarket` for each zero-sum column or row. At the time of writing the PR is open and unmerged; this paper does not claim otherwise.

| SFC object | Econlib object | Bridge theorem |
|:---|:---|:---|
| balance-sheet column | aggregate demand/supply | `bsheet_instrument_clears` |
| transaction-matrix row | aggregate demand/supply | `tmatrix_flow_clears` |
| closed-economy net worth | `AggregateFunctional` | `sectorAverage_netWorth_zero` |

---

## 7. Verification Methodology

### 7.1 Kernel checking

Every definition and theorem is checked by Lean’s kernel. `lake build` is the primary verification command. A project-level audit checks that `Sfc/` and the vendored `Econlib/` subset contain no `sorry`, `admit`, or custom `axiom`. The audit is a script (`scripts/check_no_sorry.py`) and a CI step.

### 7.2 Compile-time semantics

`Sfc/Tests.lean` contains 97 `example`s. These are not runtime unit tests; they are proof obligations. A concrete numerical instance is stated as an equality, and `norm_num` must close it. If a theorem statement is wrong, or if the model’s arithmetic does not match the theorem, the build fails. Examples include SIM steady states, PC debt paths, credit-cycle leverage values, fiscal IRFs, and the Econlib bridge.

### 7.3 Independent numerical cross-validation

Three Python scripts implement the models independently with exact fractions:

| Script | What it checks | Method |
|:---|:---|:---|
| `simulate_macrob.py` | MACROB debt gap and bank identities over 10 periods | compare with $(1+r)^n Gap(0)$ |
| `sensitivity_scan.py` | comparative statics in the interest rate, tax, spending, and MPC | compare with Lean monotonicity theorems |
| `shock_scan.py` | one-off spending, one-off tax, and permanent spending IRFs | assert exact equality with the three closed forms |

This separates two questions: whether the Lean proofs are correct, and whether the formalization is faithful to the intended model. Lean answers the first; an independent implementation answers the second.

### 7.4 Degenerate cases and CI

The `EDGE` module checks degenerate parameters: $\lambda=0$ or $1$, $\rho=0$, $r=0$, and $\alpha_1=1$. These cases often trigger Lean’s division-by-zero conventions or make the economics degenerate; they must be excluded explicitly or given a degenerate conclusion.

GitHub Actions builds the project on Ubuntu. Because the local development setup uses a Windows Mathlib path, CI replaces it with a pinned Mathlib git dependency (`scripts/ci_prepare.py`), fetches the Mathlib cache, runs `lake build`, and then runs the audit. The v0.1.0 pipeline passes.

### 7.5 What verification establishes

The artifact establishes that the stated theorems follow from the stated definitions, and that the numerical instances are consistent with the theorems. It does not establish empirical validity, calibration, or that the model is the right model for a particular policy question. Those are separate questions, and Section 8 treats them as such.

---

## 8. Discussion and Limitations

**Scope.** The artifact is a core accounting and modelling kernel, not the full Godley–Lavoie model family. It covers SIM, PC, fiscal rules, open-economy accounting, banking and endogenous money, a credit cycle, reserve requirements, floating exchange rates, and a six-sector integration, but not portfolio choice, production and growth, inventories, wage–price dynamics, inflation, or a full two-country SFC model.

**Behavior and expectations.** Consumption is a simple rule; firm borrowing is a residual; bank behavior is rule-based. There are no expectations, uncertainty, financial frictions, or optimization-based microfoundations. The dynamic results should be read as properties of the accounting–behavioral closure, not as structural estimates.

**Composition, not general equilibrium.** The modules are compositional: later modules reuse earlier accounting theorems. They are not a single closed general-equilibrium system, and the Econlib bridge is interface-level rather than a full embedding.

**Stability.** Stability results focus on debt and deficit gaps. They do not establish stability of the full state vector (money, bonds, loans, deposits, capital, foreign assets) or uniqueness of equilibrium.

**Econlib and toolchains.** The bridge is limited to aggregation and market clearing because of the Lean v4.29/v4.37 mismatch. The upstream PR is open and unmerged. CI uses a pinned Mathlib commit; future toolchain updates may require adjustments.

**Empirical validity.** There is no calibration or backtesting. The numerical examples are semantic witnesses, not forecasts. A calibrated version would need data, a more detailed behavioral layer, and a serious validation exercise.

**Threats to validity.** The main threat is formalization fidelity: the Lean definitions must faithfully represent the intended SFC objects. The second is simplification: the model omits mechanisms that matter for policy. The third is reproducibility: a pinned toolchain and Mathlib commit are necessary but not sufficient for long-term reproducibility; an artifact archive with a DOI would help.

---

## 9. Conclusion

We have presented `sfc-lean`, a Lean 4 formalization of the accounting core of SFC macroeconomics. The kernel makes stock-flow consistency a proof obligation, supports selected dynamic and behavioral models, derives exact fiscal impulse responses, and connects SFC accounting rows and columns to Econlib’s market-clearing interface. The development is machine-checked, exercised by compile-time numerical instances, cross-validated by independent exact-arithmetic scripts, and built in CI.

The contribution is a reusable, auditable accounting kernel—not a new economic theory and not a calibrated forecasting model. The next steps are to complete the transaction matrix with revaluation accounts, prove stability for the full state vector, add behavior, production, and inflation, calibrate the model, and deepen the Econlib integration. The artifact and its documentation are public, and comments are welcome.

---

## References

[1] Wynne Godley and Marc Lavoie. *Monetary Economics: An Integrated Approach to Credit, Money, Income, Production and Wealth*. Palgrave Macmillan, 2007; 2nd edition, 2012.

[2] Michalis Nikiforos and Gennaro Zezza. “Stock-flow consistent macroeconomic models: A survey.” *Journal of Economic Surveys*, 31(5):1204–1239, 2017.

[3] Leonardo de Moura and Sebastian Ullrich. “The Lean 4 theorem prover and programming language.” In *Automated Deduction – CADE 28*, 2021.

[4] The Mathlib Community. “The Lean mathematical library.” In *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*, 2020.

[5] Daniel Lyng. *Econlib: A Formal Library for Economic and Political Theory*. 2026. Repository: <https://github.com/danlyng/Econlib>; paper: <https://lean4.party/econlib.pdf>.

[6] Bj2020wang. “Add an SFC accounting example: zero-sum columns/rows clear as markets.” Pull request to Econlib, 2026. <https://github.com/danlyng/Econlib/pull/1>.

[7] Jeremy Avigad, Leonardo de Moura, Soonho Kong, and Sebastian Ullrich. *Theorem Proving in Lean 4*. Lean community documentation, 2024–2026.

---

## Appendix A. Theorem Index (selected)

| Module | Representative theorems |
|:---|:---|
| `Basic` | `total_net_worth_zero`, `closing_balanced`, `total_net_lending_zero` |
| `SIM` | `steady_iff`, `simGap_pow`, `simGap_tendsto_zero` |
| `PC` | `pcSteady_iff`, `pcStep_b_eq`, `pcBGap_path`, `pcBGap_tendsto_zero` |
| `Rule` | `ruleGap_tendsto_zero`, `ruleGap_one_step_zero` |
| `OPEN` / `NFA` | `open_three_balances`, `open_world_balanced`, `nfaPath_mirror` |
| `BANK` / `BANKPC` / `OPENBANK` | `bank_world_balanced`, `lend_creates_deposits`, `open_household_saving_eq` |
| `CREDIT` | `boom_leverage_up_iff`, `bust_leverage_down`, `bust_leverage_up`, `creditPath_positive` |
| `RESERVE` | `reserve_constraint_iff`, `capacity_after_lending`, `reserve_injection_raises_capacity` |
| `FLOAT` | `revalue_conserves_world`, `clearingRate_unique`, `uip_holds` |
| `MACRO` | `macro_sectoral_balance`, `macro_three_balances`, `macro_world_zero`, `macroPath_balanced` |
| `MACROB` | `macroB_gap_pow`, `shock_effect`, `taxShock_effect`, `permanentShock_effect` |
| `Bridge/Econlib` | `bsheet_instrument_clears`, `tmatrix_flow_clears`, `sectorAverage_netWorth_zero` |

## Appendix B. Reproduction

```powershell
$env:Path = "C:\lean-tools\mingit\cmd;C:\lean-tools\elan-home\bin;" + $env:Path
$env:ELAN_HOME = "C:\lean-tools\elan-home"
Set-Location C:\Users\Administrator\workspaces\sfc-lean
lake build
python scripts\simulate_macrob.py
python scripts\sensitivity_scan.py
python scripts\shock_scan.py
python scripts\check_no_sorry.py
```

CI uses a pinned Mathlib git dependency; see `.github/workflows/lean.yml` and `scripts/ci_prepare.py`. The artifact is released as v0.1.0 under Apache-2.0.
