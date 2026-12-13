# Paper outline: A Machine-Checked Accounting Kernel for Stock-Flow Consistent Macroeconomics

**Status:** outline v0.1 (2026-12-13)  
**Target:** 8–12 page English paper, arXiv `econ.GN` (cross-list `cs.LO`)  
**Artifact:** `https://github.com/Bj2020wang/sfc-lean` (v0.1.0)  
**Positioning:** a formalization and engineering contribution, not a new economic theory and not a calibrated forecasting model.

---

## Working titles

1. **A Machine-Checked Accounting Kernel for Stock-Flow Consistent Macroeconomics** (preferred)
2. Formalizing Stock-Flow Consistent Macroeconomics in Lean 4: Accounting, Shock Responses, and an Econlib Interface
3. If the Books Do Not Balance, It Does Not Compile: A Lean 4 Kernel for SFC Models

---

## Draft abstract (≈170 words)

We present **sfc-lean**, a Lean 4 formalization of the accounting core of stock-flow consistent (SFC) macroeconomic models. The library encodes transaction matrices, balance sheets, ledgers, and sectoral budgets as dependent structures; conservation, closing, and net-lending identities then follow from the structures rather than from hand-checked algebra. On this kernel we formalize selected behavioural and dynamic models: SIM, PC (money and bonds), fiscal rules, open-economy accounting, commercial banking and endogenous money, credit cycles, reserve requirements, floating exchange rates, a six-sector integrated model, and fiscal shock responses. All stocks, flows, and parameters are exact rationals. The development contains 147 theorems and lemmas and 97 compile-time numerical examples, checked by Lean's kernel with no `sorry` or custom axioms. We derive closed-form impulse responses for one-off spending, one-off tax, and permanent spending shocks, and cross-validate them with independent exact-arithmetic simulations. Finally, we connect SFC balance-sheet columns and transaction rows to Econlib's aggregation and market-clearing interface, showing that zero-sum accounting identities are market-clearing statements. The contribution is a reusable, auditable accounting kernel, not a calibrated forecasting model.

**Keywords:** stock-flow consistent models; Lean 4; formal verification; macroeconomic accounting; fiscal shocks; Econlib

---

## Core claims (what the paper does and does not claim)

**C1 (accounting).** SFC accounting can be encoded so that a violation of stock-flow consistency is a type error or an unprovable goal; the kernel is reusable across models.

**C2 (dynamics).** Selected SFC dynamic results—steady states, closed-form paths, convergence/divergence, and fiscal impulse responses—can be proved exactly over `ℚ`.

**C3 (interoperability).** SFC balance-sheet columns and transaction-matrix rows instantiate Econlib's `ClearsMarket` interface after splitting net positions into asset and liability parts.

**C4 (trust).** The artifact is machine-checked (no `sorry`/`admit`/custom axioms), exercised by compile-time numerical instances, cross-validated by independent exact-arithmetic scripts, and built in CI.

**Do not claim:** a new macroeconomic theory; empirical calibration; a full Godley–Lavoie model family; a complete general-equilibrium embedding; or that the Econlib PR is merged.

---

## Section plan and page budget

| § | Section | Pages | Core content |
|:--:|:---|:---:|:---|
| 1 | Introduction | 1.5 | SFC accounting problem; why machine checking; contributions; artifact |
| 2 | Background and related work | 1.0 | Godley–Lavoie; SFC literature; Lean 4/Mathlib; Econlib; related formalizations |
| 3 | Formalization design | 1.5 | Kernel structures; three layers; exact rationals; module map |
| 4 | Selected model results | 2.0 | SIM, PC, banking/open accounting, six-sector integration |
| 5 | Shock-level impulse responses | 1.5 | One-off spending/tax, permanent spending; derivations and cross-checks |
| 6 | Econlib interface | 1.0 | AggregateFunctional, ClearsMarket; bridge theorems; version pinning |
| 7 | Verification methodology | 1.0 | No sorry/axiom; compile-time examples; Python cross-validation; CI |
| 8 | Discussion and limitations | 0.75 | Scope, threats to validity, relation to full SFC |
| 9 | Conclusion | 0.5 | What is reusable; what comes next |
| — | References | 1.0 | ~20–25 entries |
| A | Appendix | 1–2 | Theorem index, reproduction commands, module counts |

Total: 11–13 pages including references and appendix; trim §4/§7 if needed.

---

## Detailed section content

### 1. Introduction (1.5 pp)

- **Hook:** SFC models are sold on accounting coherence, yet the accounting is usually checked by hand or hidden in simulation code. Numerical error can mask a stock-flow inconsistency.
- **Problem:** As models grow, three error classes appear: flow–stock mismatch, sectoral deficit vs. financial-asset change mismatch, and simulation drift.
- **Idea:** Treat the accounting layer as a typed kernel; if the books do not balance, the proof does not compile.
- **Contributions (C1–C4)** — one paragraph each, with pointers to sections.
- **Artifact and status:** public repo, v0.1.0, Apache-2.0, CI; technical report and gap analysis available.
- **Roadmap:** §2 background, §3 design, §4–5 results, §6 interface, §7 verification, §8 limits.

**Figure 1:** layer diagram (kernel → models → behaviour/dynamics → external interface).

### 2. Background and related work (1.0 pp)

- **SFC models:** Godley & Lavoie (2007/2012); transaction-flow matrix, balance-sheet matrix, sectoral budgets, stock-flow norms. Cite Nikiforos & Zezza (2017) survey.
- **Formal economics:** Econlib (Lyng 2026) for preferences, game theory, mechanism design, general equilibrium; note its Mathlib/Lean version pin.
- **Proof assistants in economics:** brief survey; distinguish this paper's accounting/dynamic focus from optimisation/GE existence results.
- **Lean 4 and Mathlib:** dependent type theory, kernel checking, exact rationals, `Tendsto`; why not Coq/Isabelle (engineering choice, not a claim of superiority).
- **Gap:** no reusable, machine-checked SFC accounting kernel connecting to an existing formal economics library.

**Action item:** run a literature check for prior Coq/Isabelle/Lean formalizations of SFC or national accounting; cite or explicitly state the search scope.

### 3. Formalization design (1.5 pp)

- **Kernel structures:** `TMatrix` (row sums zero), `BSheet` (column sums zero), `Ledger` (opening + flows = closing), `Budget` (net lending).
- **Three theorems as the accounting base:** `total_net_worth_zero`, `closing_balanced`, `total_net_lending_zero`.
- **Three layers:** accounting (`pcStepWith`), behaviour (`pcConsumption`, consistency theorem), dynamics (`pcPath`, steady state, closed forms).
- **Exactness:** all values in `ℚ`; discrete time; `Tendsto` only for convergence statements.
- **Design principles:** accounting/behaviour separation; minimal imports for a 4 GB machine; compositional modules.
- **Module map:** table or compact figure (17 model modules + kernel + tests + bridge).

**Listing 1:** core `TMatrix`/`BSheet` definitions (≈15 lines).

### 4. Selected model results (2.0 pp)

Do **not** catalogue all 17 modules. Select four representative threads:

1. **SIM and PC:** steady-state conditions; `D(n)=α1ⁿD(0)`; `b'=(1+λr)b+λ(G−T)`; convergence iff `|1+λr|<1`.
2. **Fiscal rule:** `T=t₀+τ(rB)`; gap factor `1+λr(1−τ)`; one-step rule `τ=1+1/(λr)`.
3. **Banking and open economy:** lending creates deposits; `L+R=D+E`; household saving = firm borrowing + deficit + NFA change − retained profits; three balances.
4. **Six-sector integration and behavioural layer:** `macro_sectoral_balance`, `macro_world_zero`, `macroPath_balanced`; consumption `C=α1YD+α2D`; gap `Gap=rB+(G−T)`.

For each: state the theorem, the economic reading, and one numerical witness. Use a compact table linking theorem names to claims.

**Table 1:** model thread → key theorem → economic interpretation.

### 5. Shock-level impulse responses (1.5 pp)

- **Setup:** `Gap = rB + (G−T)`; baseline gap `Gap(n)=(1+r)ⁿGap(0)`.
- **One-off spending +Δ:** shock-period gap increases by `rΔ`, then compounds at `1+r`; `effect(n)=rΔ(1+r)ⁿ`.
- **One-off tax +Δ:** symmetric; `effect(n)=−rΔ(1+r)ⁿ`.
- **Permanent spending +Δ:** debt difference recurrence `D_{j+1}=(1+r)D_j+Δ`; `effect(n)=Δ((1+r)ⁿ−1)`.
- **Derivation:** show the recurrence and induction proof at the level of the paper; point to Lean theorem names.
- **Cross-validation:** Python `Fraction` paths for 10 periods; table of values; exact equality.
- **Economic reading:** permanent shocks dominate transitory ones from period 2; debt-financed spending has no self-correcting term in this closure.
- **Scope caveat:** deterministic, no expectations, no price feedback.

**Figure 2:** IRF paths for spending/tax/permanent (three lines or two panels).  
**Table 2:** numerical IRF values and Lean/Python agreement.

### 6. Econlib interface (1.0 pp)

- **Why Econlib:** existing Lean economics library; preferences/GE/aggregation; interface opportunity.
- **Version constraint:** Econlib pins Lean/Mathlib v4.29; artifact uses v4.37; hence a vendored subset of two modules, with attribution and byte-level check.
- **Definitions:** `AggregateFunctional`, `aggregateDemand`, `aggregateSupply`, `ClearsMarket`.
- **Bridge construction:** `sectorAverage`; asset/liability split; `sum_asset_eq_sum_liability`; `clears_of_sum_zero`.
- **Theorems:** `bsheet_instrument_clears`, `tmatrix_flow_clears`, `sectorAverage_netWorth_zero`.
- **Interpretation:** zero-sum accounting rows/columns are market-clearing statements; not a full GE embedding.
- **Upstream contribution:** an open pull request to Econlib adding an SFC accounting example; status at submission time (do not claim merged).

**Table 3:** SFC object → Econlib object → theorem.

### 7. Verification methodology (1.0 pp)

- **Kernel check:** `lake build`; no `sorry`/`admit`/custom axioms; audit script.
- **Compile-time semantics:** 97 `example`s; theorem statements are falsifiable by computation.
- **Independent numerical cross-validation:** `simulate_macrob.py`, `sensitivity_scan.py`, `shock_scan.py` using `Fraction`; exact equality assertions.
- **Degenerate cases:** `EDGE` module (λ=0/1, ρ=0, r=0, α1=1).
- **CI:** GitHub Actions on Ubuntu, pinned Mathlib git dependency, Mathlib cache, build + audit.
- **What this does and does not establish:** proves formal statements and model fidelity to the implemented equations; does not establish empirical validity.

**Table 4:** verification layer → tool → what it catches.

### 8. Discussion and limitations (0.75 pp)

- **Scope:** core accounting + selected dynamics; not the full Godley–Lavoie model family.
- **No expectations, uncertainty, financial frictions, production/inflation, calibration.**
- **Modules are compositional, not one closed GE system.**
- **Stability results focus on debt gaps, not the full state vector.**
- **Econlib bridge is interface-level and version-pinned; PR not yet merged.**
- **Threats to validity:** formalisation fidelity; simplifications; toolchain/CI reproducibility; no empirical test.
- **What would change the claims:** calibration/backtesting, full-system stability, production/inflation, full Econlib GE embedding.

### 9. Conclusion (0.5 pp)

- Restate C1–C4.
- The value is a reusable, auditable accounting kernel plus a template for connecting SFC accounting to formal economics libraries.
- Next steps: unified transaction/revaluation matrix, full-system stability, behaviour/production/inflation, calibration, English arXiv and community feedback.

---

## References (target 20–25)

Core:

1. Godley & Lavoie, *Monetary Economics*, 2007/2012.
2. Nikiforos & Zezza, “Stock-flow consistent macroeconomic models: A survey,” *JES*, 2017.
3. de Moura & Ullrich, “The Lean 4 theorem prover and programming language,” CADE 2021.
4. Mathlib Community, “The Lean mathematical library,” CPP 2020.
5. Lyng, *Econlib: A Formal Library for Economic and Political Theory*, 2026 (repo + paper).

Add during literature check:

- Prior SFC formalizations (if any) in Coq/Isabelle/Lean.
- Formal accounting / national-accounting formalizations.
- Lean formalizations in economics/finance (e.g., auction theory, mechanism design).
- Reproducibility/artifact papers in formal methods (for the artifact appendix).

---

## Figures and tables

| Item | Content | Status |
|:---|:---|:---|
| Fig. 1 | Layered architecture and module map | draft from README |
| Fig. 2 | Shock IRFs (spending/tax/permanent) | generate from `shock_scan.py` |
| Table 1 | Model thread → theorem → interpretation | draft |
| Table 2 | IRF values, Lean vs Python | generate |
| Table 3 | SFC ↔ Econlib mapping | draft |
| Table 4 | Verification matrix | draft |
| Listing 1 | Core kernel definitions | extract from `Basic.lean` |

---

## Writing plan (2–3 weeks)

**Week 1 — technical core**
- Draft §3 (design), §4 (model results), §5 (IRFs).
- Extract theorem inventory and numerical tables; generate Fig. 2.
- Finalize the literature-check list.

**Week 2 — context and interface**
- Draft §1, §2, §6, §7.
- Write the abstract last; align claims with the actual artifact.
- Add artifact/reproduction appendix and license/attribution statement.

**Week 3 — polish and submit**
- Internal read for overclaims; check every theorem name against the repo.
- References, formatting, page budget; arXiv `econ.GN` + `cs.LO`.
- Announce on Lean Zulip/Econlib discussions; invite feedback.

---

## Open decisions for the author

1. **Authorship/affiliation:** use GitHub handle, real name, or both?
2. **Feature set:** keep the paper to SIM/PC + banking/open accounting + IRFs + Econlib, or add the credit-cycle/reserve results?
3. **Econlib PR:** wait for review before submitting the paper, or submit now and cite it as an open PR?
4. **Venue:** arXiv only, or also a workshop/journal after feedback?
5. **English style:** British or American spelling; notation (`ℚ` vs `\mathbb{Q}`).

---

## Submission checklist

- [ ] Every theorem name in the paper exists in the tagged artifact.
- [ ] All numerical claims reproduce from `scripts/`.
- [ ] No claim that the Econlib PR is merged.
- [ ] License and Econlib attribution correct.
- [ ] Artifact tag/DOI (Zenodo) if available.
- [ ] Abstract ≤ 200 words; page count within target.
- [ ] References complete and consistent.
- [ ] arXiv category and cross-list set (`econ.GN`, `cs.LO`).
