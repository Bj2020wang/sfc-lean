# sfc-lean

![Lean CI](https://github.com/Bj2020wang/sfc-lean/actions/workflows/lean.yml/badge.svg)

> A Lean 4 formalization of stock-flow consistent (SFC) macroeconomic models.
> If the books do not balance, it does not compile.

[中文 README](README.md) · [Technical report (Chinese, with English abstract)](docs/technical-report.md) · [Paper draft](paper/main.md) · [Gap analysis](docs/gap-analysis.md)

## What this is

SFC models (Godley & Lavoie) are built on accounting identities: every transaction has a counterparty, every sectoral deficit corresponds to a change in net financial assets, and every balance sheet closes. In practice these identities are checked by hand or hidden behind simulation code, where numerical error can mask an accounting mistake.

`sfc-lean` turns the accounting layer into Lean 4 structures and theorems checked by the kernel. It then layers behaviour and dynamics on top, and proves steady states, closed-form paths, convergence/divergence, and shock responses over exact rationals.

The current release is a **core accounting and modelling kernel**, not a calibrated forecasting model. See the [gap analysis](docs/gap-analysis.md) for what is still missing relative to the full SFC model family.

## Highlights

- **Accounting kernel** — transaction matrices, balance sheets, ledgers, and sectoral budgets; conservation and closing theorems follow from the structures.
- **17 model modules** — SIM, PC (money + bonds), fiscal rules, open economy, net foreign assets, commercial banking and endogenous money, credit cycles, reserve requirements, floating exchange rates, interbank markets, a six-sector integrated model, behavioural consumption, and fiscal shocks.
- **Exact arithmetic** — all stocks, flows, and parameters live in `ℚ`; no floating-point error in the proofs.
- **Machine-checked** — 147 theorems/lemmas and 97 compile-time numerical examples; no `sorry`, `admit`, or custom axioms.
- **Independent cross-validation** — three Python implementations using `fractions.Fraction` reproduce the Lean closed forms period by period.
- **Econlib interface** — balance-sheet columns and transaction-matrix rows are proved to satisfy Econlib's `ClearsMarket` interface for aggregation and market clearing.

## Module map

| Area | Modules | Contents |
|:---|:---|:---|
| Kernel | `Sfc/Basic.lean` | transaction matrix, balance sheet, ledger, budget |
| Closed economy | `SIM`, `PC`, `Rule`, `Shock` | SIM, money + bonds, fiscal rules, one-off shocks |
| Open economy | `OPEN`, `NFA`, `FLOAT` | three balances, net foreign assets, floating exchange rates and UIP |
| Banking | `BANK`, `BANKPC`, `OPENBANK` | endogenous money, bank + PC, bank + open economy |
| Finance | `CREDIT`, `RESERVE`, `INTERBANK` | credit boom/bust, reserve requirements, interest-rate corridor and lender of last resort |
| Integration | `MACRO`, `MACROB` | six sectors × five instruments, behaviour, long-path debt dynamics, shock IRFs |
| Audit | `EDGE`, `SENS`, `Tests` | degenerate parameters, comparative statics, compile-time numerical instances |
| Interface | `Sfc/Bridge/Econlib.lean` | Econlib aggregation and market-clearing bridge |

## Selected results

- **SIM** — steady state iff `(1−α1)(Y−T) = α2·H` and `T = G`; deviations decay as `α1ⁿ`.
- **PC** — `b' = (1+λr)b + λ(G−T)`; the debt gap grows at `(1+λr)` and converges only if `|1+λr| < 1`.
- **Fiscal rule** — with `T = t₀ + τ(rB)`, the gap evolves at `1 + λr(1−τ)`; `τ = 1 + 1/(λr)` closes it in one period.
- **Open economy** — `CA = X − M =` private net lending + government net lending; net foreign assets accumulate by the current account.
- **Banking** — lending creates deposits and preserves `L + R = D + E`; loan write-offs are absorbed by bank equity.
- **Credit cycle** — leverage rises in a boom iff `γE² > mL²`; after a write-off, safe banks (`L < E`) de-lever while over-levered banks (`L > E`) lever up further.
- **Reserves** — maximum lending capacity is `R/ρ − D`; reserve injection raises it by `ΔR/ρ`.
- **Shocks** — one-off spending `rΔ(1+r)ⁿ`; one-off tax `−rΔ(1+r)ⁿ`; permanent spending `Δ((1+r)ⁿ−1)`.

## Build

Requirements: Lean 4 `v4.37.0-rc2`, elan, and Mathlib.

Local development uses a Mathlib checkout (see `lakefile.lean`):

```powershell
$env:Path = "C:\lean-tools\mingit\cmd;C:\lean-tools\elan-home\bin;" + $env:Path
$env:ELAN_HOME = "C:\lean-tools\elan-home"
Set-Location C:\Users\Administrator\workspaces\sfc-lean
lake build
```

CI uses a pinned Mathlib git dependency and the public Mathlib cache; see `.github/workflows/lean.yml` and `scripts/ci_prepare.py`.

## Verification

- `lake build` checks every definition, theorem, and numerical instance.
- `Sfc/Tests.lean` contains 97 compile-time examples; a wrong theorem statement fails the build.
- `scripts/simulate_macrob.py`, `scripts/sensitivity_scan.py`, and `scripts/shock_scan.py` independently reproduce paths and impulse responses with exact fractions.
- `scripts/check_no_sorry.py` (or the CI audit step) checks for `sorry`/`admit`/`axiom`.

## Econlib interface

Econlib pins Lean/Mathlib `v4.29.0`; this project uses `v4.37.0-rc2`. We therefore vendor two upstream modules unchanged (Apache-2.0, commit `d7bd947`) and prove the bridge in `Sfc/Bridge/Econlib.lean`:

- `bsheet_instrument_clears` — a zero-sum balance-sheet column yields `ClearsMarket` under the equal-weight `AggregateFunctional`;
- `tmatrix_flow_clears` — a zero-sum transaction-matrix row clears in the same sense;
- `sectorAverage_netWorth_zero` — aggregate net worth is zero in a closed economy.

When Econlib supports Lean `v4.37`, replace the vendored directory with a normal Lake dependency; the bridge file stays unchanged.

## Status

- Technical report (Chinese, English abstract): [docs/technical-report.md](docs/technical-report.md)
- Gap analysis against the full SFC model family: [docs/gap-analysis.md](docs/gap-analysis.md)
- Current focus: release `v0.1.0`, English paper, and deeper Econlib integration.

## License

The project is licensed under the Apache License, Version 2.0; see [LICENSE](LICENSE). The vendored Econlib subset retains its upstream license in [Econlib/LICENSE](Econlib/LICENSE); see [NOTICE](NOTICE).

## Citation

If you use this library, please cite the technical report:

```bibtex
@techreport{sfc-lean-2026,
  title  = {sfc-lean: Formalizing Stock-Flow Consistent Macroeconomic Models in Lean 4},
  author = {the sfc-lean contributors},
  year   = {2026},
  note   = {Technical report, https://github.com/Bj2020wang/sfc-lean}
}
```
