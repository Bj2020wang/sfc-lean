# Vendored Econlib subset

This directory contains an unmodified subset of
[Econlib](https://github.com/danlyng/Econlib) — a Lean 4 library for formal political
economy by Daniel Lyng, licensed under Apache-2.0 (see `LICENSE`).

- Upstream commit: `d7bd9477476cade1c6695c8891746048ceddc52f` (`main`, version 0.1.4-rc3)
- Vendored modules:
  - `Math/LinearAlgebra/AggregateFunctional.lean`
  - `Equilibrium/MarketClearing.lean`

## Why vendored rather than a Lake dependency

Econlib pins Lean and Mathlib to `v4.29.0`, while `sfc-lean` uses Lean `v4.37.0-rc2` and a
local Mathlib checkout. Adding Econlib as a Lake dependency would force a toolchain downgrade
and a full Mathlib rebuild, so only the two small, self-contained aggregation/market-clearing
modules are vendored here. Their source is unchanged; the `module` headers, namespaces, and
copyright notices are retained.

`Sfc/Bridge/Econlib.lean` imports these modules and proves that SFC accounting identities
instantiate Econlib's `AggregateFunctional` and `ClearsMarket` interfaces. When Econlib
publishes a release compatible with Lean `v4.37`, replace this directory and the
`Econlib` library target with a normal `require` in `lakefile.lean`.
