import Lake
open Lake DSL

package sfc

require mathlib from "C:/lean-tools/mathlib4"

@[default_target]
lean_lib Sfc

/-- Vendored subset of Econlib (Apache-2.0), see Econlib/README.md. -/
lean_lib Econlib
