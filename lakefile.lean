import Lake
-- Lake configuration for amm-lean
--
-- Formal verification of constant-product AMM safety properties.
--
-- Depends on:
--   * Mathlib4 -- ordered field arithmetic, Finset, big operators.
--   * kan-tactics -- proof tactic library (local sibling directory).
--
-- autoImplicit is disabled project-wide to avoid accidental
-- free-variable introduction.
open Lake DSL

package AmmLean where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib AmmLean where
  srcDir := "."

-- Pin Mathlib to the same commit as sibling projects (zkml-sumcheck-lean)
-- for lean-toolchain v4.30.0-rc1.  Use `lake exe cache get` after `lake
-- update` to download precompiled oleans instead of rebuilding.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "c290b55c6ec09dd4a2afce6d695b90c6d8ec16fb"

require «kan-tactics» from git
  "https://github.com/MavenRain/kan-tactics.git" @ "5c238e121ca21cf296af3a4e7ee4f76103bb53e6"
