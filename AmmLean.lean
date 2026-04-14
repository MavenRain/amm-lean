import AmmLean.Basic
import AmmLean.Invariant
import AmmLean.NoDrain
import AmmLean.PriceImpact
import AmmLean.Liquidity

/-!
# Constant-Product AMM: Formal Verification in Lean 4

Machine-checked proofs of safety properties for Uniswap-style
constant-product automated market makers (x * y = k).

## Motivation

Automated market makers are the backbone of decentralized finance.
The constant-product invariant `reserve_x * reserve_y = k` governs
every swap, liquidity addition, and liquidity removal.  Bugs in AMM
implementations have led to hundreds of millions in lost funds.
This library proves, at the mathematical level, that the core AMM
operations preserve the properties that keep pools solvent.

## Modules

  * `Basic` -- core definitions: `Pool`, `constantProduct`, `swap`,
    `swapWithFee`, `addLiquidity`, `removeLiquidity`
  * `Invariant` -- the constant product is preserved exactly by
    no-fee swaps and increases monotonically with fees
  * `NoDrain` -- a sequence of swaps cannot extract more total
    value than the pool holds
  * `PriceImpact` -- larger swaps always suffer worse effective
    price (price impact monotonicity)
  * `Liquidity` -- LP share addition and removal preserve pro-rata
    claims on the underlying reserves

## Design

The AMM is modeled over an abstract `LinearOrderedField`, capturing
the algebraic structure needed for division, ordering, and the
constant-product formula.  This abstraction covers both `Rat` and
`Real`, and the theorems instantiate to either.

Integer rounding analysis (as in a real EVM uint256 implementation)
is out of scope; the field model captures the continuous invariants
that the integer implementation must approximate.

## Proof style

All tactic proofs use kan-tactics exclusively (no standard Lean 4
tactics in any `by` block).  Term-mode proof terms are permitted.

## References

  * Uniswap V2 Whitepaper, Adams et al., 2020
  * "An analysis of Uniswap markets", Angeris et al., 2019
  * J. Thaler, "Proofs, Arguments, and Zero-Knowledge", Ch. 4
    (for the broader FV methodology)
-/
