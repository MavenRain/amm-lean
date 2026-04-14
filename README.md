# amm-lean

Formal verification, in Lean 4, of the core safety properties of a
Uniswap V2-style constant-product automated market maker (AMM).

Every tactic proof uses [`kan-tactics`](../kan-tactics) exclusively.
No standard Lean 4 tactics appear in any `by` block.

## What is proved

The AMM is modelled over an abstract linearly ordered field `F`, so
the theorems hold for any numerical type satisfying
`[Field F] [LinearOrder F] [IsStrictOrderedRing F]`.  A pool carries
strict positivity witnesses for both reserves and the LP supply.

### 1. Constant-product invariant (`AmmLean/Invariant.lean`)

| Theorem | Statement |
|---|---|
| `swap_output_identity` | `(x + dx) * (y - y * dx / (x + dx)) = x * y` |
| `swap_preserves_product` | No-fee swap preserves `reserveX * reserveY` exactly |
| `swap_with_fee_increases_product` | Fee swap strictly increases `reserveX * reserveY` |

The no-fee case is pure field algebra.  The fee case factors through
the no-fee identity: the full input `dx` is deposited but only
`dx * (1 - fee)` determines the output, so the fee portion adds to
reserves without removing any output.

### 2. No-drain property (`AmmLean/NoDrain.lean`)

| Theorem | Statement |
|---|---|
| `swap_output_lt_reserveY` | Single swap output is strictly less than reserveY |
| `swap_output_with_fee_lt_reserveY` | Same bound holds with fees |
| `swap_output_pos` | Swap output is strictly positive |
| `reserveY_pos_after_swap` | ReserveY remains strictly positive after a swap |
| `constant_product_lower_bound` | Product after a no-fee swap equals product before |

The pool cannot be drained: since `dx / (x + dx) < 1`, the output
`y * dx / (x + dx)` is always strictly less than `y`.  Geometrically,
each swap moves along the hyperbola `x * y = k`, where neither
reserve ever reaches zero.

### 3. Price impact monotonicity (`AmmLean/PriceImpact.lean`)

| Theorem | Statement |
|---|---|
| `effective_price_eq` | `effective_price(dx) = y / (x + dx)` |
| `effective_price_lt_spot` | Effective price is strictly below spot for any `dx > 0` |
| `effective_price_decreasing` | `dx1 < dx2` implies `effective_price(dx2) < effective_price(dx1)` |
| `effective_price_pos` | Effective price is strictly positive |

Larger trades receive a strictly worse price per unit.  This is the
economic property that prevents arbitrageurs from draining pools in
one shot: the marginal cost of extraction grows with size.

### 4. LP share correctness (`AmmLean/Liquidity.lean`)

| Theorem | Statement |
|---|---|
| `add_liquidity_preserves_ratio` | `reserveY / reserveX` is unchanged after adding liquidity |
| `add_liquidity_preserves_price` | Spot price is unchanged after adding liquidity |
| `lp_share_proportional` | Minted LP tokens are proportional to deposit |
| `redeem_proportional_x` | `redeemX(lp) / reserveX = lp / totalLP` |
| `redeem_proportional_y` | `redeemY(lp) / reserveY = lp / totalLP` |
| `add_remove_roundtrip_x` | Adding `dx` then burning the minted LP returns exactly `dx` of X |
| `add_remove_roundtrip_y` | Adding `dx` then burning the minted LP returns exactly `dx * y / x` of Y |

Adding liquidity does not dilute existing LPs, and an
add-then-remove cycle is value-preserving.  No silent value capture,
no silent leakage.

## Module map

| Module | Contents |
|---|---|
| `AmmLean.Basic` | `Pool`, `constantProduct`, `swap`, `swapWithFee`, `addLiquidity`, `removeLiquidity`, `FeeRate` |
| `AmmLean.Invariant` | Constant product preservation and monotone fee increase |
| `AmmLean.NoDrain` | Single-swap output bounds and reserve positivity |
| `AmmLean.PriceImpact` | Effective price versus spot price, monotonicity in trade size |
| `AmmLean.Liquidity` | Ratio preservation, pro-rata redemption, add/remove roundtrip |

All operations on pools are `noncomputable` (they involve division
in an abstract field).  The goal is verification, not extraction.

## Build

```sh
lake exe cache get   # download precompiled Mathlib oleans
lake build
```

Requires:

- Lean toolchain `leanprover/lean4:v4.30.0-rc1`
- Sibling checkout of [`kan-tactics`](../kan-tactics) at `../kan-tactics`
- Mathlib4 pinned to commit `c290b55c6ec09dd4a2afce6d695b90c6d8ec16fb`

## Conventions

- `autoImplicit` is disabled project-wide.
- Tactic blocks use only `kan-tactics` (`kan_rw`, `kan_apply`,
  `kan_exact`).  Term-mode proofs are used where natural.
- No wildcards on `match` arms.
- If/else on `Bool`, never `match`.
- Option/Except instead of exceptions.
- Structured as a reusable Lake dependency: other projects can
  `require amm-lean from ...` in their lakefile.
