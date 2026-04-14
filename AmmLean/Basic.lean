import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import KanTactics

/-!
# Constant-Product AMM: Core Definitions

Formalizes the state and operations of a Uniswap V2-style
constant-product automated market maker over an abstract
`LinearOrderedField`.

## Overview

1. **Pool state** (`Pool`).  Two reserves and a total LP supply.

2. **Constant product** (`constantProduct`).  The invariant
   `reserve_x * reserve_y` that governs all pool operations.

3. **Swap operations** (`swap`, `swapWithFee`).  Exchange one
   token for the other, preserving (or increasing) the constant
   product.  The no-fee variant preserves k exactly; the fee
   variant increases k because the full input is deposited but
   only the fee-adjusted amount determines the output.

4. **Liquidity operations** (`addLiquidity`, `removeLiquidity`).
   Deposit or withdraw both tokens proportionally, minting or
   burning LP shares.

## Design rationale

All operations are `noncomputable` because they involve division
in an abstract field.  This is fine: we are proving properties,
not extracting executable code.

The `Pool` structure carries positivity witnesses for both reserves
and the LP supply.  This avoids threading positivity hypotheses
through every theorem statement.

All tactic proofs use kan-tactics exclusively.
-/

set_option autoImplicit false

namespace AmmLean

/-! ## Pool state -/

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- A constant-product AMM pool over a linearly ordered field.

    Carries positivity witnesses to avoid threading them through
    every theorem.  A pool with zero reserves or zero LP supply
    is not a valid pool (it cannot execute swaps or redemptions). -/
structure Pool (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] where
  /-- Reserve of token X. -/
  reserveX : F
  /-- Reserve of token Y. -/
  reserveY : F
  /-- Total outstanding LP token supply. -/
  totalLP : F
  /-- Token X reserve is strictly positive. -/
  hx : 0 < reserveX
  /-- Token Y reserve is strictly positive. -/
  hy : 0 < reserveY
  /-- LP supply is strictly positive. -/
  hlp : 0 < totalLP

/-! ## Constant product -/

/-- The constant product of a pool: `reserve_x * reserve_y`.

    This is the fundamental invariant of the AMM.  Swaps preserve
    or increase it; liquidity operations scale it proportionally
    to the square of the LP share change. -/
def constantProduct (p : Pool F) : F := p.reserveX * p.reserveY

/-- The constant product is strictly positive for any valid pool. -/
theorem constantProduct_pos (p : Pool F) : 0 < constantProduct p :=
  mul_pos p.hx p.hy

/-! ## Swap (no fee) -/

/-- The output amount for a no-fee swap of `dx` units of token X.

    `swap_output(x, y, dx) = y * dx / (x + dx)`

    This is the unique amount `dy` satisfying the constant-product
    equation `(x + dx) * (y - dy) = x * y`.

    Requires `dx > 0` for non-degeneracy. -/
noncomputable def swapOutput (p : Pool F) (dx : F) : F :=
  p.reserveY * dx / (p.reserveX + dx)

/-- The effective price per unit for a swap of `dx` units.

    `effective_price(x, y, dx) = swap_output(x, y, dx) / dx`

    This equals `y / (x + dx)`, which is strictly less than the
    spot price `y / x` for any `dx > 0` (price impact). -/
noncomputable def effectivePrice (p : Pool F) (dx : F) : F :=
  swapOutput p dx / dx

/-- The spot price: the marginal exchange rate at zero trade size.

    `spot_price(x, y) = y / x`

    This is the limit of `effective_price` as `dx -> 0`. -/
noncomputable def spotPrice (p : Pool F) : F :=
  p.reserveY / p.reserveX

/-- Pool state after a no-fee swap of `dx` units of token X for Y.

    - New reserve X = old reserve X + dx
    - New reserve Y = old reserve Y - swap_output
    - LP supply unchanged -/
noncomputable def swap (p : Pool F) (dx : F) (hdx : 0 < dx) : Pool F :=
  let dy := swapOutput p dx
  { reserveX := p.reserveX + dx
    reserveY := p.reserveY - dy
    totalLP := p.totalLP
    hx := by
      kan_exact lt_of_lt_of_le p.hx (le_add_of_nonneg_right (le_of_lt hdx))
    hy := by
      kan_apply sub_pos.mpr
      kan_apply (div_lt_iff₀ (add_pos p.hx hdx)).mpr
      kan_rw [mul_add]
      kan_exact lt_add_of_pos_left (p.reserveY * dx) (mul_pos p.hy p.hx)
    hlp := p.hlp }

/-! ## Swap (with fee) -/

/-- A fee rate in `(0, 1)`.  For Uniswap V2, this is 0.003 (0.3%).

    The fee is deducted from the input amount before computing the
    swap output.  The full input is deposited into the pool. -/
structure FeeRate (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] where
  /-- The fee as a value in (0, 1). -/
  rate : F
  /-- Fee is strictly positive. -/
  hpos : 0 < rate
  /-- Fee is strictly less than 1. -/
  hlt : rate < 1

/-- The complement of the fee: `1 - fee`.  Strictly in (0, 1). -/
noncomputable def FeeRate.complement (f : FeeRate F) : F := 1 - f.rate

theorem FeeRate.complement_pos (f : FeeRate F) : 0 < f.complement :=
  sub_pos.mpr f.hlt

theorem FeeRate.complement_lt_one (f : FeeRate F) : f.complement < 1 :=
  sub_lt_self 1 f.hpos

/-- The effective (fee-adjusted) input amount.

    `effective_in = dx * (1 - fee)`

    The swap output is computed using this amount, but the full `dx`
    is deposited into the pool.  This asymmetry is what causes the
    constant product to increase. -/
noncomputable def effectiveInput (dx : F) (f : FeeRate F) : F :=
  dx * f.complement

/-- The output amount for a swap with fee.

    `swap_output_fee(x, y, dx, fee) = y * effective_in / (x + effective_in)`

    where `effective_in = dx * (1 - fee)`. -/
noncomputable def swapOutputWithFee (p : Pool F) (dx : F) (f : FeeRate F) : F :=
  let ein := effectiveInput dx f
  p.reserveY * ein / (p.reserveX + ein)

/-- Pool state after a swap with fee.

    - New reserve X = old reserve X + dx  (full amount deposited)
    - New reserve Y = old reserve Y - swap_output_fee
    - LP supply unchanged

    The asymmetry between "full dx deposited" and "output computed
    from effective_in < dx" is what drives the constant product
    upward. -/
noncomputable def swapWithFee (p : Pool F) (dx : F) (hdx : 0 < dx)
    (f : FeeRate F) : Pool F :=
  let dy := swapOutputWithFee p dx f
  { reserveX := p.reserveX + dx
    reserveY := p.reserveY - dy
    totalLP := p.totalLP
    hx := by
      kan_exact lt_of_lt_of_le p.hx (le_add_of_nonneg_right (le_of_lt hdx))
    hy := by
      have hein : 0 < dx * f.complement := mul_pos hdx f.complement_pos
      kan_apply sub_pos.mpr
      kan_apply (div_lt_iff₀ (add_pos p.hx hein)).mpr
      kan_rw [mul_add]
      kan_exact lt_add_of_pos_left
        (p.reserveY * (dx * f.complement)) (mul_pos p.hy p.hx)
    hlp := p.hlp }

/-! ## Liquidity operations -/

/-- Add liquidity proportionally, minting new LP tokens.

    Given `dx` units of token X, the required amount of token Y
    is `dy = dx * reserveY / reserveX` (maintaining the price
    ratio).  LP tokens minted: `dx * totalLP / reserveX`.

    Requires `dx > 0`. -/
noncomputable def addLiquidity (p : Pool F) (dx : F) (hdx : 0 < dx) : Pool F :=
  let dy := dx * p.reserveY / p.reserveX
  let mintedLP := dx * p.totalLP / p.reserveX
  { reserveX := p.reserveX + dx
    reserveY := p.reserveY + dy
    totalLP := p.totalLP + mintedLP
    hx := by
      kan_exact lt_of_lt_of_le p.hx (le_add_of_nonneg_right (le_of_lt hdx))
    hy := by
      kan_exact lt_of_lt_of_le p.hy
        (le_add_of_nonneg_right (div_nonneg (mul_nonneg (le_of_lt hdx) (le_of_lt p.hy)) (le_of_lt p.hx)))
    hlp := by
      kan_exact lt_of_lt_of_le p.hlp
        (le_add_of_nonneg_right (div_nonneg (mul_nonneg (le_of_lt hdx) (le_of_lt p.hlp)) (le_of_lt p.hx))) }

/-- The amount of token X redeemable for a given LP amount.

    `redeem_x(lp) = lp * reserveX / totalLP` -/
noncomputable def redeemX (p : Pool F) (lp : F) : F :=
  lp * p.reserveX / p.totalLP

/-- The amount of token Y redeemable for a given LP amount.

    `redeem_y(lp) = lp * reserveY / totalLP` -/
noncomputable def redeemY (p : Pool F) (lp : F) : F :=
  lp * p.reserveY / p.totalLP

/-- Remove liquidity by burning LP tokens.

    Returns token amounts proportional to the LP share:
    - `dx_out = lp * reserveX / totalLP`
    - `dy_out = lp * reserveY / totalLP`

    Requires `0 < lp < totalLP` (cannot burn more than exists,
    and must burn a positive amount). -/
noncomputable def removeLiquidity (p : Pool F) (lp : F)
    (_hlp_pos : 0 < lp) (hlp_lt : lp < p.totalLP) : Pool F :=
  let dxOut := redeemX p lp
  let dyOut := redeemY p lp
  { reserveX := p.reserveX - dxOut
    reserveY := p.reserveY - dyOut
    totalLP := p.totalLP - lp
    hx := by
      kan_apply sub_pos.mpr
      kan_apply (div_lt_iff₀ p.hlp).mpr
      kan_rw [mul_comm p.reserveX p.totalLP]
      kan_exact mul_lt_mul_of_pos_right hlp_lt p.hx
    hy := by
      kan_apply sub_pos.mpr
      kan_apply (div_lt_iff₀ p.hlp).mpr
      kan_rw [mul_comm p.reserveY p.totalLP]
      kan_exact mul_lt_mul_of_pos_right hlp_lt p.hy
    hlp := by kan_exact sub_pos.mpr hlp_lt }

/-! ## Helper lemmas -/

/-- Reserve X is nonzero for any valid pool. -/
theorem Pool.reserveX_ne_zero (p : Pool F) : p.reserveX ≠ 0 :=
  ne_of_gt p.hx

/-- Reserve Y is nonzero for any valid pool. -/
theorem Pool.reserveY_ne_zero (p : Pool F) : p.reserveY ≠ 0 :=
  ne_of_gt p.hy

/-- LP supply is nonzero for any valid pool. -/
theorem Pool.totalLP_ne_zero (p : Pool F) : p.totalLP ≠ 0 :=
  ne_of_gt p.hlp

/-- `reserveX + dx > 0` when both are positive. -/
theorem reserveX_add_pos (p : Pool F) (dx : F) (hdx : 0 < dx) :
    0 < p.reserveX + dx :=
  add_pos p.hx hdx

/-- `reserveX + dx ≠ 0` when both are positive. -/
theorem reserveX_add_ne_zero (p : Pool F) (dx : F) (hdx : 0 < dx) :
    p.reserveX + dx ≠ 0 :=
  ne_of_gt (reserveX_add_pos p dx hdx)

end AmmLean
