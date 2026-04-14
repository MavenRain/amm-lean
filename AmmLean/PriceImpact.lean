import AmmLean.Basic
import KanTactics

/-!
# Constant-Product AMM: Price Impact Monotonicity

Proves that larger swaps always suffer a worse effective price.

## Theorems

  * `effective_price_lt_spot` -- for any positive trade size `dx`,
    the effective price is strictly less than the spot price.
    This is the existence of price impact.

  * `effective_price_decreasing` -- if `dx1 < dx2`, then
    `effective_price(dx2) < effective_price(dx1)`.  Larger trades
    get a worse price per unit.  This is the monotonicity of
    price impact.

## Proof strategy

The effective price is:

    effective_price(x, y, dx) = swap_output(dx) / dx
                               = y * dx / (x + dx) / dx
                               = y / (x + dx)

The spot price is:

    spot_price(x, y) = y / x

Since `x + dx > x` for `dx > 0`, we have `y / (x + dx) < y / x`,
proving price impact exists.

For monotonicity: if `dx1 < dx2`, then `x + dx1 < x + dx2`, so
`y / (x + dx2) < y / (x + dx1)`, proving larger trades get worse
prices.

All tactic proofs use kan-tactics exclusively.
-/

set_option autoImplicit false

namespace AmmLean

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-! ## Effective price simplification -/

/-- **Effective price simplifies to `y / (x + dx)`.**

    `swap_output(dx) / dx = y * dx / (x + dx) / dx = y / (x + dx)`

    This is the key simplification that makes price impact analysis
    clean. -/
theorem effective_price_eq (p : Pool F) (dx : F) (hdx : 0 < dx) :
    effectivePrice p dx = p.reserveY / (p.reserveX + dx) := by
  have hdx_ne : dx ≠ 0 := ne_of_gt hdx
  kan_rw [show effectivePrice p dx = p.reserveY * dx / (p.reserveX + dx) / dx from rfl,
          div_div, mul_div_mul_right p.reserveY (p.reserveX + dx) hdx_ne]

/-! ## Price impact existence -/

/-- **Price impact exists: effective price is strictly below spot.**

    `y / (x + dx) < y / x`

    For any trade size `dx > 0`, the trader receives strictly less
    per unit than the spot price.  This is the cost of moving the
    pool along the constant-product curve. -/
theorem effective_price_lt_spot (p : Pool F) (dx : F) (hdx : 0 < dx) :
    effectivePrice p dx < spotPrice p := by
  kan_rw [effective_price_eq p dx hdx,
          show spotPrice p = p.reserveY / p.reserveX from rfl]
  kan_exact div_lt_div_of_pos_left p.hy p.hx (lt_add_of_pos_right p.reserveX hdx)

/-! ## Price impact monotonicity -/

/-- **Price impact is monotonically increasing in trade size.**

    If `0 < dx1 < dx2`, then `effective_price(dx2) < effective_price(dx1)`.

    Larger swaps suffer worse price per unit.  This is the fundamental
    economic property that prevents arbitrageurs from draining pools
    in a single large trade: the marginal cost of extraction increases
    with size.

    Equivalently: `y / (x + dx2) < y / (x + dx1)` when `dx1 < dx2`. -/
theorem effective_price_decreasing (p : Pool F) (dx1 dx2 : F)
    (hdx1 : 0 < dx1) (hdx2 : 0 < dx2) (h : dx1 < dx2) :
    effectivePrice p dx2 < effectivePrice p dx1 := by
  kan_rw [effective_price_eq p dx1 hdx1, effective_price_eq p dx2 hdx2]
  kan_exact div_lt_div_of_pos_left p.hy
    (add_pos p.hx hdx1) ((add_lt_add_iff_left p.reserveX).mpr h)

/-! ## Marginal price convergence -/

/-- **Effective price is bounded above by spot price.**

    `effective_price(dx) ≤ spot_price` for all `dx > 0`.

    This is the non-strict version of `effective_price_lt_spot`,
    useful for bounding arguments. -/
theorem effective_price_le_spot (p : Pool F) (dx : F) (hdx : 0 < dx) :
    effectivePrice p dx ≤ spotPrice p :=
  le_of_lt (effective_price_lt_spot p dx hdx)

/-- **Effective price is bounded below by zero.**

    The effective price is always positive for positive trade sizes. -/
theorem effective_price_pos (p : Pool F) (dx : F) (hdx : 0 < dx) :
    0 < effectivePrice p dx := by
  kan_rw [effective_price_eq p dx hdx]
  kan_exact div_pos p.hy (add_pos p.hx hdx)

end AmmLean
