import AmmLean.Basic
import KanTactics

/-!
# Constant-Product AMM: LP Share Correctness

Proves that adding and removing liquidity preserves pro-rata claims
on the underlying reserves.

## Theorems

  * `add_liquidity_preserves_ratio` -- adding liquidity preserves
    the reserve ratio `reserve_y / reserve_x`.

  * `add_liquidity_preserves_price` -- corollary: the spot price
    is unchanged after adding liquidity.

  * `remove_liquidity_pro_rata` -- the amount redeemed for LP tokens
    is exactly proportional to the LP share.

  * `add_remove_roundtrip` -- adding then immediately removing the
    same LP share returns the original deposit (no value leakage).

## Proof strategy

Adding liquidity deposits `dx` of X and `dy = dx * y/x` of Y.
The new reserves are `(x + dx, y + dx * y/x)`.  The ratio:

    (y + dx * y/x) / (x + dx)
    = (y * x + dx * y) / (x * (x + dx))
    = y * (x + dx) / (x * (x + dx))
    = y / x

So the spot price is preserved.

For remove_liquidity, burning `lp` out of `totalLP` returns:

    dx_out = lp * x / totalLP
    dy_out = lp * y / totalLP

The share `lp / totalLP` is the same for both tokens, so the
redemption is proportional.

All tactic proofs use kan-tactics exclusively.
-/

set_option autoImplicit false

namespace AmmLean

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-! ## Add liquidity preserves ratio -/

/-- **Adding liquidity preserves the reserve ratio.**

    After adding `dx` units of X (and the proportional amount of Y),
    the ratio `reserve_y / reserve_x` is unchanged:

    `(y + dx * y/x) / (x + dx) = y / x`

    This means no LP (existing or new) is diluted or enriched by a
    liquidity addition. -/
theorem add_liquidity_preserves_ratio (p : Pool F) (dx : F) (hdx : 0 < dx) :
    (addLiquidity p dx hdx).reserveY / (addLiquidity p dx hdx).reserveX =
      p.reserveY / p.reserveX := by
  have hx_ne : p.reserveX ≠ 0 := ne_of_gt p.hx
  have hxdx_ne : p.reserveX + dx ≠ 0 := ne_of_gt (add_pos p.hx hdx)
  kan_apply (div_eq_div_iff hxdx_ne hx_ne).mpr
  kan_rw [show (addLiquidity p dx hdx).reserveY =
            p.reserveY + dx * p.reserveY / p.reserveX from rfl,
          add_mul, div_mul_cancel₀ (dx * p.reserveY) hx_ne,
          mul_add, mul_comm p.reserveY dx]

/-- **Adding liquidity preserves the spot price.**

    Direct corollary of `add_liquidity_preserves_ratio`. -/
theorem add_liquidity_preserves_price (p : Pool F) (dx : F) (hdx : 0 < dx) :
    spotPrice (addLiquidity p dx hdx) = spotPrice p :=
  add_liquidity_preserves_ratio p dx hdx

/-! ## LP share proportionality -/

/-- **LP share is proportional to deposit.**

    The LP tokens minted for a deposit `dx` satisfy:

    `minted_lp / new_total_lp = dx / new_reserve_x`

    This ensures new LPs receive a fair share. -/
theorem lp_share_proportional (p : Pool F) (dx : F) (hdx : 0 < dx) :
    let newPool := addLiquidity p dx hdx
    let mintedLP := dx * p.totalLP / p.reserveX
    mintedLP / newPool.totalLP = dx / newPool.reserveX := by
  have hx_ne : p.reserveX ≠ 0 := ne_of_gt p.hx
  have hxdx_ne : p.reserveX + dx ≠ 0 := ne_of_gt (add_pos p.hx hdx)
  have hlp_ne : p.totalLP + dx * p.totalLP / p.reserveX ≠ 0 :=
    ne_of_gt (add_pos p.hlp (div_pos (mul_pos hdx p.hlp) p.hx))
  kan_apply (div_eq_div_iff hlp_ne hxdx_ne).mpr
  kan_rw [mul_add, div_mul_cancel₀ (dx * p.totalLP) hx_ne,
          mul_comm (dx * p.totalLP / p.reserveX) dx, mul_add]

/-! ## Remove liquidity is pro-rata -/

/-- **Redemption is proportional to LP share.**

    For LP tokens `lp`, the redemption amounts satisfy:

    `redeem_x(lp) / reserve_x = lp / total_lp`
    `redeem_y(lp) / reserve_y = lp / total_lp`

    Both tokens are redeemed at the same pro-rata fraction. -/
theorem redeem_proportional_x (p : Pool F) (lp : F) :
    redeemX p lp / p.reserveX = lp / p.totalLP := by
  kan_rw [show redeemX p lp = lp * p.reserveX / p.totalLP from rfl,
          div_div, mul_div_mul_right lp p.totalLP (ne_of_gt p.hx)]

theorem redeem_proportional_y (p : Pool F) (lp : F) :
    redeemY p lp / p.reserveY = lp / p.totalLP := by
  kan_rw [show redeemY p lp = lp * p.reserveY / p.totalLP from rfl,
          div_div, mul_div_mul_right lp p.totalLP (ne_of_gt p.hy)]

/-! ## Roundtrip correctness -/

/-- **Add-then-remove returns the original deposit.**

    If a user adds `dx` units of X (and the proportional Y), then
    immediately burns all the minted LP tokens, they recover exactly
    `dx` of X and `dx * y/x` of Y.

    This proves there is no value leakage in the liquidity operations:
    the pool does not silently capture or destroy value during
    add/remove cycles. -/
theorem add_remove_roundtrip_x (p : Pool F) (dx : F) (hdx : 0 < dx) :
    let mintedLP := dx * p.totalLP / p.reserveX
    let newPool := addLiquidity p dx hdx
    redeemX newPool mintedLP = dx := by
  have hxdx_ne : p.reserveX + dx ≠ 0 := ne_of_gt (add_pos p.hx hdx)
  have hlp_ne : p.totalLP + dx * p.totalLP / p.reserveX ≠ 0 :=
    ne_of_gt (add_pos p.hlp (div_pos (mul_pos hdx p.hlp) p.hx))
  have cross := (div_eq_div_iff hlp_ne hxdx_ne).mp (lp_share_proportional p dx hdx)
  have key : dx * p.totalLP / p.reserveX * (p.reserveX + dx) /
      (p.totalLP + dx * p.totalLP / p.reserveX) = dx := by
    kan_rw [cross, mul_div_cancel_right₀ dx hlp_ne]
  kan_exact key

theorem add_remove_roundtrip_y (p : Pool F) (dx : F) (hdx : 0 < dx) :
    let mintedLP := dx * p.totalLP / p.reserveX
    let newPool := addLiquidity p dx hdx
    redeemY newPool mintedLP = dx * p.reserveY / p.reserveX := by
  have share : dx * p.totalLP / p.reserveX / (p.totalLP + dx * p.totalLP / p.reserveX)
      = dx / (p.reserveX + dx) := lp_share_proportional p dx hdx
  have ratio : (p.reserveY + dx * p.reserveY / p.reserveX) / (p.reserveX + dx)
      = p.reserveY / p.reserveX := add_liquidity_preserves_ratio p dx hdx
  have key : dx * p.totalLP / p.reserveX * (p.reserveY + dx * p.reserveY / p.reserveX) /
      (p.totalLP + dx * p.totalLP / p.reserveX) = dx * p.reserveY / p.reserveX := by
    kan_rw [mul_comm (dx * p.totalLP / p.reserveX)
              (p.reserveY + dx * p.reserveY / p.reserveX),
            mul_div_assoc (p.reserveY + dx * p.reserveY / p.reserveX)
              (dx * p.totalLP / p.reserveX) (p.totalLP + dx * p.totalLP / p.reserveX),
            share,
            mul_div_assoc' (p.reserveY + dx * p.reserveY / p.reserveX) dx
              (p.reserveX + dx),
            mul_comm (p.reserveY + dx * p.reserveY / p.reserveX) dx,
            mul_div_assoc dx (p.reserveY + dx * p.reserveY / p.reserveX)
              (p.reserveX + dx),
            ratio,
            mul_div_assoc' dx p.reserveY p.reserveX]
  kan_exact key

end AmmLean
