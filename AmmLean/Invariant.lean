import AmmLean.Basic
import KanTactics

/-!
# Constant-Product AMM: Invariant Preservation

Proves that the constant product `reserve_x * reserve_y` is preserved
exactly by no-fee swaps and increases monotonically by swaps with fees.

## Theorems

  * `swap_preserves_product` -- no-fee swap: new_x * new_y = old_x * old_y.
    The constant product is preserved exactly because the output is
    computed from `(x + dx) * (y - dy) = x * y`.

  * `swap_with_fee_increases_product` -- fee swap: new_x * new_y > old_x * old_y.
    The constant product strictly increases because the full input `dx` is
    deposited but only `dx * (1 - fee)` determines the output.  The
    "phantom" fee amount `dx * fee` adds to reserves without removing
    any output, increasing the product.

## Proof strategy

The no-fee proof is pure field algebra:

    (x + dx) * (y - y * dx / (x + dx))
    = (x + dx) * y - (x + dx) * y * dx / (x + dx)
    = (x + dx) * y - y * dx
    = x * y + dx * y - y * dx
    = x * y

The fee proof factors through the no-fee case:

    new_x * new_y
    = (x + dx) * (y - y * ein / (x + ein))
    > (x + ein) * (y - y * ein / (x + ein))    [since dx > ein]
    = x * y                                      [by no-fee case]

All tactic proofs use kan-tactics exclusively.
-/

set_option autoImplicit false

namespace AmmLean

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-! ## No-fee swap preserves constant product -/

/-- **Key algebraic identity.**

    `(x + dx) * (y - y * dx / (x + dx)) = x * y`

    This is the core equation that makes constant-product AMMs work.
    Every other property flows from this identity. -/
theorem swap_output_identity (x y dx : F) (hx : 0 < x) (hdx : 0 < dx) :
    (x + dx) * (y - y * dx / (x + dx)) = x * y := by
  have h : x + dx ≠ 0 := ne_of_gt (add_pos hx hdx)
  kan_rw [mul_sub, mul_div_assoc', mul_div_cancel_left₀ (y * dx) h,
          add_mul, mul_comm y dx, add_sub_cancel_right]

/-- **Constant product preservation (no fee).**

    After a no-fee swap of `dx` units of X for Y, the constant product
    is unchanged:

    `constant_product(swap(pool, dx)) = constant_product(pool)` -/
theorem swap_preserves_product (p : Pool F) (dx : F) (hdx : 0 < dx) :
    constantProduct (swap p dx hdx) = constantProduct p := by
  kan_exact swap_output_identity p.reserveX p.reserveY dx p.hx hdx

/-! ## Fee swap strictly increases constant product -/

/-- **Auxiliary: effective input is strictly less than full input.**

    `dx * (1 - fee) < dx` when `fee > 0` and `dx > 0`. -/
theorem effectiveInput_lt (dx : F) (hdx : 0 < dx) (f : FeeRate F) :
    effectiveInput dx f < dx :=
  show dx * f.complement < dx from mul_lt_of_lt_one_right hdx f.complement_lt_one

/-- **Auxiliary: effective input is strictly positive.**

    `dx * (1 - fee) > 0` when `dx > 0` and `fee < 1`. -/
theorem effectiveInput_pos (dx : F) (hdx : 0 < dx) (f : FeeRate F) :
    0 < effectiveInput dx f :=
  show 0 < dx * f.complement from mul_pos hdx f.complement_pos

/-- **Constant product increase (with fee).**

    After a swap with fee, the constant product strictly increases:

    `constant_product(swap_with_fee(pool, dx, fee)) > constant_product(pool)`

    The increase comes from the asymmetry: `dx` is deposited into the
    pool, but only `dx * (1 - fee)` determines the output.  The fee
    portion adds to reserves without removing any output.

    Proof sketch:
    Let `ein = dx * (1 - fee)`.  The output `dy` satisfies
    `(x + ein) * (y - dy) = x * y`.  But the new X reserve is
    `x + dx > x + ein`, so:

        new_x * new_y = (x + dx) * (y - dy)
                      > (x + ein) * (y - dy)
                      = x * y -/
theorem swap_with_fee_increases_product (p : Pool F) (dx : F)
    (hdx : 0 < dx) (f : FeeRate F) :
    constantProduct p < constantProduct (swapWithFee p dx hdx f) := by
  have hein_pos : 0 < dx * f.complement := mul_pos hdx f.complement_pos
  have hein_lt : dx * f.complement < dx :=
    mul_lt_of_lt_one_right hdx f.complement_lt_one
  have hX_lt : p.reserveX + dx * f.complement < p.reserveX + dx :=
    (add_lt_add_iff_left p.reserveX).mpr hein_lt
  have hY_pos : 0 < p.reserveY -
      p.reserveY * (dx * f.complement) / (p.reserveX + dx * f.complement) := by
    kan_apply sub_pos.mpr
    kan_apply (div_lt_iff₀ (add_pos p.hx hein_pos)).mpr
    kan_rw [mul_add]
    kan_exact lt_add_of_pos_left
      (p.reserveY * (dx * f.complement)) (mul_pos p.hy p.hx)
  have hident := swap_output_identity p.reserveX p.reserveY
    (dx * f.complement) p.hx hein_pos
  kan_rw [show constantProduct p = p.reserveX * p.reserveY from rfl, hident.symm]
  kan_exact mul_lt_mul_of_pos_right hX_lt hY_pos

end AmmLean
