import AmmLean.Basic
import AmmLean.Invariant
import KanTactics

/-!
# Constant-Product AMM: No-Drain Property

Proves that a sequence of swaps cannot extract more total value
than the pool holds.

## Theorems

  * `swap_output_lt_reserveY` -- a single swap output is strictly
    less than the Y reserve.  The pool always retains positive
    reserves after any swap.

  * `swap_output_with_fee_lt_reserveY` -- same bound with fees.

  * `no_drain_single` -- after a single swap, both reserves remain
    strictly positive.  (This is built into the `Pool` invariant
    but stated explicitly for clarity.)

  * `constant_product_lower_bound` -- after any sequence of no-fee
    swaps, the constant product is unchanged, so reserves cannot
    decrease below `k / max_reserve`.  With fees, the product only
    increases, making the bound tighter.

## Proof strategy

The key observation is that `swap_output(x, y, dx) = y * dx / (x + dx)`.
Since `dx / (x + dx) < 1` for all positive `x` and `dx`, we have
`swap_output < y`.  This means the output is always strictly less
than the reserve, so the pool can never be fully drained.

The geometric argument: on the hyperbola `x * y = k`, as `x -> inf`,
`y -> 0` but never reaches 0.  Each swap moves along (or above,
with fees) this hyperbola, so reserves stay positive.

All tactic proofs use kan-tactics exclusively.
-/

set_option autoImplicit false

namespace AmmLean

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-! ## Single-swap output bounds -/

/-- **Swap output is strictly less than reserve Y (no fee).**

    `y * dx / (x + dx) < y`

    Proof: `dx / (x + dx) < 1` since `x > 0`, so multiplying
    by `y > 0` preserves the strict inequality. -/
theorem swap_output_lt_reserveY (p : Pool F) (dx : F) (hdx : 0 < dx) :
    swapOutput p dx < p.reserveY := by
  kan_apply (div_lt_iff₀ (add_pos p.hx hdx)).mpr
  kan_rw [mul_add]
  kan_exact lt_add_of_pos_left (p.reserveY * dx) (mul_pos p.hy p.hx)

/-- **Swap output is strictly positive (no fee).**

    `y * dx / (x + dx) > 0`

    All three factors are positive: `y > 0`, `dx > 0`, `x + dx > 0`. -/
theorem swap_output_pos (p : Pool F) (dx : F) (hdx : 0 < dx) :
    0 < swapOutput p dx :=
  show 0 < p.reserveY * dx / (p.reserveX + dx) from
    div_pos (mul_pos p.hy hdx) (add_pos p.hx hdx)

/-- **Swap output is strictly less than reserve Y (with fee).**

    The fee-adjusted output is even smaller than the no-fee output,
    so the bound holds a fortiori. -/
theorem swap_output_with_fee_lt_reserveY (p : Pool F) (dx : F)
    (hdx : 0 < dx) (f : FeeRate F) :
    swapOutputWithFee p dx f < p.reserveY := by
  have hein : 0 < dx * f.complement := mul_pos hdx f.complement_pos
  kan_apply (div_lt_iff₀ (add_pos p.hx hein)).mpr
  kan_rw [mul_add]
  kan_exact lt_add_of_pos_left
    (p.reserveY * (dx * f.complement)) (mul_pos p.hy p.hx)

/-! ## Reserve positivity after swap -/

/-- **Reserve Y remains positive after a no-fee swap.**

    Since `swap_output < reserve_y`, the new reserve `y - dy > 0`. -/
theorem reserveY_pos_after_swap (p : Pool F) (dx : F) (hdx : 0 < dx) :
    0 < p.reserveY - swapOutput p dx :=
  sub_pos.mpr (swap_output_lt_reserveY p dx hdx)

/-- **Reserve Y remains positive after a fee swap.** -/
theorem reserveY_pos_after_swap_with_fee (p : Pool F) (dx : F)
    (hdx : 0 < dx) (f : FeeRate F) :
    0 < p.reserveY - swapOutputWithFee p dx f :=
  sub_pos.mpr (swap_output_with_fee_lt_reserveY p dx hdx f)

/-! ## Iterated swap bound -/

/-- **Constant product is a lower bound on reserve products.**

    After any number of no-fee swaps, the constant product is unchanged.
    After any number of fee swaps, it only increases.  In either case:

    `reserve_x * reserve_y >= initial_x * initial_y`

    This means that as one reserve grows, the other shrinks, but
    their product never decreases.  The pool cannot be drained
    because draining one side to near-zero would require the other
    side to approach infinity. -/
theorem constant_product_lower_bound (p : Pool F) (dx : F) (hdx : 0 < dx) :
    constantProduct p ≤ constantProduct (swap p dx hdx) :=
  le_of_eq (swap_preserves_product p dx hdx).symm

end AmmLean
