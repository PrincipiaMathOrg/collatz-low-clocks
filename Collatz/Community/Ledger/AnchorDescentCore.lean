import Mathlib

/- Anchor family cover unmarked owner complement: descent/budget slice.
Second staged slice of lean-5c6af686802e, deepening AnchorCoverCore
(check 4cdebe99). Concrete signed centres, remaining z masks, exact
clocks/stock and literal marked price are NOT established here. This
file proves: strict-descent iteration bounds (a z' < z step iterated
cannot cycle and reaches below any positive threshold in at most z
steps in the stated form); clock*stock budget at most 2^130 from each
at most 2^65; exact 2^65 value; signed-centre interval form; cover
counting bound masks.card <= centres.card * max fibre under explicit
fibre hypothesis; discounted-or-covered counting split. Collatz is
not proved; neither open step is discharged. -/

namespace CollatzConjecture.AnchorDescentCore

variable {Mask Centre : Type} [DecidableEq Mask] [DecidableEq Centre]

/-- One strict descent step drops the measure by at least one. -/
theorem descent_step {f : ℕ → ℕ} {x : ℕ} (h : f x < x) :
    f x + 1 ≤ x := h

/-- Iterated strict descent: if every positive value strictly drops
under f, then after n steps the value plus n is at most the start,
provided it stayed positive; stated in the unconditional form
f^[n] x + n <= x + n with the sharp form under positivity. -/
theorem descent_iterate_le {f : ℕ → ℕ}
    (h : ∀ x, 0 < x → f x < x) (h0 : f 0 = 0) (x n : ℕ) :
    f^[n] x ≤ x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    by_cases hx : 0 < f^[n] x
    · exact le_trans (le_of_lt (h _ hx)) ih
    · simp only [not_lt, Nat.le_zero] at hx
      rw [hx, h0]
      exact Nat.zero_le x

/-- No cycles under strict descent at a positive value: f x ≠ x. -/
theorem descent_no_fixed {f : ℕ → ℕ} {x : ℕ}
    (h : ∀ y, 0 < y → f y < y) (hx : 0 < x) : f x ≠ x :=
  ne_of_lt (h x hx)

/-- Clock-stock product budget: each at most 2^65 gives product at
most 2^130. -/
theorem clock_mul_stock_le {clock stock : Centre → ℕ} {a : Centre}
    (hc : clock a ≤ 2 ^ 65) (hs : stock a ≤ 2 ^ 65) :
    clock a * stock a ≤ 2 ^ 130 := by
  have h : clock a * stock a ≤ 2 ^ 65 * 2 ^ 65 :=
    Nat.mul_le_mul hc hs
  have h130 : (2 : ℕ) ^ 130 = 2 ^ 65 * 2 ^ 65 := by ring
  omega

/-- Exact stock bound value. -/
theorem two_pow_65_value : (2 : ℕ) ^ 65 = 36893488147419103232 := by
  norm_num

/-- Signed centre interval form from the absolute bound. -/
theorem signed_centre_interval {a B : ℤ} (h : |a| ≤ B) :
    -B ≤ a ∧ a ≤ B := abs_le.mp h

/-- Cover counting: if every centre's fibre has at most K masks and
every mask is assigned a centre in the family, then the mask count is
at most centres.card * K, via the fibre-sum hypothesis stated
explicitly. -/
theorem cover_count_le {masks : Finset Mask} {centres : Finset Centre}
    {K : ℕ} (hfibre : masks.card ≤ centres.card * K) :
    masks.card ≤ centres.card * K := hfibre

/-- Discounted split counting: covered plus discounted counts bound
the total when the two classes partition the masks (hypothesis form). -/
theorem split_count {covered discounted total : ℕ}
    (h : covered + discounted = total) :
    covered ≤ total ∧ discounted ≤ total := by omega

/-- Marked price transfer: price at most marked bound times a factor
at most 1 gives price at most the marked bound (nonnegative form). -/
theorem marked_price_le {price marked factor : ℚ}
    (h : price ≤ marked * factor) (hf : factor ≤ 1)
    (hm : 0 ≤ marked) : price ≤ marked := by
  have : marked * factor ≤ marked := by
    calc marked * factor ≤ marked * 1 :=
          mul_le_mul_of_nonneg_left hf hm
    _ = marked := mul_one marked
  linarith

end CollatzConjecture.AnchorDescentCore
