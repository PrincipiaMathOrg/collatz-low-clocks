import Mathlib

namespace CollatzConjecture.Fam1PricePotentialObstruction

/-- Lower-arm ratio `(3/4)^f` is at most `1`, with equality only at
`f = 0` in the strict form below. -/
theorem lower_ratio_le_one (f : ℕ) : (3 / 4 : ℝ) ^ f ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

/-- For positive `f`, the lower arm is strictly below the centre. -/
theorem lower_ratio_lt_one {f : ℕ} (hf : 0 < f) :
    (3 / 4 : ℝ) ^ f < 1 :=
  pow_lt_one₀ (by norm_num) (by norm_num) (Nat.pos_iff_ne_zero.mp hf)

/-- Upper-arm ratio `(9/4)^f` is at least `1`, and strictly above `1`
for positive `f`. -/
theorem upper_ratio_gt_one {f : ℕ} (hf : 0 < f) :
    1 < (9 / 4 : ℝ) ^ f :=
  one_lt_pow₀ (by norm_num) (Nat.pos_iff_ne_zero.mp hf)

/-- Exact arm separation: with `y = c * (3/4)^f` and
`z = c * (9/4)^f` for `c > 0`, the ratio is exactly `z / y = 3^f`.
The identification of `y,z,c` with the concrete Fam1 arms is supplied
by the consumer. -/
theorem arm_ratio {c : ℝ} (hc : c ≠ 0) (f : ℕ) :
    (c * (9 / 4 : ℝ) ^ f) / (c * (3 / 4 : ℝ) ^ f) = 3 ^ f := by
  have h1 : (9 / 4 : ℝ) ^ f = 3 ^ f * (3 / 4 : ℝ) ^ f := by
    rw [← mul_pow]
    norm_num
  rw [h1]
  field_simp

/-- Hence for positive `f`, the upper arm strictly exceeds the lower
arm when the centre `c` is positive. -/
theorem lower_lt_upper {c : ℝ} (hc : 0 < c) {f : ℕ} (hf : 0 < f) :
    c * (3 / 4 : ℝ) ^ f < c * (9 / 4 : ℝ) ^ f := by
  apply mul_lt_mul_of_pos_left _ hc
  calc
    (3 / 4 : ℝ) ^ f < 1 := lower_ratio_lt_one hf
    _ < (9 / 4 : ℝ) ^ f := upper_ratio_gt_one hf

/-- Bernoulli lower bound for the upper arm:
`(9/4)^f ≥ 1 + (5/4) f`. -/
theorem upper_ratio_bernoulli (f : ℕ) :
    1 + (5 / 4 : ℝ) * f ≤ (9 / 4 : ℝ) ^ f := by
  have h := one_add_mul_le_pow (a := (5 / 4 : ℝ)) (by norm_num) f
  calc
    1 + (5 / 4 : ℝ) * f = 1 + f * (5 / 4 : ℝ) := by ring
    _ ≤ (1 + 5 / 4 : ℝ) ^ f := h
    _ = (9 / 4 : ℝ) ^ f := by norm_num

/-- Below-exit threshold in conditional form: if a Below exit requires
a cheaper-profile cross-connection `> 585/1000 * E` (the exact form of
`0.585E`), then a cross-connection at most that threshold cannot give
the exit.  The requirement is an explicit hypothesis. -/
theorem no_exit_of_cross_le {cross E : ℝ}
    {BelowExit : Prop}
    (hneed : BelowExit → 585 / 1000 * E < cross)
    (hcross : cross ≤ 585 / 1000 * E) :
    ¬ BelowExit :=
  fun h => not_lt_of_ge hcross (hneed h)

/-- Off-profile square separation: if `X > c > 0`, then `X^2 > c^2`;
an off-profile potential key above centre cannot be identified with the
centre square. -/
theorem off_profile_square_gt {X c : ℝ}
    (hc : 0 < c) (hX : c < X) :
    c ^ 2 < X ^ 2 :=
  sq_lt_sq' (by linarith) hX

end CollatzConjecture.Fam1PricePotentialObstruction
