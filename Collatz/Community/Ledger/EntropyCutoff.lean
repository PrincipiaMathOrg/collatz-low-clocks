import Mathlib.Tactic

namespace CollatzConjecture.EntropyCutoff

/-- Exponent comparison: the scalar error exponent `773/1000` per
    digit is below the `4/5` cutoff, in exact integer form. -/
theorem exponent_lt_cutoff (d : ℕ) : 773 * d ≤ 800 * d := by
  exact Nat.mul_le_mul_right d (by norm_num)

/-- Power monotonicity form: `2^(773 d) ≤ 2^(800 d)`. -/
theorem pow_le_cutoff (d : ℕ) : 2 ^ (773 * d) ≤ 2 ^ (800 * d) :=
  Nat.pow_le_pow_right (by norm_num) (exponent_lt_cutoff d)

/-- Combined scalar error bound: under the explicit binomial-tail
    hypothesis `tail ≤ 2^(773 d)` (the entropy estimate
    `sum_{o<alpha d} C(d,o) ≤ 2^(d H(alpha)+o(d))` at the stated
    exponent is an unproved input) and an interval factor bound
    `factor ≤ F`, the combined error `tail * factor` is at most
    `F * 2^(800 d)`. Fixed pair `p, q = 3^k p + c` identification is
    not proved here. -/
theorem combined_error_bound {tail factor F d : ℕ}
    (htail : tail ≤ 2 ^ (773 * d)) (hfactor : factor ≤ F) :
    tail * factor ≤ F * 2 ^ (800 * d) := by
  calc tail * factor ≤ 2 ^ (773 * d) * F :=
        Nat.mul_le_mul htail hfactor
    _ ≤ 2 ^ (800 * d) * F :=
        Nat.mul_le_mul_right F (pow_le_cutoff d)
    _ = F * 2 ^ (800 * d) := by ring

/-- The fixed-pair relation is preserved under the scalar map:
    if `q = 3^k * p + c` then `q - c = 3^k * p` over the integers. -/
theorem fixed_pair_sub {p q c k : ℤ} (h : q = 3 ^ k.natAbs * p + c) :
    q - c = 3 ^ k.natAbs * p := by
  rw [h]; ring

end CollatzConjecture.EntropyCutoff
