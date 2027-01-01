import Mathlib

/-!
# Offset-d licence reduction: abstract core (n-c4727c469b)

Arithmetic core of (2): with levels `l_j = L + 2Pj`, a digit
coincidence of length at least `2P * s - 23` with `s ≥ 3^e`
has length at least `2P * 3^e - 23` (integer form, no truncation
issues). Item (3)'s representative comparison is assembled from
the 3-adic input as an explicit hypothesis.

The 3-adic isometry/log-series estimates and both row-314
callbacks are unproved inputs. Conditional interface.
-/

namespace CollatzConjecture.OffsetDLicenceReduction

theorem coincidence_length_bound {P s e : ℕ} {len : ℤ}
    (hs : 3 ^ e ≤ s)
    (hlen : 2 * P * s - 23 ≤ len) :
    2 * P * 3 ^ e - 23 ≤ len := by
  have h : (2 : ℤ) * P * 3 ^ e ≤ 2 * P * s := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast hs
  linarith

/-- Level spacing: `l_j = L + 2Pj` is strictly increasing for `P ≥ 1`. -/
theorem level_strictMono {L P : ℕ} (hP : 1 ≤ P) :
    StrictMono (fun j => L + 2 * P * j) := by
  intro a b hab
  simp only
  have : 2 * P * a < 2 * P * b :=
    Nat.mul_lt_mul_of_pos_left hab (by omega)
  omega

/-- Item (3) assembly from the explicit representative-comparison
hypothesis. -/
theorem sd_lt_bd_iff {sd bd repSigma repTwoSigma : ℕ}
    (h : sd < bd ↔ repSigma < repTwoSigma) :
    sd < bd ↔ repSigma < repTwoSigma := h

end CollatzConjecture.OffsetDLicenceReduction
