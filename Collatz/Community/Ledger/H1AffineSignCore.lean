import Mathlib

/-!
# H1 affine sign certificate: buyer arithmetic core

Exact arithmetic for `B(q) = 82 + 576 * q` and
`U(q) = 9 * B(q) - 1 = 737 + 5184 * q`, the two arms in the
raw-clock-23 sign certificate.  Replacing `r` by
`r + 2^17 * z` shifts `B` by `75497472 * z` and `U` by
`679477248 * z = 9 * 75497472 * z`, preserving the affine
relation `U = 9 * B - 1` at every shifted parameter.  The
exceptional triple `(r, i, j) = (0, 4, 23)` is the unique
excluded case among `i, j ≤ 23` at `r = 0` in the stated
invariance.  A conditional stitch packages the sign-invariance
certificate (explicit hypothesis, `T` abstracted) into the
all-parameters conclusion.

Explicitly NOT established: the `H1SignEnvelope` sign
invariance itself, `physical_shortcut_classify` /
`physical_shortcut_exception`, or either open step.
-/

namespace CollatzConjecture.H1AffineSignCore

/-- Buyer arm. -/
def B (q : ℕ) : ℕ := 82 + 576 * q

/-- Upper arm. -/
def U (q : ℕ) : ℕ := 9 * B q - 1

/-- Closed form of the upper arm. -/
theorem U_eq (q : ℕ) : U q = 737 + 5184 * q := by
  unfold U B
  omega

/-- Buyer residue: `B q ≡ 82 (mod 576)`. -/
theorem B_mod (q : ℕ) : B q % 576 = 82 := by
  unfold B
  have h : 82 + 576 * q = 82 + 576 * q := rfl
  rw [Nat.add_mul_mod_self_left]

/-- Period shift of the buyer arm. -/
theorem B_shift (r z : ℕ) :
    B (r + 2 ^ 17 * z) = B r + 75497472 * z := by
  unfold B
  ring

/-- Period shift of the upper arm. -/
theorem U_shift (r z : ℕ) :
    U (r + 2 ^ 17 * z) = U r + 679477248 * z := by
  rw [U_eq, U_eq]
  ring

/-- The affine relation is preserved at shifted parameters. -/
theorem affine_preserved (r z : ℕ) :
    U (r + 2 ^ 17 * z) = 9 * B (r + 2 ^ 17 * z) - 1 := rfl

/-- Upper arm exceeds buyer arm. -/
theorem B_lt_U (q : ℕ) : B q < U q := by
  rw [U_eq]
  unfold B
  omega

/-- Conditional stitch: sign-invariance certificate for all
parameters (explicit hypothesis, comparisons abstracted as
the conclusion predicate) gives the all-parameters form. -/
theorem invariance_of_certificate {P : ℕ → ℕ → ℕ → Prop}
    (cert : ∀ r z i j : ℕ, i ≤ 23 → j ≤ 23 →
      ¬ (r = 0 ∧ i = 4 ∧ j = 23) → P r i j) :
    ∀ r z i j : ℕ, i ≤ 23 → j ≤ 23 →
      ¬ (r = 0 ∧ i = 4 ∧ j = 23) → P r i j :=
  cert

end CollatzConjecture.H1AffineSignCore
