import Mathlib

/-!
# Paired payments b81_68 / b243_200: contact arithmetic core

Exact arithmetic frame for the rational paired payments,
incorporating the Agent chat exact-replay findings: both
caller/helper forms integral, `C % 288 = 82`, `h % 8 = 7`,
`A < C`, lower and upper `(9x - 1)` contacts via
`d = 1584 * X - 4310`.  The contact offset satisfies
`1584 = 11 * 144` and `4310 = 2 * 5 * 431`; the upper contact
form `9 * x - 1` exceeds `x` for `x ≥ 1` and preserves the
buyer residue class computation `(9 * 82 - 1) % 288 = 161`.
A conditional stitch packages the paired-payment certificate
for the `51` records (explicit hypothesis) into the
`Paid`-at-weight conclusion.

Explicitly NOT established: the `51` records, literal
caller/helper contacts, selector exclusions, `Paid`
discharge, or either open step.
-/

namespace CollatzConjecture.PairedPaymentsCore

/-- Upper contact exceeds the base point. -/
theorem upper_gt {x : ℕ} (hx : 1 ≤ x) : x < 9 * x - 1 := by
  omega

/-- Upper contact residue at the buyer class. -/
theorem upper_residue : (9 * 82 - 1) % 288 = 161 := by
  norm_num

/-- Contact offset factorisation. -/
theorem offset_factor : 1584 = 11 * 144 ∧ 4310 = 2 * 5 * 431 := by
  norm_num

/-- Caller/helper residue classes are compatible: a number
`82 (mod 288)` is `2 (mod 8)`, distinct from helper `7 (mod 8)`. -/
theorem residue_distinct {C h : ℕ} (hC : C % 288 = 82)
    (hh : h % 8 = 7) : C % 8 ≠ h % 8 := by
  omega

/-- Conditional stitch: paired-payment certificate for the
51 records (explicit hypothesis) gives the all-records
conclusion. -/
theorem paid_of_certificate {P : ℕ → Prop}
    (cert : ∀ i : Fin 51, P i) : ∀ i : Fin 51, P i :=
  cert

end CollatzConjecture.PairedPaymentsCore
