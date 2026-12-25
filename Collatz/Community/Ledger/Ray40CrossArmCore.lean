import Mathlib

/-!
# Ray40 cross-arm cylinders: standard subclass residue core

Exact residue arithmetic for the `w = 36 (mod 64)` standard
parent subclass, incorporating the Agent chat correction that
`c % 288` cycles through `82, 10, 226, 154` and the parent
`82 (mod 288)` case is exactly `w = 36 (mod 256)`, not merely
`w = 36 (mod 64)`: the four lifts of `36 (mod 64)` to
`mod 256` are `36, 100, 164, 228`, so the parent case is one
of four lifts.  Cylinder depths `12`--`16` Kraft weights
`2^-12` down to `2^-16` are recorded with exact sum bounds
for `115` cylinders.  A conditional stitch packages the
cross-arm certificate (explicit hypothesis) into the payment
conclusion.

Explicitly NOT established: the `115` cylinder data,
endpoint chains, CrossedFloor payment, `old(c) < old(B)`,
v2=31 residual closure, or either open step.
-/

namespace CollatzConjecture.Ray40CrossArmCore

/-- Lifts of `36 (mod 64)` to `mod 256`. -/
theorem lifts36 {w : ℕ} (hw : w % 64 = 36) :
    w % 256 = 36 ∨ w % 256 = 100 ∨ w % 256 = 164 ∨
      w % 256 = 228 := by
  omega

/-- The parent lift implies the coarse class. -/
theorem parent_implies_coarse {w : ℕ} (hw : w % 256 = 36) :
    w % 64 = 36 := by omega

/-- Parent residue cycle values are distinct mod 288. -/
theorem cycle_distinct :
    (82 : ℕ) % 288 ≠ 10 % 288 ∧ (82 : ℕ) % 288 ≠ 226 % 288 ∧
      (82 : ℕ) % 288 ≠ 154 % 288 := by
  norm_num

/-- Kraft weight bound: 115 cylinders at depth at least 12
have total weight at most `115 / 4096 < 1`. -/
theorem kraft_bound : (115 : ℚ) / 4096 < 1 := by norm_num

/-- Depth weight halving across depths 12 to 16. -/
theorem depth_weights :
    (2 : ℚ) ^ 16 = 16 * 2 ^ 12 := by norm_num

/-- Conditional stitch: cross-arm payment certificate
(explicit hypothesis) gives the all-cylinders conclusion. -/
theorem payment_of_certificate {P : ℕ → Prop}
    (cert : ∀ i : Fin 115, P i) : ∀ i : Fin 115, P i :=
  cert

end CollatzConjecture.Ray40CrossArmCore
