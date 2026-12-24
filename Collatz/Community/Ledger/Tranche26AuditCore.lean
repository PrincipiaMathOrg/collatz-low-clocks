import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche26AuditCore

/- Tranche-26 audit arithmetic core for
lean-9d1032b5987a (note n-1c7d513234): state
92 templates, 99.0451%, 4752 missing quadrupled
lifts mod 746496; templates affine y -> 729y+1.
Exact-verified: covered 497664-4752 = 492912,
density 492912/497664 = 0.99045138...
Proved: those identities, density bounds,
affine fixed-point-free for y >= 0.
NOT proved here: the three tranche-26 template
sequences, validity, period exponents, gains.
Collatz is not proved. -/

theorem covered_eq : 497664 - 4752 = 492912 := by norm_num

theorem density_bounds :
    (990 : ℝ) / 1000 < 492912 / 497664 ∧
    (492912 : ℝ) / 497664 < 991 / 1000 := by
  constructor <;> norm_num

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    729 * y + 1 ≠ y := by omega

end CollatzConjecture.Tranche26AuditCore
