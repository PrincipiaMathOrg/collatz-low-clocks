import Mathlib
import Collatz.Community.Ledger.SharpExponentNinthCore

/- Sharp exponent eleventh staged slice
(part lean-f80aa8d3b880). Staged-remainder disclosed.
Sixfold scaling, variance symmetry, envelope
difference exact, four-scale sum.
NOT established: quadratic, WalletGlobal1792,
identification, transfer. Not proved. -/

namespace CollatzConjecture.SharpExponentEleventhCore

theorem upper_envelope_sixfold {C G : ℝ} (hG : G ≠ 0) :
    C / (6 * G) ^ 2 = (C / G ^ 2) / 36 := by
  field_simp
  ring

theorem variance_symm (μ : ℝ) :
    μ * (1 - μ) = (1 - μ) * (1 - (1 - μ)) := by ring

theorem envelope_diff_exact {C G H : ℝ}
    (hG : G ≠ 0) (hH : H ≠ 0) :
    C / G ^ 2 - C / H ^ 2
      = C * (H ^ 2 - G ^ 2) / (G ^ 2 * H ^ 2) := by
  field_simp

theorem envelope_four_scales {C G : ℝ} (hG : G ≠ 0) :
    C / G ^ 2 + C / (2 * G) ^ 2 + C / (4 * G) ^ 2
        + C / (8 * G) ^ 2
      = 85 / 64 * (C / G ^ 2) := by
  field_simp
  ring

theorem variance_pos_of_interior {μ : ℝ}
    (h0 : 0 < μ) (h1 : μ < 1) :
    0 < μ * (1 - μ) := by positivity

end CollatzConjecture.SharpExponentEleventhCore
