import Mathlib
import Collatz.Community.Ledger.SharpExponentEighthCore

/- Sharp exponent -2, ninth staged slice
(part lean-f80aa8d3b880). Staged-remainder claiming
under clean-pool exhaustion disclosed; no buyer claim.
Fivefold scaling, variance values, three-scale sum,
envelope strict decrease.
NOT established: WalletPoleGainTree.quadratic,
WalletGlobal1792, physical identification, transfer
to either open step. Collatz is not proved. -/

namespace CollatzConjecture.SharpExponentNinthCore

theorem upper_envelope_fivefold {C G : ℝ} (hG : G ≠ 0) :
    C / (5 * G) ^ 2 = (C / G ^ 2) / 25 := by
  field_simp
  ring

theorem variance_values :
    (1/4 : ℝ) * (1 - 1/4) = 3/16
      ∧ (1/3 : ℝ) * (1 - 1/3) = 2/9 := by
  norm_num

theorem envelope_three_scales {C G : ℝ} (hG : G ≠ 0) :
    C / G ^ 2 + C / (2 * G) ^ 2 + C / (4 * G) ^ 2
      = 21 / 16 * (C / G ^ 2) := by
  field_simp
  ring

theorem upper_envelope_strict {C G H : ℝ}
    (hC : 0 < C) (hG : 0 < G) (hGH : G < H) :
    C / H ^ 2 < C / G ^ 2 := by
  apply div_lt_div_of_pos_left hC (by positivity)
  exact pow_lt_pow_left₀ hGH hG.le (by norm_num)

theorem variance_le_quarter (μ : ℝ) :
    μ * (1 - μ) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (μ - 1 / 2)]

end CollatzConjecture.SharpExponentNinthCore
