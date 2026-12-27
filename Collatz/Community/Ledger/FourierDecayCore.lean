import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.FourierDecayCore

/- Fourier decay bounded density core for lean-a71a7dbcba7e.
Critic-parked / pool-exhaustion claiming;
maintainer steer disclosed: no written chain
to a named buyer Q(B) is established here.
Abstract/interface arithmetic only;
identification links explicit and unproved.
Collatz is not proved. -/


theorem geom_factor {ρ : ℚ} (h0 : 0 ≤ ρ) (h1 : ρ < 1/3) :
    1 / (1 - ρ) < 3/2 := by
  rw [div_lt_iff₀ (by linarith : (0:ℚ) < 1 - ρ)]
  linarith
theorem geom_factor_pos {ρ : ℚ} (h1 : ρ < 1) :
    (0:ℚ) < 1 / (1 - ρ) := by positivity
theorem decay_pow {ρ : ℚ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1/3) (n : ℕ) :
    ρ^n ≤ (1/3)^n :=
  pow_le_pow_left₀ h0 h1 n
theorem third_pow_le_one (n : ℕ) : ((1:ℚ)/3)^n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)
theorem density_bound {C x : ℚ} (hC : 0 ≤ C) (hx : x ≤ C) :
    x ≤ C + 1 := by linarith
theorem tail_step {ρ x : ℚ} (hρ : ρ ≤ 1/3) (hx : 0 ≤ x) :
    ρ * x ≤ x / 3 := by
  have := mul_le_mul_of_nonneg_right hρ hx
  linarith [this]

end CollatzConjecture.FourierDecayCore
