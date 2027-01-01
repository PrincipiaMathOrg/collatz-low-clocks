import Mathlib
import Collatz.Community.Ledger.AncestorAlphaAssembly

/-!
D_R-form ancestor alpha assembly (n-5d9c4d6e85), generalizing
`AncestorAlphaAssembly` (lean-9241).  Explicit hypotheses only:
`alpha ≤ occ / θ₁` (one-step entry factor, `θ₁ > 0`) and `occ ≤ E / D`
(`E = E_anc[h_R^S] ≥ 0`, `D = D_R > 0`, the extension bracket).  No `D_R` or
`E` value, extension, V-sandwich, enumeration or alpha bound at `s ~ 105` is
proved here.  Thresholds 0.00162 / 0.00811 for `K_corr = 61.59` are as landed
in `AncestorAlphaAssembly`.
-/

namespace AncestorDRAssembly

/-- Core: `alpha ≤ E / (θ₁ · D)`. -/
theorem alpha_le_div_mul {alpha occ E D theta1 : ℝ}
    (ht : 0 < theta1) (hD : 0 < D)
    (halpha : alpha ≤ occ / theta1) (hocc : occ ≤ E / D) :
    alpha ≤ E / (theta1 * D) := by
  have h1 : occ / theta1 ≤ (E / D) / theta1 := div_le_div_of_nonneg_right hocc ht.le
  have h2 : (E / D) / theta1 = E / (theta1 * D) := by
    rw [div_div, mul_comm]
  exact le_trans halpha (h2 ▸ h1)

/-- Consumer form: `E ≤ K · θ₁ · D` gives `alpha ≤ K`. -/
theorem alpha_le_of_E_le {alpha occ E D theta1 K : ℝ}
    (ht : 0 < theta1) (hD : 0 < D)
    (halpha : alpha ≤ occ / theta1) (hocc : occ ≤ E / D)
    (hE : E ≤ K * (theta1 * D)) :
    alpha ≤ K := by
  have hpos : 0 < theta1 * D := mul_pos ht hD
  have h := alpha_le_div_mul ht hD halpha hocc
  have h2 : E / (theta1 * D) ≤ K := by
    rw [div_le_iff₀ hpos]; exact hE
  exact le_trans h h2

/-- Geometric corollary: `D ≥ ρ^R` (`ρ > 0`) and `E ≥ 0` give
`alpha ≤ E / (θ₁ · ρ^R)`. -/
theorem alpha_le_div_rho_pow {alpha occ E D theta1 rho : ℝ} {R : ℕ}
    (ht : 0 < theta1) (hrho : 0 < rho) (hE0 : 0 ≤ E)
    (hDR : rho ^ R ≤ D)
    (halpha : alpha ≤ occ / theta1) (hocc : occ ≤ E / D) :
    alpha ≤ E / (theta1 * rho ^ R) := by
  have hpow : 0 < rho ^ R := pow_pos hrho R
  have hD : 0 < D := lt_of_lt_of_le hpow hDR
  have h := alpha_le_div_mul ht hD halpha hocc
  have h2 : E / (theta1 * D) ≤ E / (theta1 * rho ^ R) :=
    div_le_div_of_nonneg_left hE0 (mul_pos ht hpow)
      (mul_le_mul_of_nonneg_left hDR ht.le)
  exact le_trans h h2

/-- Recovery of the θ-form of `AncestorAlphaAssembly` at `ρ = θ₁ = θ`:
`alpha ≤ E / θ^(R+1)`. -/
theorem recovers_theta_form {alpha occ E D theta : ℝ} {R : ℕ}
    (ht : 0 < theta) (hE0 : 0 ≤ E) (hDR : theta ^ R ≤ D)
    (halpha : alpha ≤ occ / theta) (hocc : occ ≤ E / D) :
    alpha ≤ E / theta ^ (R + 1) := by
  have h := alpha_le_div_rho_pow ht ht hE0 hDR halpha hocc
  rwa [← pow_succ'] at h

/-- Consistency with the landed θ-form: the θ-form hypothesis
`occ ≤ E / θ^R` is the special case `D = θ^R`, giving the same bound as
`AncestorAlphaAssembly.alpha_le_div_pow_succ`. -/
theorem agrees_with_theta_form {alpha occ E theta : ℝ} {R : ℕ}
    (ht : 0 < theta) (halpha : alpha ≤ occ / theta) (hocc : occ ≤ E / theta ^ R) :
    alpha ≤ E / (theta * theta ^ R) := by
  have := AncestorAlphaAssembly.alpha_le_div_pow_succ ht halpha hocc
  rwa [pow_succ'] at this

end AncestorDRAssembly
