import Mathlib

/- E_peak aE>0 main-coordinate stage 1 (lean-087af5e16c48).
Abstract consumer packaging only: rem/main ratio bounds plus
theta = max(theta_pair, theta_AE) give the stated theta bounds;
main = x*V/(4*Uc) under explicit factor hypotheses.
NOT established: concrete E/gap definitions, the rem
factorization, the ratio bounds themselves, theta_pair bound,
mu/Gamma/Q(B). Abstract-conditional only. -/

namespace EPeakMainStage1

theorem rem_bounds {rem main : ℚ} (hmain : 0 < main)
    (hlo : 3087 / 5184 ≤ rem / main)
    (hhi : rem / main ≤ 738 / 665) :
    3087 / 5184 * main ≤ rem ∧ rem ≤ 738 / 665 * main := by
  constructor
  · have h1 := mul_le_mul_of_nonneg_right hlo (le_of_lt hmain)
    rw [div_mul_cancel₀ _ (ne_of_gt hmain)] at h1
    exact h1
  · have h2 := mul_le_mul_of_nonneg_right hhi (le_of_lt hmain)
    rw [div_mul_cancel₀ _ (ne_of_gt hmain)] at h2
    exact h2

theorem theta_bounds {theta thetaPair thetaAE rem main q : ℚ}
    (hmain : 0 < main)
    (hlo : 3087 / 5184 ≤ rem / main)
    (hhi : rem / main ≤ 738 / 665)
    (hAE : thetaAE = 3 - 3 * q / 8 + rem)
    (hpair : thetaPair ≤ 3 / 2 + main)
    (htheta : theta = max thetaPair thetaAE) :
    3 - 3 * q / 8 + 3087 / 5184 * main ≤ theta ∧
      theta ≤ max (3 / 2 + main) (3 - 3 * q / 8 + 738 / 665 * main) := by
  obtain ⟨hremlo, hremhi⟩ := rem_bounds hmain hlo hhi
  constructor
  · rw [htheta]
    have h1 : 3 - 3 * q / 8 + 3087 / 5184 * main ≤ thetaAE := by
      rw [hAE]; linarith
    exact le_trans h1 (le_max_right _ _)
  · rw [htheta]
    apply max_le
    · exact le_trans hpair (le_max_left _ _)
    · have h1 : thetaAE ≤ 3 - 3 * q / 8 + 738 / 665 * main := by
        rw [hAE]; linarith
      exact le_trans h1 (le_max_right _ _)

theorem main_eq {x V Uc main r w G : ℚ}
    (hUc : Uc ≠ 0)
    (hx : x = r * (1 + G))
    (hmain : main = (1 + G) / 4 * w)
    (hfactor : r * V / Uc = w) :
    main = x * V / (4 * Uc) := by
  have h2 : r * V = w * Uc := by
    have h3 := congrArg (fun z : ℚ => z * Uc) hfactor
    rw [div_mul_cancel₀ _ hUc] at h3
    exact h3
  rw [hmain, hx, eq_div_iff (mul_ne_zero (by norm_num) hUc)]
  linear_combination -(1 + G) * h2

theorem ratio_consts : (0 : ℚ) < 3087 / 5184 ∧
    3087 / 5184 < 738 / 665 := by
  constructor <;> norm_num

end EPeakMainStage1
