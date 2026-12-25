import Mathlib

/-! EpeakCrossoverSharpStage1 for lean-b1b399ea888b: abstract Lemma2
(-B bound) and Lemma1 deficit identity from n-d99bff0169, explicit
hypotheses only. delta_c bound / E_peak / Gamma NOT established. -/
namespace EpeakCrossoverSharpStage1

theorem negB_ge {r K x e u phi : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 32) (hK0 : 0 ≤ K) (he : 0 ≤ e)
    (hu0 : 0 ≤ u) (hu : u < 1) (hK : K = r * x)
    (hh0 : 0 ≤ (1 - x) / 4 + 7 * K / 16)
    (hphi1 : 1 / (1 - u) ≤ phi) (hphi2 : (1 : ℝ) ≤ phi) :
    (r + 2 * K) / 4 + 381 * e / 64
      ≤ phi * ((1 - x) / 4 + 7 * K / 16 + 3 * e / 2) * (4 - r)
        - (1 - r / 2) * (1 + K - x) / (1 - u) := by
  have h1u : (0 : ℝ) < 1 - u := by linarith only [hu]
  have hdiff : (4 - r) * ((1 - x) / 4 + 7 * K / 16)
      - (1 - r / 2) * (1 + K - x) = r / 4 + K / 2 + K * r / 16 := by
    rw [hK]; ring
  have hstep1 : ((1 - x) / 4 + 7 * K / 16) * (4 - r) / (1 - u)
      ≤ phi * ((1 - x) / 4 + 7 * K / 16) * (4 - r) := by
    have hnn : (0 : ℝ) ≤ ((1 - x) / 4 + 7 * K / 16) * (4 - r) := by
      apply mul_nonneg hh0; linarith only [hr]
    calc ((1 - x) / 4 + 7 * K / 16) * (4 - r) / (1 - u)
        = (1 / (1 - u)) * (((1 - x) / 4 + 7 * K / 16) * (4 - r)) := by ring
      _ ≤ phi * (((1 - x) / 4 + 7 * K / 16) * (4 - r)) :=
          mul_le_mul_of_nonneg_right hphi1 hnn
      _ = phi * ((1 - x) / 4 + 7 * K / 16) * (4 - r) := by ring
  have hstep2 : (3 * e / 2) * (4 - r)
      ≤ phi * (3 * e / 2) * (4 - r) := by
    have hnn : (0 : ℝ) ≤ (3 * e / 2) * (4 - r) := by
      apply mul_nonneg (by linarith only [he]); linarith only [hr]
    calc (3 * e / 2) * (4 - r)
        = 1 * ((3 * e / 2) * (4 - r)) := by ring
      _ ≤ phi * ((3 * e / 2) * (4 - r)) :=
          mul_le_mul_of_nonneg_right hphi2 hnn
      _ = phi * (3 * e / 2) * (4 - r) := by ring
  have hstep3 : (r + 2 * K) / 4
      ≤ ((1 - x) / 4 + 7 * K / 16) * (4 - r) / (1 - u)
        - (1 - r / 2) * (1 + K - x) / (1 - u) := by
    rw [← sub_div]
    have heq : ((1 - x) / 4 + 7 * K / 16) * (4 - r)
        - (1 - r / 2) * (1 + K - x) = r / 4 + K / 2 + K * r / 16 := by
      have := hdiff; linarith only [this]
    rw [heq]
    have hnum : (r + 2 * K) / 4 ≤ r / 4 + K / 2 + K * r / 16 := by
      have : (0 : ℝ) ≤ K * r / 16 := by positivity
      linarith only [this]
    calc (r + 2 * K) / 4 = ((r + 2 * K) / 4) / 1 := by ring
      _ ≤ (r / 4 + K / 2 + K * r / 16) / (1 - u) := by
          rw [div_le_div_iff₀ (by norm_num) h1u]
          have hkr : (0 : ℝ) ≤ K * r / 16 := by positivity
          have hprod : (0 : ℝ) ≤ (r + 2 * K) / 4 * u := by
            apply mul_nonneg _ hu0; linarith only [hr0, hK0]
          nlinarith only [hnum, hkr, hprod, hr0, hK0]
  have hstep4 : 381 * e / 64 ≤ (3 * e / 2) * (4 - r) := by
    nlinarith only [he, hr, mul_nonneg he (show (0:ℝ) ≤ 1 / 32 - r by linarith only [hr])]
  have hexpand : phi * ((1 - x) / 4 + 7 * K / 16 + 3 * e / 2) * (4 - r)
      = phi * ((1 - x) / 4 + 7 * K / 16) * (4 - r)
        + phi * (3 * e / 2) * (4 - r) := by ring
  rw [hexpand]
  linarith only [hstep1, hstep2, hstep3, hstep4]

theorem deficit_eq {Uc x K e u v : ℝ} (hUc : Uc ≠ 0)
    (hden : (1 : ℝ) - u - v ≠ 0) :
    1 - 4 * Uc * ((1 - x) / 4 + 7 * K / 16 + 3 * e / 2) / (Uc * (1 - u - v))
      = (x - u - v - 7 * K / 4 - 6 * e) / (1 - u - v) := by
  field_simp
  ring

end EpeakCrossoverSharpStage1
