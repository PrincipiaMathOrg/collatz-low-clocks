import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace CollatzConjecture.SharpTailKappa

/- Staged abstract core: sharp 1/sqrt(ell) tail form,
quadrupling ratio, kappa = 2/sqrt(pi) bounds, ML variance
normalization. ML restarted-chain hypothesis, renewal/
Karamata derivation, hazard/local limit are explicit
hypotheses / not claimed. -/

/-- Sharp tail form C / sqrt(ell). -/
noncomputable def tailForm (C ell : ℝ) : ℝ := C / Real.sqrt ell

/-- Quadrupling the lag exactly halves the sharp tail. -/
theorem tailForm_quadruple {C ell : ℝ} (hell : 0 < ell) :
    tailForm C (4 * ell) = tailForm C ell / 2 := by
  unfold tailForm
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  have h2 : Real.sqrt (4:ℝ) = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h2]
  field_simp

/-- Tail form is antitone in the lag for nonnegative C. -/
theorem tailForm_antitone {C ell₁ ell₂ : ℝ} (hC : 0 ≤ C)
    (h1 : 0 < ell₁) (h12 : ell₁ ≤ ell₂) :
    tailForm C ell₂ ≤ tailForm C ell₁ := by
  unfold tailForm
  gcongr

/-- Recovering the constant: tail * sqrt(ell) = C. -/
theorem tailForm_mul_sqrt {C ell : ℝ} (hell : 0 < ell) :
    tailForm C ell * Real.sqrt ell = C := by
  unfold tailForm
  field_simp

/-- kappa = 2 / sqrt(pi) lies strictly between 1 and 2. -/
theorem kappa_bounds {pi : ℝ} (hpi1 : 3 < pi) (hpi2 : pi < 4) :
    1 < 2 / Real.sqrt pi ∧ 2 / Real.sqrt pi < 2 := by
  have hpi_pos : 0 < pi := by linarith
  constructor
  · rw [lt_div_iff₀ (Real.sqrt_pos.mpr hpi_pos)]
    have h : Real.sqrt pi < 2 := by
      rw [show (2:ℝ) = Real.sqrt 4 by
        rw [show (4:ℝ) = 2^2 by norm_num]
        exact (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt hpi_pos.le hpi2
    linarith
  · rw [div_lt_iff₀ (Real.sqrt_pos.mpr hpi_pos)]
    have h : (1:ℝ) < Real.sqrt pi := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    linarith

/-- Excursion scaling: doubling |e| doubles |e|*kappa/sqrt(x). -/
theorem excursion_double {e kappa x : ℝ} :
    |2 * e| * kappa / Real.sqrt x
      = 2 * (|e| * kappa / Real.sqrt x) := by
  rw [abs_mul]
  simp
  ring

/-- ML variance normalization: the stated second-moment bound
divided by x > 0. ML itself is the explicit hypothesis. -/
theorem ml_normalized {E C x e : ℝ} (hx : 0 < x)
    (hML : E ≤ C * x * (1 + Real.log (2 + |e|)
      + Real.log (2 + x))) :
    E / x ≤ C * (1 + Real.log (2 + |e|) + Real.log (2 + x)) := by
  rw [div_le_iff₀ hx]
  calc E ≤ C * x * (1 + Real.log (2 + |e|) + Real.log (2 + x)) := hML
    _ = C * (1 + Real.log (2 + |e|) + Real.log (2 + x)) * x := by ring

/-- Karamata consequence packaging: an exact sharp tail
S(ell) = kappa*U/sqrt(ell) halves under quadrupling and
recovers kappa*U. The asymptotic derivation is not claimed. -/
theorem karamata_consequence {S : ℝ → ℝ} {kappa U ell : ℝ}
    (hell : 0 < ell)
    (hS : ∀ t > 0, S t = tailForm (kappa * U) t) :
    S (4 * ell) = S ell / 2 ∧ S ell * Real.sqrt ell = kappa * U := by
  constructor
  · rw [hS _ (by positivity), hS _ hell]
    exact tailForm_quadruple hell
  · rw [hS _ hell]
    exact tailForm_mul_sqrt hell

end CollatzConjecture.SharpTailKappa
