import Mathlib

/-!
Shift implies portfolio `Ω(r^(-1/2))`, abstract conditional core.

If a positive-probability prefix of mass `a > 0` is followed by a
shifted survival probability `P_X(s) ≥ c_X / sqrt(s)` with
`c_X > 0`, then the portfolio survival `f_r = a * P_X(r)`
satisfies `f_r ≥ (a * c_X) / sqrt(r)` for all `r ≥ 1`, i.e.
`f_r = Ω(r^(-1/2))` in the explicit sense below.  With the
binomial lower constant pinned at `c_X = 1596/1000` (the
`1.596` of n-03d61d4c6f / n-11b3af5e5c, approximately
`sqrt(8/π)`) and unit prefix mass, `f_r ≥ (1596/1000) / sqrt(r)`.

Honest scope: the prefix mass, the shifted lower bound
`P_X(s) ≥ c_X / sqrt(s)`, and the identification `f_r = a * P_X(r)`
are explicit hypotheses.  Comparability, the merge_7 composition,
and both Row314 callbacks are not discharged here.
-/

namespace CollatzConjecture.PortfolioOmega

/-- Explicit `Ω(r^(-1/2))`: a positive constant lower bound
against `1 / sqrt(r)` for all `r ≥ 1`. -/
def IsOmegaInvSqrt (f : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 1 ≤ r → c / Real.sqrt r ≤ f r

/-- Positive-probability prefix plus shifted `c_X / sqrt(s)`
lower bound gives `Ω(r^(-1/2))` portfolio survival. -/
theorem omega_of_prefix_shift {a cX : ℝ} {PX f : ℕ → ℝ}
    (ha : 0 < a) (hcX : 0 < cX)
    (hPX : ∀ s : ℕ, 1 ≤ s → cX / Real.sqrt s ≤ PX s)
    (hf : ∀ r, f r = a * PX r) :
    IsOmegaInvSqrt f := by
  refine ⟨a * cX, mul_pos ha hcX, fun r hr => ?_⟩
  rw [hf r]
  have hsqrt : (0 : ℝ) < Real.sqrt r :=
    Real.sqrt_pos.mpr (by exact_mod_cast hr)
  calc a * cX / Real.sqrt r = a * (cX / Real.sqrt r) := by ring
    _ ≤ a * PX r :=
        mul_le_mul_of_nonneg_left (hPX r hr) ha.le

/-- Pinned binomial constant form: unit prefix mass and
`c_X = 1596/1000` give `f_r ≥ (1596/1000) / sqrt(r)`. -/
theorem omega_binom_constant {PX f : ℕ → ℝ}
    (hPX : ∀ s : ℕ, 1 ≤ s → (1596 / 1000 : ℝ) / Real.sqrt s ≤ PX s)
    (hf : ∀ r, f r = PX r) :
    IsOmegaInvSqrt f ∧
      ∀ r : ℕ, 1 ≤ r → (1596 / 1000 : ℝ) / Real.sqrt r ≤ f r := by
  constructor
  · exact omega_of_prefix_shift (a := 1) (by norm_num) (by norm_num)
      hPX (fun r => by rw [hf r, one_mul])
  · intro r hr
    rw [hf r]
    exact hPX r hr

end CollatzConjecture.PortfolioOmega
