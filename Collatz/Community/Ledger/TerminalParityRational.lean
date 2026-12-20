import Mathlib

namespace CollatzConjecture.TerminalParityRational

/-- Conditional core for lean-bea7732844ed.
The analytic lift/count/terminal-parity inputs of n-f3226c9ebd Part I
are explicit hypotheses in the assembly theorem; what is proved here
is the rational separation forcing a single rational, the span
inequalities, and the exact-common scaling. -/

theorem rat_separation {P P' v v' : ℕ} (hv : 0 < v) (hv' : 0 < v')
    (hne : (P : ℝ) / v ≠ P' / v') :
    1 / ((v : ℝ) * v') ≤ |(P : ℝ) / v - P' / v'| := by
  have hcross : (P : ℤ) * v' ≠ P' * v := by
    intro h
    apply hne
    have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
    have hv'R : (v' : ℝ) ≠ 0 := by exact_mod_cast hv'.ne'
    field_simp
    have hR : (P : ℝ) * v' = P' * v := by exact_mod_cast h
    linarith [hR]
  have h1 : 1 ≤ |(P : ℤ) * v' - P' * v| := by
    have : (P : ℤ) * v' - P' * v ≠ 0 := sub_ne_zero.mpr hcross
    exact Int.one_le_abs this
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hv'R : (0 : ℝ) < v' := by exact_mod_cast hv'
  have hdiff : (P : ℝ) / v - P' / v'
      = ((P : ℝ) * v' - P' * v) / (v * v') := by field_simp
  rw [hdiff, abs_div]
  have hnum : (1 : ℝ) ≤ |(P : ℝ) * v' - P' * v| := by
    have h := h1
    rw [show ((P : ℝ) * v' - P' * v) = (((P : ℤ) * v' - P' * v : ℤ) : ℝ) by push_cast; ring]
    exact_mod_cast h
  have hden : |(v : ℝ) * v'| = v * v' := abs_of_pos (mul_pos hvR hv'R)
  rw [hden]
  have hmul := mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr (le_of_lt (mul_pos hvR hv'R)))
  simpa [div_eq_mul_inv] using hmul

theorem single_rational {X : ℝ} {P P' v v' : ℕ} (hv : 0 < v) (hv' : 0 < v')
    (h1 : |X - P / v| < 1 / (2 * ((v : ℝ) * v')))
    (h2 : |X - P' / v'| < 1 / (2 * ((v : ℝ) * v'))) :
    (P : ℝ) / v = P' / v' := by
  by_contra hne
  have hsep := rat_separation hv hv' hne
  have htri : |(P : ℝ) / v - P' / v'| ≤ |X - P / v| + |X - P' / v'| := by
    have h := abs_add_le (X - P / v) (-(X - P' / v'))
    rw [abs_neg] at h
    have heq : (X - P / v) + -(X - P' / v') = P' / v' - P / v := by ring
    rw [heq, abs_sub_comm] at h
    exact h
  have hpos : (0 : ℝ) < v * v' := by positivity
  have : |(P : ℝ) / v - P' / v'| < 1 / ((v : ℝ) * v') := by
    have e : 1 / (2 * ((v : ℝ) * v')) + 1 / (2 * ((v : ℝ) * v'))
        = 1 / ((v : ℝ) * v') := by field_simp; ring
    linarith [htri, h1, h2, e.le]
  linarith

theorem span_bounds {Q y : ℝ} (hQ : 0 < Q)
    (hlo : 0.9 * Q < y) (hhi : y < 1.5 * Q) :
    0.9 < y / Q ∧ y / Q < 1.5 ∧ y / Q < (5 / 3) * 0.9 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hQ]; linarith
  · rw [div_lt_iff₀ hQ]; linarith
  · rw [div_lt_iff₀ hQ]; linarith

theorem exact_common_scaling {X P v A B : ℝ} (hA : 0 < A)
    (h : |X - P / v| * A < B) :
    |A * X - A * (P / v)| < B := by
  rw [← mul_sub, abs_mul, abs_of_pos hA, mul_comm]
  exact h

theorem combined_bound {count bound₁ bound₂ : ℝ}
    (h1 : count ≤ bound₁) (h2 : bound₁ ≤ bound₂) : count ≤ bound₂ :=
  le_trans h1 h2

/-- Assembly: given the analytic inputs (common t, reduced P/v,
approximation and valuation range) as explicit hypotheses, the
rational is unique among denominator-bounded approximants satisfying
the separation-scale error bound. -/
theorem assembly {X : ℝ} {P v : ℕ} (hv : 0 < v)
    (happrox : |X - P / v| < 1 / (2 * ((v : ℝ) * v)))
    {P' v' : ℕ} (hv' : 0 < v') (hvle : v' ≤ v)
    (happrox' : |X - P' / v'| < 1 / (2 * ((v : ℝ) * v))) :
    (P : ℝ) / v = P' / v' := by
  have hpos : (0 : ℝ) < v * v' := by positivity
  have hle : (v : ℝ) * v' ≤ v * v := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast hvle
  have : 1 / (2 * ((v : ℝ) * v)) ≤ 1 / (2 * ((v : ℝ) * v')) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith [hle]
  have h1 : |X - P / v| < 1 / (2 * ((v : ℝ) * v')) := by linarith
  have h2 : |X - P' / v'| < 1 / (2 * ((v : ℝ) * v')) := by linarith
  exact single_rational hv hv' h1 h2

end CollatzConjecture.TerminalParityRational
