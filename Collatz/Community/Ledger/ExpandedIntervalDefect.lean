import Mathlib

/-! Expanded-interval windowed defect step bound R2 (delegate
lean-b05b5e743679, thinking-g n-8e60d6c7f9). Abstract real algebra,
no census constants. Part (i) is stated for abstract D, Dmin, Dhi
with Dmin <= D <= Dhi, which is stronger than the defined
D = as*(lo+e)+bs form and instantiates to it. Persistence is NOT
established. -/

namespace CollatzConjecture.ExpandedIntervalDefect

/-- Expanded-interval defect psi: denominator Dhi on the nonnegative
branch, Dmin on the negative branch. -/
noncomputable def psiE (A C Dmin Dhi : ℝ) : ℝ :=
  if 0 ≤ A + C then (A + C) / Dhi else (A + C) / Dmin

theorem expanded_interval_step {s A C E e D Dmin Dhi : ℝ}
    (hs : 0 ≤ s) (hE : 0 ≤ E) (he : -E ≤ e)
    (hDmin : 0 < Dmin) (hlo : Dmin ≤ D) (hhi : D ≤ Dhi) :
    s / Dhi * e + psiE A C Dmin Dhi - s * E * (1 / Dmin - 1 / Dhi)
      ≤ (s * e + A + C) / D := by
  have hD : 0 < D := hDmin.trans_le hlo
  have hDhi : 0 < Dhi := hD.trans_le hhi
  have hpq : 1 / Dhi ≤ 1 / D :=
    one_div_le_one_div_of_le hD hhi
  have hpr : 1 / D ≤ 1 / Dmin :=
    one_div_le_one_div_of_le hDmin hlo
  have heE : 0 ≤ e + E := by linarith
  have h1 : 0 ≤ s * (e + E) * (1 / D - 1 / Dhi) :=
    mul_nonneg (mul_nonneg hs heE) (by linarith)
  have h3 : 0 ≤ s * E * (1 / Dmin - 1 / D) :=
    mul_nonneg (mul_nonneg hs hE) (by linarith)
  by_cases hX : 0 ≤ A + C
  · have h2 : 0 ≤ (A + C) * (1 / D - 1 / Dhi) :=
      mul_nonneg hX (by linarith)
    have hdiff :
        (s * e + A + C) / D
          - (s / Dhi * e + psiE A C Dmin Dhi
              - s * E * (1 / Dmin - 1 / Dhi))
        = s * (e + E) * (1 / D - 1 / Dhi)
          + (A + C) * (1 / D - 1 / Dhi)
          + s * E * (1 / Dmin - 1 / D) := by
      rw [psiE, if_pos hX]
      field_simp
      ring
    linarith
  · have hX' : A + C ≤ 0 := le_of_not_ge hX
    have h2 : 0 ≤ (A + C) * (1 / D - 1 / Dmin) :=
      mul_nonneg_of_nonpos_of_nonpos hX' (by linarith)
    have hdiff :
        (s * e + A + C) / D
          - (s / Dhi * e + psiE A C Dmin Dhi
              - s * E * (1 / Dmin - 1 / Dhi))
        = s * (e + E) * (1 / D - 1 / Dhi)
          + (A + C) * (1 / D - 1 / Dmin)
          + s * E * (1 / Dmin - 1 / D) := by
      rw [psiE, if_neg hX]
      field_simp
      ring
    linarith

theorem stay_lower {s A C E e a_s bs lo D : ℝ}
    (hDdef : D = a_s * (lo + e) + bs) (hD : 0 < D)
    (he : -E ≤ e) (hsa : 0 ≤ s + E * a_s)
    (hC : -A - E * ((a_s * lo + bs) - s - E * a_s) ≤ C) :
    -E ≤ (s * e + A + C) / D := by
  rw [le_div_iff₀ hD]
  have hprod : 0 ≤ (s + E * a_s) * (e + E) :=
    mul_nonneg hsa (by linarith)
  have hdiff :
      (s * e + A + C) - (-E * D)
        = (s + E * a_s) * (e + E)
          + (C - (-A - E * ((a_s * lo + bs) - s - E * a_s))) := by
    rw [hDdef]
    ring
  linarith

#print axioms expanded_interval_step
#print axioms stay_lower

end CollatzConjecture.ExpandedIntervalDefect
