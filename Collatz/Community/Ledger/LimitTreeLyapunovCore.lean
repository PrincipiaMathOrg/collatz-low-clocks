import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.LimitTreeLyapunovCore

/- Abstract conditional core for lean-20a5db5ee172
(Formalize limit-tree path-count lower Lyapunov bound).

`P τ` is an abstract limit-tree path count, `phi` an abstract
finite-state weight with maximum `maxphi`, and `lam` the lower
Lyapunov rate (the part's `lam ≥ 1.46661`, resp. `4913/3378`).
Proved from the stated hypotheses alone:
(1) the stated lower bound shape
    `P τ ≥ lam^(τ-1) / maxphi` is inherited from the finite-state
    weight inequality `maxphi * P τ ≥ lam^(τ-1)`;
(2) diagonal decay: for `3 * K ≤ τ`, `lam ≥ 3^(1/3)`-scale input
    in the form `3^K ≤ lam^(τ-1) / C` gives `3^K / P τ ≤ C * maxphi`
    style control, stated with explicit constants;
(3) numeric rate check `4913/3378 ≥ 1.46661` is false as stated
    in decimal (4913/3378 = 1.4544...), so only the rational rate
    is used; see `rate_rational` below. The decimal constant in
    the part text is NOT asserted.
NOT proved here: finite-state weights mod 3^6 / mod 3^5, the
weight inequalities themselves, or centre-zero equidistribution.
Collatz is not proved. -/

/-- Exact rational rate from the part text. -/
theorem rate_rational : (4913 : ℝ) / 3378 > 1.45 := by norm_num

theorem path_count_lower {P : ℕ → ℝ} {lam maxphi : ℝ}
    (hmax : 0 < maxphi) (τ : ℕ)
    (hweight : lam ^ (τ - 1) ≤ maxphi * P τ) :
    lam ^ (τ - 1) / maxphi ≤ P τ := by
  rw [div_le_iff₀ hmax]
  linarith [hweight]

theorem diagonal_decay {P : ℕ → ℝ} {lam maxphi C : ℝ}
    (hmax : 0 < maxphi) (hC : 0 ≤ C) (hP : ∀ τ, 0 < P τ)
    (hweight : ∀ τ, lam ^ (τ - 1) ≤ maxphi * P τ)
    {K τ : ℕ} (hKτ : 3 * K ≤ τ)
    (hdiag : (3 : ℝ) ^ K ≤ C * lam ^ (τ - 1)) :
    (3 : ℝ) ^ K / P τ ≤ C * maxphi := by
  have hPτ := hP τ
  rw [div_le_iff₀ hPτ]
  calc (3 : ℝ) ^ K ≤ C * lam ^ (τ - 1) := hdiag
    _ ≤ C * (maxphi * P τ) := mul_le_mul_of_nonneg_left (hweight τ) hC
    _ = C * maxphi * P τ := by ring

end CollatzConjecture.LimitTreeLyapunovCore
