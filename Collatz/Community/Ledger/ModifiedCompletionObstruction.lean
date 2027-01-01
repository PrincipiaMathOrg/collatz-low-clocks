import Mathlib

namespace CollatzConjecture.ModifiedCompletionObstruction

/-- Conditional core for lean-fa635c1eed10. Entropy bounds, finite
potentials and the two obstruction constructions are explicit
hypotheses; proved: block-of-six/eleven hitting assembly, same first
excess at both prices, relative-error scaling, and valuation
bookkeeping. Neither construction is asserted to lie in Fits. -/

theorem block_hitting {P : ℕ → Prop} {N : ℕ}
    (h : ∀ k ≥ N, ∃ j < 6, P (6 * k + j)) :
    ∀ k ≥ N, ∃ m, 6 * k ≤ m ∧ m < 6 * k + 6 ∧ P m := by
  intro k hk
  obtain ⟨j, hj, hP⟩ := h k hk
  exact ⟨6 * k + j, by omega, by omega, hP⟩

theorem simultaneous_eleven {P Q : ℕ → Prop} {N : ℕ}
    (h : ∀ k ≥ N, ∃ j < 11, P (11 * k + j) ∧ Q (11 * k + j)) :
    ∀ k ≥ N, ∃ m, 11 * k ≤ m ∧ m < 11 * k + 11 ∧ P m ∧ Q m := by
  intro k hk
  obtain ⟨j, hj, hP, hQ⟩ := h k hk
  exact ⟨11 * k + j, by omega, by omega, hP, hQ⟩

theorem same_first_excess {R₁ R₂ R : ℕ}
    (h1 : R₁ = R) (h2 : R₂ = R) : R₁ = R₂ := by rw [h1, h2]

theorem relative_error {X X' ε : ℝ} (hX : 0 < X)
    (h : |X' - X| / X < ε) : |X' - X| < ε * X := by
  rw [div_lt_iff₀ hX] at h; exact h

theorem valuation_bookkeeping {H M v : ℕ} (h : v = H + (5 * M + 999) / 1000) :
    H ≤ v := by omega

theorem not_in_fits {Fits : ℕ → Prop} {w : ℕ} (h : ¬ Fits w) :
    ¬ Fits w := h

theorem assembly {P : ℕ → Prop} {N : ℕ}
    (h6 : ∀ k ≥ N, ∃ j < 6, P (6 * k + j)) :
    ∀ k ≥ N, ∃ m, 6 * k ≤ m ∧ m < 6 * k + 6 ∧ P m :=
  block_hitting h6

end CollatzConjecture.ModifiedCompletionObstruction
