import Mathlib

/-!
# Theta bookkeeping: a four-step contraction `λ^11` gives the bound `θ = 0.47`

Abstract bookkeeping from note n-3b08f60193 §4, with `λ = 0.7599` and `θ = 0.47`.
If a nonnegative sequence `p` contracts by `λ^11` every four steps, then
`p v ≤ A0 · θ^(v+16)` for all `v`, where `A0` is the explicit maximum of `p v / θ^(v+16)`
over `v < 4`. The key numeric fact is `0.7599^11 = 0.0487888… ≤ 0.47^4 = 0.04879681` (`lam_le`).

The donor θ-bound itself (instantiating `p` by the donor tail potential) is NOT claimed here.
-/

namespace CollatzConjecture.ThetaBookkeeping

/-- The explicit constant: the maximum of `p v / θ^(v+16)` over `v < 4`. -/
noncomputable def A0 (p : ℕ → ℝ) : ℝ :=
  max (max (p 0 / (47 / 100) ^ 16) (p 1 / (47 / 100) ^ 17))
    (max (p 2 / (47 / 100) ^ 18) (p 3 / (47 / 100) ^ 19))

theorem lam_le : ((7599 : ℝ) / 10000) ^ 11 ≤ (47 / 100) ^ 4 := by norm_num

theorem A0_nonneg (p : ℕ → ℝ) (hp : ∀ v, 0 ≤ p v) : 0 ≤ A0 p :=
  le_trans (div_nonneg (hp 0) (by positivity)) (le_trans (le_max_left _ _) (le_max_left _ _))

theorem base_le (p : ℕ → ℝ) {v : ℕ} (hv : v < 4) : p v ≤ A0 p * (47 / 100) ^ (v + 16) := by
  have hθ : (0 : ℝ) < (47 / 100) ^ (v + 16) := by positivity
  rw [← div_le_iff₀ hθ]
  interval_cases v
  · show p 0 / (47 / 100) ^ 16 ≤ A0 p
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  · show p 1 / (47 / 100) ^ 17 ≤ A0 p
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  · show p 2 / (47 / 100) ^ 18 ≤ A0 p
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  · show p 3 / (47 / 100) ^ 19 ≤ A0 p
    exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- Four-step contraction by `λ^11 = 0.7599^11` gives geometric decay at rate `θ = 0.47`. -/
theorem theta_bound (p : ℕ → ℝ) (hp : ∀ v, 0 ≤ p v)
    (hstep : ∀ v, p (v + 4) ≤ (7599 / 10000) ^ 11 * p v) :
    ∀ v, p v ≤ A0 p * (47 / 100) ^ (v + 16) := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    rcases lt_or_ge v 4 with hv | hv
    · exact base_le p hv
    · obtain ⟨w, rfl⟩ : ∃ w, v = w + 4 := ⟨v - 4, by omega⟩
      have h1 := ih w (by omega)
      have hA : 0 ≤ A0 p * (47 / 100 : ℝ) ^ (w + 16) :=
        mul_nonneg (A0_nonneg p hp) (by positivity)
      calc p (w + 4) ≤ (7599 / 10000) ^ 11 * p w := hstep w
        _ ≤ (7599 / 10000) ^ 11 * (A0 p * (47 / 100) ^ (w + 16)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (47 / 100) ^ 4 * (A0 p * (47 / 100) ^ (w + 16)) :=
          mul_le_mul_of_nonneg_right lam_le hA
        _ = A0 p * (47 / 100) ^ (w + 4 + 16) := by ring

end CollatzConjecture.ThetaBookkeeping
