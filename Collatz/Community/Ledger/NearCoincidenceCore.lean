import Mathlib

/-!
# Near-coincidences `|3^Q - 2^M| ≤ M^2`: abstract core

Part `lean-3f5f61ec064e`.  Abstract core for the coprime and
super-exponential spacing statements: the `Bad` window bounds,
distinct-ratio cross-product separation `|Q₁M₂ - Q₂M₁| ≥ 1`,
and the spacing algebra deriving
`(4 * M₁^2 : ℝ) * M₂ ≥ 2 ^ M₁ * Real.log 3` from the
approximation input
`|Q/M - log 2 / log 3| ≤ 2M / (2^M * log 3)` applied at both
scales (left as an explicit hypothesis, as in the part proof
sketch).

Explicit remaining, not proved here: the factorisation
`3^(g*p) - 2^(g*q) = (3^p - 2^q) * Σ` coprimality argument,
the `q ≤ 12` log gap `|q * log 2 / log 3 - p| ≥ 0.0474`, the
approximation bound itself, and the optional
`LogTwoThreeGap.abs_gap` exclusion, toward the StepOnS
early-clock donor-meeting exclusion and
`noDivergentOrbit` / `noNontrivialCycle`.  Collatz is not
proved.
-/

namespace NearCoincidenceCore

/-- Near-coincidence predicate from the part statement. -/
def Bad (M Q : ℕ) : Prop :=
  1 ≤ Q ∧ |(3 : ℤ) ^ Q - 2 ^ M| ≤ (M : ℤ) ^ 2

/-- Window bounds from `Bad`. -/
theorem bad_window {M Q : ℕ} (h : Bad M Q) :
    (2 : ℤ) ^ M - (M : ℤ) ^ 2 ≤ 3 ^ Q ∧
    (3 : ℤ) ^ Q ≤ 2 ^ M + (M : ℤ) ^ 2 := by
  have h1 := abs_le.mp h.2
  constructor <;> linarith [h1.1, h1.2]

/-- Distinct ratios give cross-product separation at least 1. -/
theorem cross_separation {Q₁ M₁ Q₂ M₂ : ℕ}
    (h : Q₁ * M₂ ≠ Q₂ * M₁) :
    1 ≤ |(Q₁ : ℤ) * M₂ - Q₂ * M₁| := by
  have hne : (Q₁ : ℤ) * M₂ - Q₂ * M₁ ≠ 0 := by
    intro hz
    apply h
    have : (Q₁ : ℤ) * M₂ = Q₂ * M₁ := by linarith
    exact_mod_cast this
  exact Int.one_le_abs hne

/-- Coprime pairs with equal ratio are equal: the step from
coprimality (part statement (N), explicit input here) to
distinct ratios at distinct scales. -/
theorem eq_of_coprime_ratio {Q₁ M₁ Q₂ M₂ : ℕ}
    (h₁ : Nat.Coprime Q₁ M₁) (h₂ : Nat.Coprime Q₂ M₂)
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (h : Q₁ * M₂ = Q₂ * M₁) :
    M₁ = M₂ ∧ Q₁ = Q₂ := by
  have hdvd₁ : M₁ ∣ M₂ := by
    apply Nat.Coprime.dvd_of_dvd_mul_right h₁.symm
    exact ⟨Q₂, by rw [mul_comm M₂ Q₁, h, mul_comm]⟩
  have hdvd₂ : M₂ ∣ M₁ := by
    apply Nat.Coprime.dvd_of_dvd_mul_right h₂.symm
    exact ⟨Q₁, by rw [mul_comm M₁ Q₂, ← h, mul_comm]⟩
  have hM : M₁ = M₂ := Nat.dvd_antisymm hdvd₁ hdvd₂
  refine ⟨hM, ?_⟩
  subst hM
  exact Nat.mul_right_cancel hM₁ h

/-- Spacing algebra: approximation at both scales plus
cross-product separation gives the super-exponential spacing
bound, with the approximation estimate as explicit input.
Here `α` plays the role of `log 2 / log 3` and `L` of
`Real.log 3`. -/
theorem spacing_of_approx {Q₁ M₁ Q₂ M₂ : ℕ} {α L : ℝ}
    (hM₁ : (0 : ℝ) < M₁) (hM₂ : (0 : ℝ) < M₂)
    (hL : 0 < L)
    (hApprox₁ : |(Q₁ : ℝ) / M₁ - α| ≤
      2 * M₁ / (2 ^ M₁ * L))
    (hApprox₂ : |(Q₂ : ℝ) / M₂ - α| ≤
      2 * M₂ / (2 ^ M₂ * L))
    (hSep : (1 : ℝ) ≤ |(Q₁ : ℝ) * M₂ - Q₂ * M₁|)
    (hMono : 2 * M₂ / (2 ^ M₂ * L) ≤ 2 * M₁ / (2 ^ M₁ * L))
    (hPow : (0 : ℝ) < 2 ^ M₁) :
    (4 * (M₁ : ℝ) ^ 2) * M₂ ≥ 2 ^ M₁ * L := by
  have hTri : |(Q₁ : ℝ) / M₁ - Q₂ / M₂| ≤
      2 * M₁ / (2 ^ M₁ * L) + 2 * M₂ / (2 ^ M₂ * L) := by
    have h := abs_add_le ((Q₁ : ℝ) / M₁ - α) (α - Q₂ / M₂)
    have h2 : |(α : ℝ) - Q₂ / M₂| = |(Q₂ : ℝ) / M₂ - α| := by
      rw [abs_sub_comm]
    have h3 : (Q₁ : ℝ) / M₁ - α + (α - Q₂ / M₂) =
        Q₁ / M₁ - Q₂ / M₂ := by ring
    rw [h3, h2] at h
    exact le_trans h (add_le_add hApprox₁ hApprox₂)
  have hBound : |(Q₁ : ℝ) / M₁ - Q₂ / M₂| ≤
      4 * M₁ / (2 ^ M₁ * L) := by
    refine le_trans hTri ?_
    have : 2 * M₁ / (2 ^ M₁ * L) + 2 * M₂ / (2 ^ M₂ * L) ≤
        2 * M₁ / (2 ^ M₁ * L) + 2 * M₁ / (2 ^ M₁ * L) :=
      by linarith [hMono]
    refine le_trans this ?_
    rw [← two_mul]
    ring_nf
    exact le_refl _
  have hCross : |(Q₁ : ℝ) * M₂ - Q₂ * M₁| =
      M₁ * M₂ * |(Q₁ : ℝ) / M₁ - Q₂ / M₂| := by
    rw [← abs_of_pos (mul_pos hM₁ hM₂), ← abs_mul]
    congr 1
    field_simp
  have hKey : (1 : ℝ) ≤ M₁ * M₂ * (4 * M₁ / (2 ^ M₁ * L)) := by
    rw [hCross] at hSep
    refine le_trans hSep ?_
    apply mul_le_mul_of_nonneg_left hBound
    positivity
  have hPos : (0 : ℝ) < 2 ^ M₁ * L := mul_pos hPow hL
  have hKey2 : (1 : ℝ) ≤ (M₁ * M₂ * (4 * M₁)) / (2 ^ M₁ * L) := by
    convert hKey using 1
    field_simp
  have h2 := (le_div_iff₀ hPos).mp hKey2
  nlinarith [h2, hM₁, hM₂, hL, hPow]

/-- Exact small-scale arithmetic: `2^13 = 8192`,
`3^8 = 6561`, and the `M = 13` window width `2 * 13^2 = 338`
is below `2^13`. -/
theorem small_scale : (2 : ℕ) ^ 13 = 8192 ∧ 3 ^ 8 = 6561 ∧
    2 * 13 ^ 2 < 2 ^ 13 := by
  norm_num

end NearCoincidenceCore
