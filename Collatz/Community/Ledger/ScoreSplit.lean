import Mathlib
import Collatz.Community.Ledger.SignedPairs

/-!
# Block score split: the B score is controlled by the mass of biased residues

For block-start weights `w a ≥ 0` on residues `a < 2^ℓ`, the weighted score
`∑ w a · ((2 J(a) - ℓ)^2 - 2ℓ)` (`SignedPairs.signed_form`, `J = oddCount ℓ`) satisfies, for every
threshold `T ≥ 0`,
`∑ w F ≤ (T - 2ℓ) ∑ w + ℓ^2 ∑_{(2J-ℓ)^2 > T} w` (`score_split`).
Only residues with odd-count excess above `√T` can push the score above `(T - 2ℓ)` per unit mass.
Combined with `BiasedMass.biased_mass` (Cauchy–Schwarz over that residue set) this bounds the
§5 B score `P_k` by the collision sum of §5 D.
-/

namespace CollatzConjecture.ScoreSplit


open Finset CollatzConjecture.SignedPrefixGate

/-- The block score as a function of the residue. -/
def F (ℓ a : ℕ) : ℝ := (2 * (oddCount ℓ a : ℝ) - ℓ) ^ 2 - 2 * ℓ

theorem score_split (ℓ : ℕ) (w : ℕ → ℝ) (hw : ∀ a, 0 ≤ w a) (T : ℝ) (hT : 0 ≤ T) :
    ∑ a ∈ range (2 ^ ℓ), w a * F ℓ a ≤
      (T - 2 * ℓ) * ∑ a ∈ range (2 ^ ℓ), w a +
        (ℓ : ℝ) ^ 2 * ∑ a ∈ (range (2 ^ ℓ)).filter
          (fun a => T < (2 * (oddCount ℓ a : ℝ) - ℓ) ^ 2), w a := by
  rw [mul_sum, mul_sum, ← sum_filter_add_sum_filter_not (range (2 ^ ℓ))
    (fun a => T < (2 * (oddCount ℓ a : ℝ) - ℓ) ^ 2) (fun a => w a * F ℓ a),
    ← sum_filter_add_sum_filter_not (range (2 ^ ℓ))
    (fun a => T < (2 * (oddCount ℓ a : ℝ) - ℓ) ^ 2) (fun a => (T - 2 * ℓ) * w a)]
  have hJ : ∀ a, (2 * (oddCount ℓ a : ℝ) - ℓ) ^ 2 ≤ (ℓ : ℝ) ^ 2 := by
    intro a
    have h1 : (oddCount ℓ a : ℝ) ≤ ℓ := by exact_mod_cast oddCount_le ℓ a
    have h0 : (0 : ℝ) ≤ oddCount ℓ a := Nat.cast_nonneg _
    nlinarith
  have hbig : ∑ a ∈ (range (2 ^ ℓ)).filter
        (fun a => T < (2 * (oddCount ℓ a : ℝ) - ℓ) ^ 2), w a * F ℓ a ≤
      ∑ a ∈ (range (2 ^ ℓ)).filter
        (fun a => T < (2 * (oddCount ℓ a : ℝ) - ℓ) ^ 2), ((T - 2 * ℓ) * w a + (ℓ : ℝ) ^ 2 * w a) := by
    refine sum_le_sum fun a _ => ?_
    have h2 := mul_nonneg (hw a)
      (by linarith [hJ a] : (0 : ℝ) ≤ T + (ℓ : ℝ) ^ 2 - (2 * (oddCount ℓ a : ℝ) - ℓ) ^ 2)
    unfold F
    nlinarith [h2]
  have hsmall : ∑ a ∈ (range (2 ^ ℓ)).filter
        (fun a => ¬ T < (2 * (oddCount ℓ a : ℝ) - ℓ) ^ 2), w a * F ℓ a ≤
      ∑ a ∈ (range (2 ^ ℓ)).filter
        (fun a => ¬ T < (2 * (oddCount ℓ a : ℝ) - ℓ) ^ 2), (T - 2 * ℓ) * w a := by
    refine sum_le_sum fun a ha => ?_
    have h := (mem_filter.mp ha).2
    push_neg at h
    have h2 := mul_nonneg (hw a)
      (by linarith : (0 : ℝ) ≤ T - (2 * (oddCount ℓ a : ℝ) - ℓ) ^ 2)
    unfold F
    nlinarith [h2]
  rw [sum_add_distrib] at hbig
  linarith

end CollatzConjecture.ScoreSplit
