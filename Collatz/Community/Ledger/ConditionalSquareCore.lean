import Mathlib

/-!
# Conditional square estimate transfer: abstract core

Part `lean-2fdf7dd7daad`.  Abstract square/cutoff core:
`b^2 * G < 3/100` transfers to any later cutoff where the factor
only decreases; large-index comparison `n ≤ 2B` bounds
`n^2 ≤ 4B^2`; six-trit count `3^6 = 729`, thirteen-trit
`3^13 = 1594323`.

Explicit remaining, not proved here: WalletInverseConditional
cover/period, source `n-1b97c9298b` instantiation, finite kernel
witness, physical-rank counting identification, toward
`noDivergentOrbit` / `noNontrivialCycle`.  Collatz is not proved.
-/

namespace ConditionalSquareCore

/-- Trit counts. -/
theorem trit_counts : 3 ^ 6 = 729 ∧ 3 ^ 13 = 1594323 := by norm_num

/-- Square estimate transfers to a smaller factor. -/
theorem square_transfer {b G G' : ℝ} (hb : 0 ≤ b)
    (hG : G' ≤ G) (h : b ^ 2 * G < 3 / 100) :
    b ^ 2 * G' < 3 / 100 := by
  have hsq : (0 : ℝ) ≤ b ^ 2 := sq_nonneg b
  calc b ^ 2 * G' ≤ b ^ 2 * G :=
        mul_le_mul_of_nonneg_left hG hsq
    _ < 3 / 100 := h

/-- Large-index comparison: `n ≤ 2B` gives `n^2 ≤ 4B^2`. -/
theorem large_index_square {n B : ℕ} (h : n ≤ 2 * B) :
    n ^ 2 ≤ 4 * B ^ 2 := by
  have h2 : n ^ 2 ≤ (2 * B) ^ 2 := Nat.pow_le_pow_left h 2
  calc n ^ 2 ≤ (2 * B) ^ 2 := h2
    _ = 4 * B ^ 2 := by ring

/-- Cutoff monotonicity: an estimate at every cutoff beyond `c₀`
with decreasing factor follows from the estimate at `c₀`. -/
theorem all_later_cutoffs {b : ℝ} {G : ℕ → ℝ} {c₀ : ℕ}
    (hb : 0 ≤ b) (hdec : ∀ c ≥ c₀, G c ≤ G c₀)
    (h : b ^ 2 * G c₀ < 3 / 100) (c : ℕ) (hc : c ≥ c₀) :
    b ^ 2 * G c < 3 / 100 :=
  square_transfer hb (hdec c hc) h

end ConditionalSquareCore
