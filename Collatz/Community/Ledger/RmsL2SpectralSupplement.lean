import Mathlib
import Collatz.Community.Ledger.RmsL2FiniteCore

/-!
Supplement to the landed `RmsL2FiniteCore.lean` (residues,
Perron eigenvector, `α = 0.9` row sums `≤ 879/1000`, abstract
contraction induction) for part `lean-cdcb7906ba0c`.

This file adds the two remaining finite links that do not need
the adjacency matrix itself:

1. Spectral identification conditional on the characteristic
   polynomial: every real root of `x^5 (x-1) (x^2-5x+3)` has
   `|x| ≤ λ = (5+√13)/2`, with equality only at `x = λ`
   (the other roots are `0`, `1`, and `(5-√13)/2 ∈ (0,1)`).
   Hence, given the charpoly as an explicit hypothesis, `λ`
   is the spectral radius.
2. RMS bound interface: a sequence contracting by `879/1000`
   with initial value `≤ 124/100` satisfies
   `V k ≤ (124/100) * (9/10)^k`, using `879/1000 ≤ 9/10`.

Honest scope: the adjacency charpoly itself, the RMS recursion
identity at actual finite-`k` path weights, sup flattening for
`m ≤ 6k`, and the payment interface remain explicit external
inputs.  Sharp `α = 0.8743` and resonance values are not asserted.
-/

namespace CollatzConjecture.RmsL2SpectralSupplement

open RmsL2FiniteCore

/-- Every real root of `x^5 (x-1) (x^2-5x+3)` is at most `λ`
in absolute value, with equality only at `λ`. -/
theorem charpoly_root_le_lam {x : ℝ}
    (hx : x ^ 5 * (x - 1) * (x ^ 2 - 5 * x + 3) = 0) :
    |x| ≤ lam ∧ (|x| = lam → x = lam) := by
  have hlam := lam_bounds
  have hs := s13_bounds
  have hother : (0 : ℝ) < (5 - s13) / 2 ∧ (5 - s13) / 2 < 1 := by
    constructor <;> linarith [hs.1, hs.2]
  rcases mul_eq_zero.mp hx with h | h
  · rcases mul_eq_zero.mp h with h | h
    · have hx0 : x = 0 := by
        exact pow_eq_zero_iff (by norm_num : (5 : ℕ) ≠ 0) |>.mp h
      subst hx0
      exact ⟨by simp only [abs_zero]; linarith [hlam.1],
        fun hEq => by simp at hEq; linarith⟩
    · have hx1 : x = 1 := by linarith [sub_eq_zero.mp h]
      subst hx1
      exact ⟨by rw [abs_one]; linarith,
        fun hEq => by rw [abs_one] at hEq; linarith⟩
  · -- Quadratic factor: roots are λ and (5-√13)/2.
    have hfact : (x - lam) * (x - (5 - s13) / 2) = 0 := by
      have e : (x - lam) * (x - (5 - s13) / 2) = x ^ 2 - 5 * x + 3 := by
        rw [lam]; ring_nf; rw [s13_sq]; ring
      rw [e]; exact h
    rcases mul_eq_zero.mp hfact with h | h
    · have : x = lam := by linarith [sub_eq_zero.mp h]
      subst this
      exact ⟨by rw [abs_of_pos (by linarith [hlam.1] : (0:ℝ) < lam)], fun _ => rfl⟩
    · have : x = (5 - s13) / 2 := by linarith [sub_eq_zero.mp h]
      subst this
      exact ⟨by rw [abs_of_pos hother.1]; linarith [hother.2, hlam.1],
        fun hEq => by rw [abs_of_pos hother.1] at hEq; linarith⟩

/-- RMS bound interface from the landed contraction induction:
initial value `≤ 124/100` gives `V k ≤ (124/100) * (9/10)^k`. -/
theorem rms_bound_interface (V : ℕ → ℝ)
    (hV : ∀ k, V (k + 1) ≤ (879 / 1000) * V k)
    (h0 : V 0 ≤ 124 / 100) (h0nn : 0 ≤ V 0) :
    ∀ k, V k ≤ (124 / 100) * (9 / 10) ^ k := by
  intro k
  have hcon := contraction_iter V hV k
  have hpow : (879 / 1000 : ℝ) ^ k ≤ (9 / 10) ^ k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) k
  calc V k ≤ (879 / 1000) ^ k * V 0 := hcon
    _ ≤ (9 / 10) ^ k * (124 / 100) :=
        mul_le_mul hpow h0 h0nn (by positivity)
    _ = (124 / 100) * (9 / 10) ^ k := by ring

end CollatzConjecture.RmsL2SpectralSupplement
