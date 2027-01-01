import Mathlib.Tactic

/-!
# Delay mean bound from geometric tail

If tail terms satisfy `p L ≤ q^L` with `0 ≤ q ≤ 0.966`
(`q = exp (-D)`, `D = 0.034688...`, gives `q ≈ 0.96591`),
then `∑ L in range N, p L ≤ 1 / (1 - q) ≤ 29.42`:
bounded mean merger delay.
-/

namespace CollatzConjecture.DelayMeanBound

open Finset

theorem mean_bound {p : ℕ → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 0.966)
    (hp : ∀ L, p L ≤ q ^ L) (N : ℕ) :
    (∑ L ∈ Finset.range N, p L) ≤ 29.42 := by
  have hsum : (∑ L ∈ Finset.range N, p L) ≤
      ∑ L ∈ Finset.range N, q ^ L :=
    Finset.sum_le_sum fun L _ => hp L
  have hgeom : (∑ L ∈ Finset.range N, q ^ L) ≤ 1 / (1 - q) := by
    rw [geom_sum_eq (by linarith : q ≠ 1)]
    have h1 : (0 : ℝ) < 1 - q := by linarith
    have heq : (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) := by
      rw [show q - 1 = -(1 - q) by ring, div_neg, ← neg_div, neg_sub]
    rw [heq]
    have hpow : (0 : ℝ) ≤ q ^ N := pow_nonneg hq0 N
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1)
  have hbound : 1 / (1 - q) ≤ 29.42 := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < 1 - q)]
    linarith
  exact le_trans hsum (le_trans hgeom hbound)

#print axioms mean_bound

end CollatzConjecture.DelayMeanBound
