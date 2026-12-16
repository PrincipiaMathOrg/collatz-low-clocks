import Mathlib.Tactic

namespace CollatzConjecture.CollisionConvexityBounds

theorem max_sq_le_sum {n : ℕ} (p : Fin n → ℚ) (hp : ∀ i, 0 ≤ p i) (i : Fin n) :
    p i ^ 2 ≤ ∑ j, p j ^ 2 :=
  Finset.single_le_sum (fun j _ => sq_nonneg (p j)) (Finset.mem_univ i)

theorem sum_sq_le_max_of_sum_one {n : ℕ} (p : Fin n → ℚ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (c : ℚ)
    (hc : ∀ i, p i ≤ c) : ∑ i, p i ^ 2 ≤ c := by
  have h : ∑ i, p i ^ 2 ≤ ∑ i, c * p i := by
    apply Finset.sum_le_sum
    intro i _
    have := mul_le_mul_of_nonneg_right (hc i) (hp i)
    simpa [sq, mul_comm] using this
  rwa [← Finset.mul_sum, hsum, mul_one] at h

theorem mixing_sq_le {n : ℕ} (p q : Fin n → ℚ) :
    ∑ i, ((p i + q i) / 2) ^ 2 ≤ (∑ i, p i ^ 2 + ∑ i, q i ^ 2) / 2 := by
  have h : ∀ i : Fin n, ((p i + q i) / 2) ^ 2 ≤ (p i ^ 2 + q i ^ 2) / 2 := by
    intro i; nlinarith [sq_nonneg (p i - q i)]
  calc ∑ i, ((p i + q i) / 2) ^ 2
      ≤ ∑ i, (p i ^ 2 + q i ^ 2) / 2 := Finset.sum_le_sum fun i _ => h i
    _ = (∑ i, p i ^ 2 + ∑ i, q i ^ 2) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]

end CollatzConjecture.CollisionConvexityBounds
