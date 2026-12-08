import Mathlib

/-!
# A product bound from a finite successor constraint

The positive potential max K (f i)^2 makes the estimate invariant under any
finite permutation. The empty index type is included.
-/

namespace CollatzConjecture.SuccessorPacking

open scoped BigOperators

private theorem potential_step {x y K : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hK : 0 ≤ K) (hpair : K < x ^ 2 → x * y ≤ K) :
    max K (x ^ 2) * y ^ 2 ≤ K * max K (y ^ 2) := by
  by_cases h : x ^ 2 ≤ K
  · rw [max_eq_left h]
    exact mul_le_mul_of_nonneg_left (le_max_right K (y ^ 2)) hK
  · have hhigh : K < x ^ 2 := lt_of_not_ge h
    have hsq : x ^ 2 * y ^ 2 ≤ K ^ 2 := by
      have hp := (sq_le_sq₀ (mul_nonneg hx hy) hK).2 (hpair hhigh)
      simpa only [mul_pow] using hp
    rw [max_eq_right hhigh.le]
    calc
      x ^ 2 * y ^ 2 ≤ K ^ 2 := hsq
      _ = K * K := pow_two K
      _ ≤ K * max K (y ^ 2) :=
        mul_le_mul_of_nonneg_left (le_max_left K (y ^ 2)) hK

/-- A successor bound on the entries above the square threshold controls the
product over every finite permutation, including the empty permutation. -/
theorem prod_sq_le_pow_of_successor_bound {I : Type*} [Fintype I]
    (σ : I ≃ I) (f : I → ℝ) (hf : ∀ i, 0 < f i) (K : ℝ) (hK : 0 < K)
    (hpair : ∀ i, K < (f i) ^ 2 → f i * f (σ i) ≤ K) :
    (∏ i, f i) ^ 2 ≤ K ^ Fintype.card I := by
  classical
  let q : I → ℝ := fun i => max K ((f i) ^ 2)
  have hq (i : I) : 0 < q i :=
    lt_of_lt_of_le hK (le_max_left K ((f i) ^ 2))
  have hstep (i : I) : q i * (f (σ i)) ^ 2 ≤ K * q (σ i) := by
    exact potential_step (hf i).le (hf (σ i)).le hK.le (hpair i)
  have hp := Finset.prod_le_prod₀
    (fun i (_ : i ∈ (Finset.univ : Finset I)) =>
      mul_nonneg (hq i).le (sq_nonneg (f (σ i))))
    (fun i (_ : i ∈ (Finset.univ : Finset I)) => hstep i)
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at hp
  have hpermq : (∏ i, q (σ i)) = ∏ i, q i := σ.prod_comp q
  have hpermf : (∏ i, (f (σ i)) ^ 2) = (∏ i, f i) ^ 2 := by
    rw [σ.prod_comp (fun i => (f i) ^ 2), Finset.prod_pow]
  rw [hpermq, hpermf] at hp
  have hqprod : 0 < ∏ i, q i := Finset.prod_pos (fun i _ => hq i)
  apply (mul_le_mul_iff_right₀ hqprod).mp
  simpa only [mul_comm] using hp

#print axioms prod_sq_le_pow_of_successor_bound

end CollatzConjecture.SuccessorPacking
