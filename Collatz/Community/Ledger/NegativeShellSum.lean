import Mathlib

/-!
# From shell counts to the reciprocal sum (n-44e78e9066)

`I`-inputs have the form `u = 3k+1`, `k ≥ 1`. If at most `D_t` of the `k`'s lie in each dyadic
shell `2^t ≤ k < 2^(t+1)`, then `∑ 1/(2u) ≤ ∑_t D_t/(6·2^t)`; with
`NegativeInverseDistortion.distortion_le_exp` this bounds `ln P`.
-/

namespace CollatzConjecture.NegativeShellSum


open Finset

theorem recip_sum_le {U : Finset ℕ} {T : ℕ} (D : ℕ → ℕ)
    (hU : ∀ k ∈ U, 1 ≤ k ∧ k < 2 ^ T)
    (hD : ∀ t < T, (U.filter fun k => Nat.log 2 k = t).card ≤ D t) :
    ∑ k ∈ U, (1 : ℝ) / (2 * (3 * k + 1)) ≤ ∑ t ∈ range T, (D t : ℝ) / (6 * 2 ^ t) := by
  rw [← sum_fiberwise_of_maps_to (g := fun k => Nat.log 2 k) (t := range T)]
  · refine sum_le_sum fun t ht => ?_
    have ht' := mem_range.1 ht
    calc ∑ k ∈ U.filter (fun k => Nat.log 2 k = t), (1 : ℝ) / (2 * (3 * k + 1))
        ≤ ∑ k ∈ U.filter (fun k => Nat.log 2 k = t), (1 : ℝ) / (6 * 2 ^ t) := by
          refine sum_le_sum fun k hk => ?_
          obtain ⟨hkU, hkt⟩ := mem_filter.1 hk
          have h1 := (hU k hkU).1
          have h2 : 2 ^ t ≤ k := hkt ▸ Nat.pow_log_le_self 2 (by omega)
          have h3 : ((2 : ℝ) ^ t) ≤ k := by exact_mod_cast h2
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith
      _ = ((U.filter fun k => Nat.log 2 k = t).card : ℝ) / (6 * 2 ^ t) := by
          rw [sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (D t : ℝ) / (6 * 2 ^ t) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast hD t ht'
  · intro k hk
    obtain ⟨h1, h2⟩ := hU k hk
    exact mem_range.2 (Nat.log_lt_of_lt_pow (by omega) h2)

end CollatzConjecture.NegativeShellSum
