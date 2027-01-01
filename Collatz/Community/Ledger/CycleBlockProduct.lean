import Mathlib

/-!
# Product identity for closed block-affine words (n-c320e555a9)

If block minima `u_i > 0` satisfy `u_{i+1} = α_i u_i + ε_i` (`i < r`) with `u_r = u_0`, then
`∏ (1 + ε_i/(α_i u_i)) · ∏ α_i = 1`. With `α_i = 3^(k_i)/2^(s_i)` this is
`∏ (1 + T_i) = 2^s/3^k`, `s = ∑ s_i`, `k = ∑ k_i`.
-/

namespace CollatzConjecture.CycleBlockProduct


open Finset

theorem prod_one_add_mul_prod {r : ℕ} {u α ε : ℕ → ℚ} (hu : ∀ i ≤ r, u i ≠ 0)
    (hα : ∀ i < r, α i ≠ 0) (hstep : ∀ i < r, u (i + 1) = α i * u i + ε i) (hclose : u r = u 0) :
    (∏ i ∈ range r, (1 + ε i / (α i * u i))) * ∏ i ∈ range r, α i = 1 := by
  rw [← prod_mul_distrib]
  have h : ∀ i ∈ range r, (1 + ε i / (α i * u i)) * α i = u (i + 1) / u i := by
    intro i hi
    have hi' := mem_range.1 hi
    rw [hstep i hi']
    have := hu i hi'.le; have := hα i hi'
    field_simp
  have tele : ∀ n ≤ r, ∏ i ∈ range n, u (i + 1) / u i = u n / u 0 := by
    intro n hn
    induction n with
    | zero => simp [div_self (hu 0 (Nat.zero_le r))]
    | succ n ih =>
      rw [prod_range_succ, ih (by omega)]
      have := hu n (by omega); have := hu 0 (Nat.zero_le r)
      field_simp
  rw [prod_congr rfl h, tele r le_rfl, hclose, div_self (hu 0 (Nat.zero_le r))]

/-- The Collatz form: `α_i = 3^(k_i)/2^(s_i)` gives `∏ (1 + T_i) = 2^s/3^k`. -/
theorem prod_one_add_eq {r : ℕ} {u ε : ℕ → ℚ} {k s : ℕ → ℕ} (hu : ∀ i ≤ r, u i ≠ 0)
    (hstep : ∀ i < r, u (i + 1) = (3 ^ k i / 2 ^ s i) * u i + ε i) (hclose : u r = u 0) :
    ∏ i ∈ range r, (1 + ε i / ((3 ^ k i / 2 ^ s i) * u i)) =
      2 ^ (∑ i ∈ range r, s i) / 3 ^ (∑ i ∈ range r, k i) := by
  have h := prod_one_add_mul_prod (α := fun i => (3 : ℚ) ^ k i / 2 ^ s i) hu
    (fun i _ => by positivity) hstep hclose
  have hprod : ∏ i ∈ range r, ((3 : ℚ) ^ k i / 2 ^ s i) =
      3 ^ (∑ i ∈ range r, k i) / 2 ^ (∑ i ∈ range r, s i) := by
    rw [prod_div_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
  rw [hprod] at h
  rw [eq_div_iff (by positivity)]
  have h2 : (0 : ℚ) < 2 ^ (∑ i ∈ range r, s i) := by positivity
  calc _ = (∏ i ∈ range r, (1 + ε i / ((3 ^ k i / 2 ^ s i) * u i))) *
        ((3 : ℚ) ^ (∑ i ∈ range r, k i) / 2 ^ (∑ i ∈ range r, s i)) *
        2 ^ (∑ i ∈ range r, s i) := by rw [mul_assoc, div_mul_cancel₀ _ h2.ne']
    _ = _ := by rw [h, one_mul]

end CollatzConjecture.CycleBlockProduct
