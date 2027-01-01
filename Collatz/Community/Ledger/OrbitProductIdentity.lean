import Mathlib

/-!
# Product identity along a periodic orbit

If `3 y + 1 = 2^(e y) f y` for all `y` and `f^[k] x = x`, then
`∏_(n<k) (3 x_n + 1) = 2^(∑_(n<k) e(x_n)) ∏_(n<k) x_n` with `x_n = f^[n] x`
(the integer form of `∏ (3 + 1/x_n) = 2^K` for a cycle).
-/

namespace CollatzConjecture.OrbitProductIdentity

open Finset

theorem prod_shift (f : ℕ → ℕ) {x k : ℕ} (hk : f^[k] x = x) :
    ∏ n ∈ range k, f (f^[n] x) = ∏ n ∈ range k, f^[n] x := by
  cases k with
  | zero => simp
  | succ k =>
    rw [prod_range_succ, prod_range_succ']
    have h : ∀ n, f (f^[n] x) = f^[n + 1] x := fun n => (Function.iterate_succ_apply' f n x).symm
    simp only [h]
    rw [hk]
    simp

theorem orbit_prod (f e : ℕ → ℕ) (hstep : ∀ y, 3 * y + 1 = 2 ^ (e y) * f y) {x k : ℕ}
    (hk : f^[k] x = x) :
    ∏ n ∈ range k, (3 * f^[n] x + 1) =
      2 ^ (∑ n ∈ range k, e (f^[n] x)) * ∏ n ∈ range k, f^[n] x := by
  calc ∏ n ∈ range k, (3 * f^[n] x + 1)
      = ∏ n ∈ range k, (2 ^ (e (f^[n] x)) * f (f^[n] x)) :=
        prod_congr rfl (fun n _ => hstep _)
    _ = (∏ n ∈ range k, 2 ^ (e (f^[n] x))) * ∏ n ∈ range k, f (f^[n] x) := prod_mul_distrib
    _ = 2 ^ (∑ n ∈ range k, e (f^[n] x)) * ∏ n ∈ range k, f^[n] x := by
        rw [prod_pow_eq_pow_sum, prod_shift f hk]

end CollatzConjecture.OrbitProductIdentity
