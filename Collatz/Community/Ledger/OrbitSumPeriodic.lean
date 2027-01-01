import Mathlib

/-!
# Sums along a periodic orbit

If `f^[k] x = x` then `∑_(n < k q) g (f^[n] x) = q ∑_(n < k) g (f^[n] x)`, and any window of
length `k` has the same sum: `∑_(n < k) g (f^[i + n] x) = ∑_(n < k) g (f^[n] x)`.
-/

namespace CollatzConjecture.OrbitSumPeriodic

open Finset

theorem sum_mul {α : Type*} (f : α → α) (g : α → ℤ) {x : α} {k : ℕ} (hk : f^[k] x = x)
    (q : ℕ) : ∑ n ∈ range (k * q), g (f^[n] x) = q * ∑ n ∈ range k, g (f^[n] x) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [mul_add, mul_one, sum_range_add, ih]
    have : ∀ n, g (f^[k * q + n] x) = g (f^[n] x) := by
      intro n
      have h1 : f^[k * q] x = x := Function.iterate_mul f k q ▸ Function.iterate_fixed hk q
      rw [add_comm, Function.iterate_add_apply, h1]
    simp only [this]
    push_cast; ring

theorem window_seq {u : ℕ → ℤ} {k : ℕ} (hp : ∀ n, u (n + k) = u n) :
    ∀ i, ∑ n ∈ range k, u (i + n) = ∑ n ∈ range k, u n := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← ih]
    cases k with
    | zero => simp
    | succ k =>
      have h1 : ∑ n ∈ range (k + 1), u (i + 1 + n) =
          ∑ n ∈ range k, u (i + (n + 1)) + u (i + 1 + k) := by
        rw [sum_range_succ]; congr 1; apply sum_congr rfl; intro n _; congr 1; ring
      have h2 : ∑ n ∈ range (k + 1), u (i + n) =
          ∑ n ∈ range k, u (i + (n + 1)) + u (i + 0) := by
        rw [sum_range_succ']
      rw [h1, h2, show i + 1 + k = i + (k + 1) by ring, hp, add_zero]

theorem window {α : Type*} (f : α → α) (g : α → ℤ) {x : α} {k : ℕ} (hk : f^[k] x = x) :
    ∀ i, ∑ n ∈ range k, g (f^[i + n] x) = ∑ n ∈ range k, g (f^[n] x) :=
  window_seq (u := fun n => g (f^[n] x)) (fun n => by
    simp only [Function.iterate_add_apply, hk])

end CollatzConjecture.OrbitSumPeriodic
