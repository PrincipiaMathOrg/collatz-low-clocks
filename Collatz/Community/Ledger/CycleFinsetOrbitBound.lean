import Mathlib
import Collatz.Community.Ledger.OrbitSequencePeriodic
import Collatz.Community.Ledger.OrbitElementLower

/-!
# From the finite-set cycle setup to the orbit bounds

Setup used across the ledger: `A` a finite set of odd naturals, `f` maps `A` injectively into
`A`, `3x+1 = 2^(e x) f x` on `A`. Then each `x ∈ A` has a return time `k ≥ 1` with
`f^[k] x = x`, all counts along its orbit are `≥ 1`, and
`3^k x + 3^k ≤ 2^K x + 2^k` with `K = ∑_(j<k) e(x_j)`.
-/

namespace CollatzConjecture.CycleFinsetOrbitBound

open Finset

theorem orbit_mem {A : Finset ℕ} {f : ℕ → ℕ} (hmap : ∀ x ∈ A, f x ∈ A) {x : ℕ} (hx : x ∈ A) :
    ∀ n, f^[n] x ∈ A := by
  intro n
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact hmap _ ih

theorem count_pos {A : Finset ℕ} {f e : ℕ → ℕ} (hodd : ∀ x ∈ A, x % 2 = 1)
    (hmap : ∀ x ∈ A, f x ∈ A) (hstep : ∀ x ∈ A, 3 * x + 1 = 2 ^ (e x) * f x) {x : ℕ}
    (hx : x ∈ A) : 1 ≤ e x := by
  by_contra h
  push Not at h
  have h0 : e x = 0 := by omega
  have := hstep x hx
  rw [h0, pow_zero, one_mul] at this
  have h1 := hodd x hx
  have h2 := hodd (f x) (hmap x hx)
  omega

theorem bound {A : Finset ℕ} {f e : ℕ → ℕ} (hodd : ∀ x ∈ A, x % 2 = 1)
    (hmap : ∀ x ∈ A, f x ∈ A) (hinj : Set.InjOn f A)
    (hstep : ∀ y, 3 * y + 1 = 2 ^ (e y) * f y) {x : ℕ} (hx : x ∈ A) :
    ∃ k, 1 ≤ k ∧ f^[k] x = x ∧
      3 ^ k * x + 3 ^ k ≤ 2 ^ (∑ j ∈ range k, e (f^[j] x)) * x + 2 ^ k := by
  obtain ⟨k, hk1, hk⟩ := CollatzConjecture.OrbitSequencePeriodic.exists_return hmap hinj hx
  refine ⟨k, hk1, hk, ?_⟩
  apply CollatzConjecture.OrbitElementLower.lower f e hstep hk
  intro i
  exact count_pos hodd hmap (fun y _ => hstep y) (orbit_mem hmap hx i)

end CollatzConjecture.CycleFinsetOrbitBound
