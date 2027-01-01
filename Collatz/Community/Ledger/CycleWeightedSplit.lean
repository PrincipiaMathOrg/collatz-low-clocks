import Mathlib
import Collatz.Community.Ledger.CycleWeightedSum

/-!
# Ascent images are paid by descents

From `CycleWeightedSum.weighted` (`Σ (2^e - 3) f(x) = K`) and `e ≥ 1` on odd states:
`Σ_{e=1} f(x) + K = Σ_{e≥2} (2^e - 3) f(x)`. In particular the images of the ascents sum to
less than the weighted images of the descents.
-/

namespace CollatzConjecture.CycleWeightedSplit

open Finset

theorem split {A : Finset ℕ} {f e : ℕ → ℕ} (hA : ∀ x ∈ A, f x ∈ A)
    (injA : Set.InjOn f A) (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x)
    (hodd : ∀ x ∈ A, x % 2 = 1) :
    ∑ x ∈ A.filter (fun x => e x = 1), (f x : ℤ) + A.card =
      ∑ x ∈ A.filter (fun x => 2 ≤ e x), ((2 : ℤ) ^ e x - 3) * (f x : ℤ) := by
  have hw := CycleWeightedSum.weighted hA injA he
  rw [← sum_filter_add_sum_filter_not A (fun x => e x = 1)] at hw
  have h1 : ∑ x ∈ A.filter (fun x => e x = 1), ((2 : ℤ) ^ e x - 3) * (f x : ℤ) =
      -∑ x ∈ A.filter (fun x => e x = 1), (f x : ℤ) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro x hx
    rw [(mem_filter.1 hx).2]; ring
  have h2 : A.filter (fun x => ¬ e x = 1) = A.filter (fun x => 2 ≤ e x) := by
    apply filter_congr
    intro x hx
    have hex := he x hx
    have := hodd x hx
    have := hodd (f x) (hA x hx)
    have h0 : e x ≠ 0 := by
      intro h0; rw [h0] at hex; simp at hex; omega
    omega
  rw [h1, h2] at hw
  linarith

end CollatzConjecture.CycleWeightedSplit
