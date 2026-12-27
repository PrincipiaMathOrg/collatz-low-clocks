import Mathlib
import Collatz.Community.Ledger.NinefoldSlope

/-!
# Cycles with different reduced periods cannot share a ninefold interval

Corollary of `NinefoldSlope.slope_eq` (Rossi, part 34 §1, n-bbcd8f9aa0): if `gcd(K_A, S_A) = 1`
and `gcd(K_B, S_B) = 1`, then two cycles whose odd states all lie in one `[a, 9a]` have the same
pair `(K, S)`. Equivalently, distinct reduced pairs force `max > 9 · min` on the union.
-/

namespace CollatzConjecture.NinefoldPeriod

open Finset

theorem pair_eq_of_coprime {KA SA KB SB : ℕ} (hA : Nat.Coprime SA KA) (hB : Nat.Coprime SB KB)
    (h : SA * KB = SB * KA) : KA = KB ∧ SA = SB := by
  have h1 : KA ∣ KB := by
    have : KA ∣ SA * KB := ⟨SB, by rw [h, mul_comm]⟩
    exact (Nat.Coprime.symm hA).dvd_of_dvd_mul_left this
  have h2 : KB ∣ KA := by
    have : KB ∣ SB * KA := ⟨SA, by rw [← h, mul_comm]⟩
    exact (Nat.Coprime.symm hB).dvd_of_dvd_mul_left this
  have hK := Nat.dvd_antisymm h1 h2
  refine ⟨hK, ?_⟩
  subst hK
  rcases Nat.eq_zero_or_pos KA with h0 | h0
  · subst h0
    simp at hA hB
    rw [hA, hB]
  · exact Nat.eq_of_mul_eq_mul_right h0 h

/-- **Same reduced pair on a common ninefold interval.** -/
theorem same_pair {A B : Finset ℕ} {a : ℕ} {f e : ℕ → ℕ}
    (hO : ∀ z ∈ A ∪ B, z % 2 = 1 ∧ a ≤ z ∧ z ≤ 9 * a)
    (hA : ∀ x ∈ A, f x ∈ A) (hB : ∀ y ∈ B, f y ∈ B)
    (he : ∀ z ∈ A ∪ B, 3 * z + 1 = 2 ^ e z * f z)
    (hinj : ∀ z ∈ A ∪ B, ∀ w ∈ A ∪ B, f z = f w → z = w)
    (hcA : Nat.Coprime (∑ x ∈ A, e x) A.card) (hcB : Nat.Coprime (∑ y ∈ B, e y) B.card) :
    A.card = B.card ∧ ∑ x ∈ A, e x = ∑ y ∈ B, e y :=
  pair_eq_of_coprime hcA hcB (NinefoldSlope.slope_eq hO hA hB he hinj)

end CollatzConjecture.NinefoldPeriod
