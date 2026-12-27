import Mathlib
import Collatz.Community.Ledger.NinefoldPeriod

/-!
# Separation of cycles with different reduced periods

Rossi, part 34 §3 (n-bbcd8f9aa0): if cycle `A` lies in `[m, 9m]`, cycle `B` lies above `m`, and
their reduced pairs differ, then some odd state of `B` exceeds `9m`. So for cycles whose peak is at most
`ρ` times their minimum, minima of different periods grow at least by the factor `9/ρ`.
-/

namespace CollatzConjecture.NinefoldSeparation

open Finset

theorem exists_above {A B : Finset ℕ} {m : ℕ} {f e : ℕ → ℕ}
    (hAo : ∀ x ∈ A, x % 2 = 1 ∧ m ≤ x ∧ x ≤ 9 * m)
    (hBo : ∀ y ∈ B, y % 2 = 1 ∧ m ≤ y)
    (hA : ∀ x ∈ A, f x ∈ A) (hB : ∀ y ∈ B, f y ∈ B)
    (he : ∀ z ∈ A ∪ B, 3 * z + 1 = 2 ^ e z * f z)
    (hinj : ∀ z ∈ A ∪ B, ∀ w ∈ A ∪ B, f z = f w → z = w)
    (hcA : Nat.Coprime (∑ x ∈ A, e x) A.card) (hcB : Nat.Coprime (∑ y ∈ B, e y) B.card)
    (hne : A.card ≠ B.card ∨ ∑ x ∈ A, e x ≠ ∑ y ∈ B, e y) :
    ∃ y ∈ B, 9 * m < y := by
  by_contra hcon
  push Not at hcon
  have hO : ∀ z ∈ A ∪ B, z % 2 = 1 ∧ m ≤ z ∧ z ≤ 9 * m := by
    intro z hz
    rcases mem_union.1 hz with h | h
    · exact hAo z h
    · exact ⟨(hBo z h).1, (hBo z h).2, hcon z h⟩
  have := NinefoldPeriod.same_pair hO hA hB he hinj hcA hcB
  rcases hne with h | h
  · exact h this.1
  · exact h this.2

/-- **Geometric growth of minima.** If every odd state `y` of `B` has `ρd y ≤ ρn mB`
(peak at most `ρn/ρd` times `mB`), then `9 ρd m < ρn mB`. -/
theorem min_growth {A B : Finset ℕ} {m mB ρn ρd : ℕ} {f e : ℕ → ℕ} (hd : 0 < ρd)
    (hAo : ∀ x ∈ A, x % 2 = 1 ∧ m ≤ x ∧ x ≤ 9 * m)
    (hBo : ∀ y ∈ B, y % 2 = 1 ∧ m ≤ y)
    (hBρ : ∀ y ∈ B, ρd * y ≤ ρn * mB)
    (hA : ∀ x ∈ A, f x ∈ A) (hB : ∀ y ∈ B, f y ∈ B)
    (he : ∀ z ∈ A ∪ B, 3 * z + 1 = 2 ^ e z * f z)
    (hinj : ∀ z ∈ A ∪ B, ∀ w ∈ A ∪ B, f z = f w → z = w)
    (hcA : Nat.Coprime (∑ x ∈ A, e x) A.card) (hcB : Nat.Coprime (∑ y ∈ B, e y) B.card)
    (hne : A.card ≠ B.card ∨ ∑ x ∈ A, e x ≠ ∑ y ∈ B, e y) :
    9 * ρd * m < ρn * mB := by
  obtain ⟨y, hy, hy9⟩ := exists_above hAo hBo hA hB he hinj hcA hcB hne
  calc 9 * ρd * m = ρd * (9 * m) := by ring
    _ < ρd * y := Nat.mul_lt_mul_of_pos_left hy9 hd
    _ ≤ ρn * mB := hBρ y hy

end CollatzConjecture.NinefoldSeparation
