import Mathlib

/-!
Fractional-word cash equivalence, `j > 26f` constants.
Source part `lean-f5cb3ce6885d`, beta from note
`n-779ec5f62b`: `beta 5 = 0`, `beta 7 = 1`, `beta 10 = 2`
(the exact optimal integer suffix bonus `J ≤ 2h + beta M`).
Normalized fractional word length `tau`, `f` D-letters,
`j = tau - f` I-letters, end `M ∈ {5,7,10}`.
Cash margin-20 test `27f < tau + 6 + 9 * beta M` is
equivalent to `j > 26f - 6` (M=5), `j > 26f - 15` (M=7),
`j > 26f - 24` (M=10), stated over ℤ to keep the exact
constants without truncated subtraction.
The `f ≥ 14` exclusion is stated only as an explicit open
hypothesis (`FGe14Exclusion`), NOT proved here.
Exclusion content: a uniform bound `j ≤ 26f - 24` would
close the low-clock cash window for all three ends;
conversely cash requires the strict lower bounds above.
Sparse membership, profile contacts, tariff comparison and
both open Collatz steps remain unproved.
-/

namespace CollatzConjecture.FractionalWordCashEquiv

/-- Bonus beta from n-779ec5f62b. -/
def beta : ℕ → ℕ
  | 5 => 0
  | 7 => 1
  | 10 => 2
  | _ => 0

theorem beta_values : beta 5 = 0 ∧ beta 7 = 1 ∧ beta 10 = 2 :=
  ⟨rfl, rfl, rfl⟩

/-- Open hypothesis, not a theorem: no cash receiver with
fractional D-count `f ≥ 14` in the low-clock regime. -/
def FGe14Exclusion : Prop :=
  ∀ tau f M : ℕ, (M = 5 ∨ M = 7 ∨ M = 10) → 14 ≤ f →
    ¬ (27 * f < tau + 6 + 9 * beta M)

theorem cash_iff_j (tau f j M : ℕ) (hj : j + f = tau) :
    (27 * f < tau + 6 + 9 * beta M) ↔
      (26 * (f : ℤ) - 6 - 9 * beta M < j) := by
  constructor <;> intro h <;> omega

theorem cash_iff_m5 (tau f j : ℕ) (hj : j + f = tau) :
    (27 * f < tau + 6 + 9 * beta 5) ↔
      (26 * (f : ℤ) - 6 < j) := by
  have hb : beta 5 = 0 := rfl
  omega

theorem cash_iff_m7 (tau f j : ℕ) (hj : j + f = tau) :
    (27 * f < tau + 6 + 9 * beta 7) ↔
      (26 * (f : ℤ) - 15 < j) := by
  have hb : beta 7 = 1 := rfl
  omega

theorem cash_iff_m10 (tau f j : ℕ) (hj : j + f = tau) :
    (27 * f < tau + 6 + 9 * beta 10) ↔
      (26 * (f : ℤ) - 24 < j) := by
  have hb : beta 10 = 2 := rfl
  omega

/-- Uniform bound closing all three ends at once. -/
theorem no_cash_of_uniform_bound (tau f j M : ℕ)
    (hj : j + f = tau) (hM : M = 5 ∨ M = 7 ∨ M = 10)
    (hbound : (j : ℤ) ≤ 26 * f - 24) :
    ¬ (27 * f < tau + 6 + 9 * beta M) := by
  intro hcash
  have h := (cash_iff_j tau f j M hj).mp hcash
  rcases hM with rfl | rfl | rfl <;> simp [beta] at h <;> omega

/-- Cash at any end forces the weakest (M=10) lower bound. -/
theorem cash_forces_j_gt (tau f j M : ℕ)
    (hj : j + f = tau) (hM : M = 5 ∨ M = 7 ∨ M = 10)
    (hcash : 27 * f < tau + 6 + 9 * beta M) :
    26 * (f : ℤ) - 24 < j := by
  have h := (cash_iff_j tau f j M hj).mp hcash
  rcases hM with rfl | rfl | rfl <;> simp [beta] at h <;> omega

end CollatzConjecture.FractionalWordCashEquiv
