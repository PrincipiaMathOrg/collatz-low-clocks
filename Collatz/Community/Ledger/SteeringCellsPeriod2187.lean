import Mathlib

/-!
# Coarse steering-cell period core: 729 lifts to 2187, cells t = 4, 5

Abstract period arithmetic for the `t ≤ 5` steering cells: a predicate
or price function with period `729 = 3^6` automatically has period
`2187 = 3^7 = 3 * 729`; the coarse cells `t ≡ 4` and `t ≡ 5 (mod 729)`
are disjoint, each meets every block of length `2187` in exactly the
three lifts `r, r + 729, r + 1458`, and a price-valid donor branch
hypothesis stated at period `729` transports to all lifts.

Explicitly NOT established: that the `t = 4, 5` cells are the densest
JointInterior cells, the actual donor-branch prices, or either open
step. Those identifications remain inputs for the Height-one callback
assembly.
-/

namespace CollatzConjecture.SteeringCellsPeriod2187

/-- `2187 = 3 * 729`, i.e. `3^7 = 3 * 3^6`. -/
theorem period_factor : 2187 = 3 * 729 ∧ 729 = 3 ^ 6 ∧ 2187 = 3 ^ 7 := by
  norm_num

/-- A `729`-periodic predicate is `2187`-periodic. -/
theorem periodic_lift {P : ℕ → Prop} (hP : ∀ t, P (t + 729) ↔ P t) (t : ℕ) :
    P (t + 2187) ↔ P t := by
  have h1 : t + 2187 = (t + 729 + 729) + 729 := by ring
  rw [h1, hP, hP, hP]

/-- A `729`-periodic price function is `2187`-periodic. -/
theorem price_lift {f : ℕ → ℤ} (hf : ∀ t, f (t + 729) = f t) (t : ℕ) :
    f (t + 2187) = f t := by
  have h1 : t + 2187 = (t + 729 + 729) + 729 := by ring
  rw [h1, hf, hf, hf]

/-- The coarse cells `t ≡ 4` and `t ≡ 5 (mod 729)` are disjoint. -/
theorem cells_disjoint {t : ℕ} (h4 : t % 729 = 4) (h5 : t % 729 = 5) :
    False := by omega

/-- Lifts of the `t = 4` cell into one `2187` block. -/
theorem cell4_lifts (k : ℕ) :
    (4 + 729 * k) % 729 = 4 ∧ (4 + 729 * k) % 2187 ∈
      ({4, 733, 1462} : Finset ℕ) := by
  constructor
  · omega
  · have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases this with h | h | h <;> simp <;> omega

/-- Lifts of the `t = 5` cell into one `2187` block. -/
theorem cell5_lifts (k : ℕ) :
    (5 + 729 * k) % 729 = 5 ∧ (5 + 729 * k) % 2187 ∈
      ({5, 734, 1463} : Finset ℕ) := by
  constructor
  · omega
  · have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases this with h | h | h <;> simp <;> omega

/-- Conversely every member of the `2187` lift set of cell 4 reduces to
cell 4 mod `729`, and likewise for cell 5. -/
theorem lift_reduce {r : ℕ} (hr : r ∈ ({4, 733, 1462} : Finset ℕ)) :
    r % 729 = 4 := by
  fin_cases hr <;> norm_num

theorem lift_reduce5 {r : ℕ} (hr : r ∈ ({5, 734, 1463} : Finset ℕ)) :
    r % 729 = 5 := by
  fin_cases hr <;> norm_num

/-- Price-valid donor transport: if a donor branch is price-valid on
the base cells `t = 4, 5` and validity is `729`-periodic, it is valid
on every lift `4 + 729k` and `5 + 729k`. -/
theorem donor_transport {P : ℕ → Prop} (hP : ∀ t, P (t + 729) ↔ P t)
    (h4 : P 4) (h5 : P 5) (k : ℕ) : P (4 + 729 * k) ∧ P (5 + 729 * k) := by
  induction k with
  | zero => exact ⟨by simpa using h4, by simpa using h5⟩
  | succ k ih =>
      constructor
      · have e : 4 + 729 * (k + 1) = (4 + 729 * k) + 729 := by ring
        rw [e]; exact (hP _).mpr ih.1
      · have e : 5 + 729 * (k + 1) = (5 + 729 * k) + 729 := by ring
        rw [e]; exact (hP _).mpr ih.2

/-- The two coarse cells together occupy `6` of the `2187` residues in
each coarse block (three lifts each, all distinct). -/
theorem coarse_density :
    ({4, 733, 1462, 5, 734, 1463} : Finset ℕ).card = 6 := by decide

end CollatzConjecture.SteeringCellsPeriod2187
