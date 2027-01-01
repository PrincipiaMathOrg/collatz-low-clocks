import Mathlib

/-!
Closed forms for the new word4 families.

Source part `lean-b41cef74dfca` (run55 paper algebra).
Peel recurrence `b_i = 2^(g_i) * b_(i-1) - 3^(i-1)`,
`1 ≤ i ≤ 4`, integers, `b 0` odd.

1. `g = (1,2,5,4)`: `b = (b0, 2b0-1, 8b0-7, 256b0-233,
   4096b0-3755)`, odd positive for every odd `b0 ≥ 1`
   (census value `b0 = 1`: `b4 = 341`).
2. `g = (2,1,5,1)`: `b = (b0, 4b0-1, 8b0-5, 256b0-169,
   512b0-365)`, odd positive for every odd `b0 ≥ 1`
   (census value `b0 = 17`: `b4 = 8339`).
3. `g = (1,1,4,1)`: `b = (b0, 2b0-1, 4b0-5, 64b0-89,
   128b0-205)`, odd positive iff odd `b0 ≥ 3`
   (census value `b0 = 3`: `b4 = 179`); the `b0 = 1` slot
   is excluded (`b2 = -1`).

Exclusion content: families 1 and 2 algebraically allow
every odd `b0 ≥ 1` slot, so census word/`b0` pairing cannot
be forced by word4 algebra alone — it is dynamical; family 3
excludes exactly the `b0 = 1` slot.  Census pairings /
absences (support 43 through 45580, `g1 = 6` absent,
determinism 26/43) are NOT claimed.  The u1 classification
bridge and both open Collatz steps remain unproved.
-/

namespace CollatzConjecture.Word4ClosedForms

/-- Oddness of an affine form in an odd `b0`. -/
theorem odd_affine {b0 a c : ℤ} (hb0 : Odd b0) (ha : Even a)
    (hc : Odd c) : Odd (a * b0 - c) := by
  obtain ⟨t, ht⟩ := hb0
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hc
  exact ⟨u * (2 * t + 1) - v - 1, by rw [ht, hu, hv]; ring⟩

/-- Family 1: `g = (1,2,5,4)`. -/
theorem family1254 {b0 b1 b2 b3 b4 : ℤ} (hb0 : Odd b0) (h1 : 1 ≤ b0)
    (e1 : b1 = 2 ^ 1 * b0 - 3 ^ 0) (e2 : b2 = 2 ^ 2 * b1 - 3 ^ 1)
    (e3 : b3 = 2 ^ 5 * b2 - 3 ^ 2) (e4 : b4 = 2 ^ 4 * b3 - 3 ^ 3) :
    b1 = 2 * b0 - 1 ∧ b2 = 8 * b0 - 7 ∧ b3 = 256 * b0 - 233 ∧
    b4 = 4096 * b0 - 3755 ∧
    Odd b1 ∧ Odd b2 ∧ Odd b3 ∧ Odd b4 ∧
    0 < b1 ∧ 0 < b2 ∧ 0 < b3 ∧ 0 < b4 := by
  have f1 : b1 = 2 * b0 - 1 := by rw [e1]; ring
  have f2 : b2 = 8 * b0 - 7 := by rw [e2, f1]; ring
  have f3 : b3 = 256 * b0 - 233 := by rw [e3, f2]; ring
  have f4 : b4 = 4096 * b0 - 3755 := by rw [e4, f3]; ring
  refine ⟨f1, f2, f3, f4, ?_, ?_, ?_, ?_, by linarith, by linarith,
    by linarith, by linarith⟩
  · rw [f1]; exact odd_affine hb0 (by decide) (by decide)
  · rw [f2]; exact odd_affine hb0 (by decide) (by decide)
  · rw [f3]; exact odd_affine hb0 (by decide) (by decide)
  · rw [f4]; exact odd_affine hb0 (by decide) (by decide)

/-- Family 2: `g = (2,1,5,1)`. -/
theorem family2151 {b0 b1 b2 b3 b4 : ℤ} (hb0 : Odd b0) (h1 : 1 ≤ b0)
    (e1 : b1 = 2 ^ 2 * b0 - 3 ^ 0) (e2 : b2 = 2 ^ 1 * b1 - 3 ^ 1)
    (e3 : b3 = 2 ^ 5 * b2 - 3 ^ 2) (e4 : b4 = 2 ^ 1 * b3 - 3 ^ 3) :
    b1 = 4 * b0 - 1 ∧ b2 = 8 * b0 - 5 ∧ b3 = 256 * b0 - 169 ∧
    b4 = 512 * b0 - 365 ∧
    Odd b1 ∧ Odd b2 ∧ Odd b3 ∧ Odd b4 ∧
    0 < b1 ∧ 0 < b2 ∧ 0 < b3 ∧ 0 < b4 := by
  have f1 : b1 = 4 * b0 - 1 := by rw [e1]; ring
  have f2 : b2 = 8 * b0 - 5 := by rw [e2, f1]; ring
  have f3 : b3 = 256 * b0 - 169 := by rw [e3, f2]; ring
  have f4 : b4 = 512 * b0 - 365 := by rw [e4, f3]; ring
  refine ⟨f1, f2, f3, f4, ?_, ?_, ?_, ?_, by linarith, by linarith,
    by linarith, by linarith⟩
  · rw [f1]; exact odd_affine hb0 (by decide) (by decide)
  · rw [f2]; exact odd_affine hb0 (by decide) (by decide)
  · rw [f3]; exact odd_affine hb0 (by decide) (by decide)
  · rw [f4]; exact odd_affine hb0 (by decide) (by decide)

/-- Family 3: `g = (1,1,4,1)`, odd positive iff `b0 ≥ 3`. -/
theorem family1141 {b0 b1 b2 b3 b4 : ℤ} (hb0 : Odd b0) (h1 : 1 ≤ b0)
    (e1 : b1 = 2 ^ 1 * b0 - 3 ^ 0) (e2 : b2 = 2 ^ 1 * b1 - 3 ^ 1)
    (e3 : b3 = 2 ^ 4 * b2 - 3 ^ 2) (e4 : b4 = 2 ^ 1 * b3 - 3 ^ 3) :
    b1 = 2 * b0 - 1 ∧ b2 = 4 * b0 - 5 ∧ b3 = 64 * b0 - 89 ∧
    b4 = 128 * b0 - 205 ∧
    Odd b1 ∧ Odd b2 ∧ Odd b3 ∧ Odd b4 ∧
    ((0 < b1 ∧ 0 < b2 ∧ 0 < b3 ∧ 0 < b4) ↔ 3 ≤ b0) := by
  have f1 : b1 = 2 * b0 - 1 := by rw [e1]; ring
  have f2 : b2 = 4 * b0 - 5 := by rw [e2, f1]; ring
  have f3 : b3 = 64 * b0 - 89 := by rw [e3, f2]; ring
  have f4 : b4 = 128 * b0 - 205 := by rw [e4, f3]; ring
  refine ⟨f1, f2, f3, f4, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f1]; exact odd_affine hb0 (by decide) (by decide)
  · rw [f2]; exact odd_affine hb0 (by decide) (by decide)
  · rw [f3]; exact odd_affine hb0 (by decide) (by decide)
  · rw [f4]; exact odd_affine hb0 (by decide) (by decide)
  · constructor
    · intro h
      obtain ⟨t, ht⟩ := hb0
      omega
    · intro h
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Census spot values (exact arithmetic only). -/
theorem census_values :
    4096 * 1 - 3755 = 341 ∧ 512 * 17 - 365 = 8339 ∧
    128 * 3 - 205 = 179 ∧ 4 * 1 - 5 = -1 := by norm_num

end CollatzConjecture.Word4ClosedForms
