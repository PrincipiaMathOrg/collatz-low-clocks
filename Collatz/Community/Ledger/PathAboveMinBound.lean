import Mathlib

/-!
# Halvings along a path that stays above `m`

If `2^(e i) x (i+1) = 3 x i + 1` and `m ≤ x i` for `i < j`, then
`2^(A_j) x_j m^j ≤ (3m+1)^j x_0` with `A_j = Σ_{i<j} e i` (each step multiplies by
`(3 + 1/x_i)/2^{e_i} ≤ (3 + 1/m)/2^{e_i}`). Starting at the minimum `x_0 = m` of a cycle
(so also `x_j ≥ m`): `2^(A_j) m^j ≤ (3m+1)^j`, i.e. the halvings of any initial segment are at
most `j log₂(3 + 1/m)` (used in Rossi n-5f80078fa9 §3, "`e_j < 2 + .6 j` from `x_{j+1} ≥ m`").
-/

namespace CollatzConjecture.PathAboveMinBound

open Finset

theorem path_bound {x e : ℕ → ℕ} {m j : ℕ}
    (h : ∀ i < j, 2 ^ e i * x (i + 1) = 3 * x i + 1) (hm : ∀ i < j, m ≤ x i) :
    2 ^ (∑ i ∈ range j, e i) * x j * m ^ j ≤ (3 * m + 1) ^ j * x 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := ih (fun i hi => h i (by omega)) (fun i hi => hm i (by omega))
    have h2 := h j (by omega)
    have h3 := hm j (by omega)
    have hstep : (3 * x j + 1) * m ≤ (3 * m + 1) * x j := by nlinarith
    rw [sum_range_succ, pow_add, pow_succ, pow_succ]
    calc 2 ^ (∑ i ∈ range j, e i) * 2 ^ e j * x (j + 1) * (m ^ j * m)
        = 2 ^ (∑ i ∈ range j, e i) * m ^ j * ((2 ^ e j * x (j + 1)) * m) := by ring
      _ = 2 ^ (∑ i ∈ range j, e i) * m ^ j * ((3 * x j + 1) * m) := by rw [h2]
      _ ≤ 2 ^ (∑ i ∈ range j, e i) * m ^ j * ((3 * m + 1) * x j) :=
          Nat.mul_le_mul_left _ hstep
      _ = (3 * m + 1) * (2 ^ (∑ i ∈ range j, e i) * x j * m ^ j) := by ring
      _ ≤ (3 * m + 1) * ((3 * m + 1) ^ j * x 0) := Nat.mul_le_mul_left _ h1
      _ = (3 * m + 1) ^ j * (3 * m + 1) * x 0 := by ring

/-- From the minimum: `2^(A_j) m^j ≤ (3m+1)^j`. -/
theorem from_min {x e : ℕ → ℕ} {m j : ℕ} (hm0 : 0 < m)
    (h : ∀ i < j, 2 ^ e i * x (i + 1) = 3 * x i + 1) (hm : ∀ i ≤ j, m ≤ x i)
    (hx0 : x 0 = m) :
    2 ^ (∑ i ∈ range j, e i) * m ^ j ≤ (3 * m + 1) ^ j := by
  have hp := path_bound h (fun i hi => hm i hi.le)
  rw [hx0] at hp
  have hxj := hm j le_rfl
  have : 2 ^ (∑ i ∈ range j, e i) * m ^ j * m ≤ (3 * m + 1) ^ j * m := by
    calc 2 ^ (∑ i ∈ range j, e i) * m ^ j * m = 2 ^ (∑ i ∈ range j, e i) * m * m ^ j := by ring
      _ ≤ 2 ^ (∑ i ∈ range j, e i) * x j * m ^ j := by
          apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_left _ hxj
      _ ≤ (3 * m + 1) ^ j * m := hp
  exact Nat.le_of_mul_le_mul_right this hm0

end CollatzConjecture.PathAboveMinBound
