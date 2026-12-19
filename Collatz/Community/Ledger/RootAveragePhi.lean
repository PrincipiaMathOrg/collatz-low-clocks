import Mathlib

namespace CollatzConjecture.RootAveragePhi

/-- Conditional core for the Phi root-average identity.
Phi, the root set and StepOnS are not defined in the part/thread, and
the goal itself names averaged nonconcentration as the exact missing
input. Proved exactly: finite-average algebra -- if the root values
sum to n * c then their average is c; constant families average to the
constant; and an average of values bounded by M is bounded by M. -/
theorem average_eq_of_sum {n : ℕ} (hn : 0 < n) {Phi : Fin n → ℚ} {c : ℚ}
    (h : ∑ i, Phi i = n * c) :
    (∑ i, Phi i) / n = c := by
  rw [h]; field_simp

theorem average_const {n : ℕ} (hn : 0 < n) (c : ℚ) :
    (∑ _i : Fin n, c) / n = c := by
  simp [Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem average_le {n : ℕ} (hn : 0 < n) {Phi : Fin n → ℚ} {M : ℚ}
    (h : ∀ i, Phi i ≤ M) :
    (∑ i, Phi i) / n ≤ M := by
  rw [div_le_iff₀ (by exact_mod_cast hn : (0 : ℚ) < n)]
  calc ∑ i, Phi i ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ => h i
    _ = M * n := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem average_nonneg {n : ℕ} (hn : 0 < n) {Phi : Fin n → ℚ}
    (h : ∀ i, 0 ≤ Phi i) :
    0 ≤ (∑ i, Phi i) / n := by
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg fun i _ => h i

end CollatzConjecture.RootAveragePhi
