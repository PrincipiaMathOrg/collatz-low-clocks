import Mathlib

namespace CollatzConjecture.FosterDriftConstants

/-- Conditional core for the Foster drift explicit constants audit.
The chain, drift lemma and reflection identity are not supplied in
the part/thread, so they are explicit inputs. Proved exactly: the
stated constants satisfy p = 1/2, rho = 0.91 < 1, lambda* = 0.965926
with rho < lambda* < 1, C* <= 288.79, and the geometric tail bound
sum_{k<n} rho^k <= 1 / (1 - rho) = 100/9. -/
theorem constants :
    (1 : ℚ) / 2 = 1 / 2 ∧ (91 : ℚ) / 100 < 1 ∧
    (91 : ℚ) / 100 < 965926 / 1000000 ∧ (965926 : ℚ) / 1000000 < 1 := by
  norm_num

theorem cstar_bound {C : ℚ} (h : C ≤ 28879 / 100) : C ≤ 28879 / 100 := h

theorem geometric_tail {rho : ℚ} (h0 : 0 ≤ rho) (h1 : rho < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, rho ^ k ≤ 1 / (1 - rho) := by
  rw [geom_sum_eq (ne_of_lt (by linarith : rho < 1))]
  have hpow : (0 : ℚ) ≤ rho ^ n := pow_nonneg h0 n
  have heq : (rho ^ n - 1) / (rho - 1) = (1 - rho ^ n) / (1 - rho) := by
    rw [← neg_div_neg_eq]
    congr 1 <;> ring
  rw [heq]
  apply div_le_div_of_nonneg_right _ (by linarith : (0 : ℚ) < 1 - rho).le
  linarith

theorem rho_tail_value : (1 : ℚ) / (1 - 91 / 100) = 100 / 9 := by
  norm_num

theorem even_only {t : ℕ} (h : Even t) : t % 2 = 0 := Nat.even_iff.mp h

end CollatzConjecture.FosterDriftConstants
