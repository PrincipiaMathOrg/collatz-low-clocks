import Mathlib
import Collatz.Community.Ledger.CycleMinFloor

/-!
# A cycle whose minimum is large compared with its odd count has `2^p < 3^(J+1)`

From `CycleMinFloor.cycle_min` (`2^p a^J ≤ (3a+1)^J`) and `(1 + 1/(3a))^J ≤ e < 3` when `J ≤ 3a`:
every cycle `T^p a = a` with minimum `a > 0` and `J = oddCount p a ≤ 3a` has
`3^J < 2^p < 3^(J+1)`, so `p` is pinned to `J·log₂ 3` within `log₂ 3`.
-/

namespace CollatzConjecture.CycleTight

open Function CollatzConjecture.SignedPrefixGate

theorem pow_lt {a J P : ℕ} (ha : 0 < a) (hJ : J ≤ 3 * a) (h : P * a ^ J ≤ (3 * a + 1) ^ J) :
    P < 3 * 3 ^ J := by
  have hx : (0 : ℝ) < 3 * a := by positivity
  have e1 : ((3 * a + 1 : ℝ)) = 3 * a * (1 / (3 * a) + 1) := by field_simp; ring
  have e2 : (1 / (3 * a : ℝ) + 1) ^ J ≤ Real.exp (J * (1 / (3 * a))) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) J
  have e3 : Real.exp (J * (1 / (3 * a))) ≤ Real.exp 1 := by
    apply Real.exp_le_exp.mpr
    rw [mul_one_div, div_le_one hx]
    exact_mod_cast hJ
  have e4 := Real.exp_one_lt_d9
  have hpos : (0 : ℝ) < (3 * a) ^ J := by positivity
  have key : ((3 * a + 1 : ℝ)) ^ J < 3 * 3 ^ J * (a : ℝ) ^ J := by
    calc ((3 * a + 1 : ℝ)) ^ J = (3 * a) ^ J * (1 / (3 * a) + 1) ^ J := by rw [e1, mul_pow]
      _ ≤ (3 * a) ^ J * Real.exp 1 := by gcongr; exact e2.trans e3
      _ < (3 * a) ^ J * 3 := by gcongr; linarith
      _ = 3 * 3 ^ J * (a : ℝ) ^ J := by rw [mul_pow]; ring
  have hN : (P : ℝ) * (a : ℝ) ^ J ≤ ((3 * a + 1 : ℝ)) ^ J := by exact_mod_cast h
  have haJ : (0 : ℝ) < (a : ℝ) ^ J := by positivity
  have : (P : ℝ) < 3 * 3 ^ J := lt_of_mul_lt_mul_right (hN.trans_lt key) haJ.le
  exact_mod_cast this

theorem cycle_tight {a p : ℕ} (ha : 0 < a) (hp : 0 < p) (hc : shortcutStep^[p] a = a)
    (hmin : ∀ s, a ≤ shortcutStep^[s] a) (hJ : oddCount p a ≤ 3 * a) :
    3 ^ (oddCount p a) < 2 ^ p ∧ 2 ^ p < 3 ^ (oddCount p a + 1) := by
  refine ⟨OrbitMinRecord.cycle_lt ha hp hc, ?_⟩
  rw [pow_succ, mul_comm]
  exact pow_lt ha hJ (CycleMinFloor.cycle_min ha hc hmin)

end CollatzConjecture.CycleTight
