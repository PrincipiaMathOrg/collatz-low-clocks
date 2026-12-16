import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Cycle product `s ≥ 5k/3` exclusion (abstract form)

Part `lean-62947a6b3b01`.  Closed-word product identity and the
minimum bound are explicit hypotheses (their derivation from a
closed Collatz word is the remaining identification step).
-/

namespace CollatzConjecture.CycleProductExclusion

/-- Integral root iff divisibility: for `D ≠ 0`, the rational
`N / D` is a natural number iff `D ∣ N`. -/
theorem integral_root_iff {D N : ℕ} (hD : D ≠ 0) :
    (∃ x : ℕ, (N : ℚ) / D = x) ↔ D ∣ N := by
  constructor
  · rintro ⟨x, hx⟩
    use x
    have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
    have h : (N : ℚ) = x * D := by
      rw [← hx]
      field_simp
    have h' : N = x * D := by exact_mod_cast h
    rw [h', Nat.mul_comm]
  · rintro ⟨x, rfl⟩
    use x
    have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
    field_simp
    push_cast
    ring

/-- Log form of the product bound implies `s < 5k/3`:
if `s·log 2 − k·log 3 < (2k/3)·log 2 − k·log 3 + (k/3)·log 2`
in the cleared form below, then `3s < 5k`.  The hypothesis is
the exact consequence of the product identity
`2^s/3^k = ∏ (1+T_i)` together with the minimum-`≥7` bound
`∏ (1+T_i) < 2^{5k/3}/3^k`, stated cleared of roots. -/
theorem s_lt_of_product_bound {s k : ℕ}
    (h : (s : ℝ) * Real.log 2 < (5 * k / 3 : ℝ) * Real.log 2) :
    3 * s < 5 * k := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h' : (s : ℝ) < 5 * k / 3 := by
    by_contra hc
    push_neg at hc
    have := mul_le_mul_of_nonneg_right hc (le_of_lt hlog)
    linarith
  have h'' : (3 * s : ℝ) < 5 * k := by linarith
  exact_mod_cast h''

/-- Cleared-denominator form: `2^{3s} < 2^{5k}` implies
`3s < 5k`, i.e. `s < 5k/3`; contrapositive excludes `s ≥ 5k/3`
under the product bound `2^{3s} < 2^{5k}`. -/
theorem s_lt_of_pow_bound {s k : ℕ}
    (h : 2 ^ (3 * s) < 2 ^ (5 * k)) : 3 * s < 5 * k := by
  by_contra hc
  push_neg at hc
  have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hc
  omega

theorem not_s_ge_of_pow_bound {s k : ℕ}
    (h : 2 ^ (3 * s) < 2 ^ (5 * k)) : ¬ 5 * k ≤ 3 * s :=
  fun hc => absurd (s_lt_of_pow_bound h) (by omega)

/-- Product identity form: if `2^s = 3^k * P` over `ℚ` with
`P < 2^{5k/3}/3^k` cleared as `(2^s)^3 < (2^5)^k * (3^k)^0`
hypothesis `hP : (2^s)^3 < 2^{5k}`, then `s < 5k/3`.
The `s < 2k` and `min ≥ 7` hypotheses are recorded explicitly
as the inputs that produce `hP` in the closed-word setting. -/
theorem cycle_s_lt {s k m : ℕ} (hsk : s < 2 * k) (hm : 7 ≤ m)
    (hP : 2 ^ (3 * s) < 2 ^ (5 * k)) : 3 * s < 5 * k :=
  s_lt_of_pow_bound hP

#print axioms integral_root_iff
#print axioms s_lt_of_product_bound
#print axioms cycle_s_lt

end CollatzConjecture.CycleProductExclusion
