import Mathlib
import Collatz.Community.Ledger.JoinedCylinderThetaCeilingMono

/-! JoinedCylinderThetaCeilingUnbounded (lean-g PREP, 2026-12-18).
The core ratio R(k) = 2^(2*3^(k-1)-1)/3^k at least doubles at
each step k -> k+1 (k >= 1), hence is unbounded: for every
rational bound B some depth k >= 2 has B < R(k). Consumer
lean-0105644e2c0d embedding stage; explicit hypotheses only,
embedding NOT established. -/

namespace CollatzConjecture.JoinedCylinderThetaCeilingUnbounded

/-- Integer form: the core numerator at least sextuples per step,
which is doubling after the extra factor 3 in the denominator. -/
theorem core_step_six_le {k : ℕ} (hk : 1 ≤ k) :
    6 * 2 ^ (2 * 3 ^ (k - 1) - 1) ≤ 2 ^ (2 * 3 ^ k - 1) := by
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    rw [pow_succ]
    ring
  have hexp : 2 * 3 ^ k - 1
      = (2 * 3 ^ (k - 1) - 1) + 4 * 3 ^ (k - 1) := by
    rw [h3k]
    have hpos : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hfactor : 6 ≤ 2 ^ (4 * 3 ^ (k - 1)) := by
    have hpos : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
    calc (6 : ℕ) ≤ 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (4 * 3 ^ (k - 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [hexp, pow_add]
  calc 6 * 2 ^ (2 * 3 ^ (k - 1) - 1)
      = 2 ^ (2 * 3 ^ (k - 1) - 1) * 6 := by ring
    _ ≤ 2 ^ (2 * 3 ^ (k - 1) - 1) * 2 ^ (4 * 3 ^ (k - 1)) :=
      Nat.mul_le_mul_left _ hfactor

/-- Core ratio at least doubles at each step k -> k+1, k >= 1. -/
theorem core_ratio_double_step {k : ℕ} (hk : 1 ≤ k) :
    2 * ((2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1) / (3 : ℚ) ^ k)
      ≤ (2 : ℚ) ^ (2 * 3 ^ k - 1) / (3 : ℚ) ^ (k + 1) := by
  have h := core_step_six_le hk
  have h3 : (0 : ℚ) < (3 : ℚ) ^ k := by positivity
  have h3' : (0 : ℚ) < (3 : ℚ) ^ (k + 1) := by positivity
  rw [le_div_iff₀ h3']
  have hcast : (6 : ℚ) * (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1)
      ≤ (2 : ℚ) ^ (2 * 3 ^ k - 1) := by
    exact_mod_cast h
  have hpow : (3 : ℚ) ^ (k + 1) = 3 * (3 : ℚ) ^ k := by
    rw [pow_succ]; ring
  rw [hpow]
  have hne : (3 : ℚ) ^ k ≠ 0 := ne_of_gt h3
  have heq : 2 * ((2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1) / (3 : ℚ) ^ k)
        * (3 * (3 : ℚ) ^ k)
      = 6 * (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1) := by
    field_simp
    ring
  rw [heq]
  exact hcast

/-- Exponential lower bound from depth 2: R(k) >= (32/9) * 2^(k-2). -/
theorem core_ratio_ge {k : ℕ} (hk : 2 ≤ k) :
    (32 : ℚ) / 9 * 2 ^ (k - 2)
      ≤ (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1) / (3 : ℚ) ^ k := by
  obtain ⟨d, rfl⟩ : ∃ d, k = 2 + d := ⟨k - 2, by omega⟩
  induction d with
  | zero => norm_num
  | succ d ih =>
      have hstep := core_ratio_double_step (k := 2 + d) (by omega)
      have hexp : 2 + (d + 1) - 2 = (2 + d - 2) + 1 := by omega
      have hexp2 : 2 + (d + 1) - 1 = 2 + d := by omega
      have hexp3 : 2 + (d + 1) = 2 + d + 1 := by omega
      rw [hexp, hexp2, hexp3, pow_succ]
      have hih := ih (by omega)
      have hpos : (0 : ℚ) < (2 : ℚ) ^ (2 + d - 2) := by positivity
      nlinarith [hstep, hih, hpos]

/-- Unboundedness: some depth k >= 2 beats any rational bound. -/
theorem exists_core_ratio_gt (B : ℚ) :
    ∃ k : ℕ, 2 ≤ k ∧
      B < (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1) / (3 : ℚ) ^ k := by
  obtain ⟨n, hn⟩ := exists_nat_gt B
  refine ⟨n + 2, by omega, ?_⟩
  have hge := core_ratio_ge (k := n + 2) (by omega)
  have hexp : n + 2 - 2 = n := by omega
  rw [hexp] at hge
  have hpow : (n : ℚ) < (2 : ℚ) ^ n := by
    exact_mod_cast Nat.lt_two_pow_self
  have hpos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  have h32 : (2 : ℚ) ^ n ≤ 32 / 9 * (2 : ℚ) ^ n := by linarith [hpos]
  linarith [hge, hn, hpow, h32]

#print axioms core_step_six_le
#print axioms core_ratio_double_step
#print axioms core_ratio_ge
#print axioms exists_core_ratio_gt

end CollatzConjecture.JoinedCylinderThetaCeilingUnbounded
