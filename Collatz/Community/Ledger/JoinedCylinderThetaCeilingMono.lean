import Mathlib
import Collatz.Community.Ledger.JoinedCylinderThetaCeilingCases

/-! JoinedCylinderThetaCeilingMono (lean-g PREP, 2026-12-18).
Core ratio R(k) = 2^(2*3^(k-1)-1)/3^k is strictly increasing
in k for k >= 1, so larger joined-cylinder depth k gives a
strictly stronger ceiling core. Consumer lean-0105644e2c0d;
explicit hypotheses only, embedding NOT established. -/

namespace CollatzConjecture.JoinedCylinderThetaCeilingMono

/-- Integer form of one-step strict increase of the core. -/
theorem core_step_strict {k : ℕ} (hk : 1 ≤ k) :
    3 * 2 ^ (2 * 3 ^ (k - 1) - 1) < 2 ^ (2 * 3 ^ k - 1) := by
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    rw [pow_succ]
    ring
  have hexp : 2 * 3 ^ k - 1
      = (2 * 3 ^ (k - 1) - 1) + 4 * 3 ^ (k - 1) := by
    rw [h3k]
    have hpos : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hfactor : 3 < 2 ^ (4 * 3 ^ (k - 1)) := by
    have hpos : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
    calc (3 : ℕ) < 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (4 * 3 ^ (k - 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [hexp, pow_add]
  calc 3 * 2 ^ (2 * 3 ^ (k - 1) - 1)
      = 2 ^ (2 * 3 ^ (k - 1) - 1) * 3 := by ring
    _ < 2 ^ (2 * 3 ^ (k - 1) - 1) * 2 ^ (4 * 3 ^ (k - 1)) :=
      mul_lt_mul_of_pos_left hfactor (by positivity)

/-- Core ratio strictly increases at each step k -> k+1, k >= 1. -/
theorem core_ratio_strict_mono_step {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1) / (3 : ℚ) ^ k
      < (2 : ℚ) ^ (2 * 3 ^ k - 1) / (3 : ℚ) ^ (k + 1) := by
  have h := core_step_strict hk
  have h3 : (0 : ℚ) < (3 : ℚ) ^ k := by positivity
  have h3' : (0 : ℚ) < (3 : ℚ) ^ (k + 1) := by positivity
  rw [div_lt_div_iff₀ h3 h3']
  have hcast : (3 : ℚ) * (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1)
      < (2 : ℚ) ^ (2 * 3 ^ k - 1) := by
    exact_mod_cast h
  have hpow : (3 : ℚ) ^ (k + 1) = 3 * (3 : ℚ) ^ k := by
    rw [pow_succ]; ring
  rw [hpow]
  have := mul_lt_mul_of_pos_right hcast h3
  linarith [this]

/-- General depth comparison: 1 <= k < l gives R(k) < R(l). -/
theorem core_ratio_lt_of_lt {k l : ℕ} (hk : 1 ≤ k) (hkl : k < l) :
    (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1) / (3 : ℚ) ^ k
      < (2 : ℚ) ^ (2 * 3 ^ (l - 1) - 1) / (3 : ℚ) ^ l := by
  obtain ⟨d, rfl⟩ : ∃ d, l = k + 1 + d := ⟨l - (k + 1), by omega⟩
  induction d with
  | zero =>
      simpa using core_ratio_strict_mono_step hk
  | succ d ih =>
      have hstep := core_ratio_strict_mono_step (k := k + 1 + d) (by omega)
      have hsucc : k + 1 + (d + 1) = (k + 1 + d) + 1 := by omega
      rw [hsucc]
      exact lt_trans (ih (by omega)) hstep

#print axioms core_step_strict
#print axioms core_ratio_strict_mono_step
#print axioms core_ratio_lt_of_lt

end CollatzConjecture.JoinedCylinderThetaCeilingMono
