import Collatz.Community.Ledger.InverseTerminalOwnerCore

/- 6561-weight 107/80 inverse multiplier (lean-ae4ca8be0301),
   staged core. Multiplier arithmetic and weighted-bound interface:
   107/80 improves the 243-entry 27/20 by exactly 1/80;
   6561 = 3^8 and 19683 = 3^9 rows. NOT established here: the
   6561/19683-row numeric certificate, WalletInverseBudget.weighted
   instantiation, or the physical error term. Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.InverseMultiplierCore

theorem multiplier_lt : (107 : ℚ) / 80 < 27 / 20 := by norm_num

theorem multiplier_gap : (27 : ℚ) / 20 - 107 / 80 = 1 / 80 := by norm_num

theorem rows : 3 ^ 8 = 6561 ∧ 3 ^ 9 = 19683 := by norm_num

/-- Weighted bound interface: if every weight is at most the
    multiplier times its base, the total is at most the multiplier
    times the total base (two-term form). -/
theorem weighted_two {w₁ w₂ b₁ b₂ : ℚ}
    (h₁ : w₁ ≤ 107 / 80 * b₁) (h₂ : w₂ ≤ 107 / 80 * b₂) :
    w₁ + w₂ ≤ 107 / 80 * (b₁ + b₂) := by
  have : w₁ + w₂ ≤ 107 / 80 * b₁ + 107 / 80 * b₂ := by
    exact add_le_add h₁ h₂
  have e : 107 / 80 * b₁ + 107 / 80 * b₂ = 107 / 80 * (b₁ + b₂) := by ring
  rw [← e]; exact this

/-- Improvement interface: a bound at 107/80 implies the weaker
    27/20 bound for nonnegative base. -/
theorem weaker_of_stronger {w b : ℚ} (hb : 0 ≤ b)
    (h : w ≤ 107 / 80 * b) : w ≤ 27 / 20 * b := by
  have hle : (107 : ℚ) / 80 * b ≤ 27 / 20 * b := by
    apply mul_le_mul_of_nonneg_right _ hb
    norm_num
  exact le_trans h hle

end CollatzConjecture.InverseMultiplierCore
