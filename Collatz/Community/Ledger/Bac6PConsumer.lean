import Mathlib

/- bac6 P-consumer (lean-59ac2ed8d9a6, thinking-c): abstract
rationals/integers, zpow so m'-5 is exact also for m'<5.
O-step a'=(3a+1)/2, m'=m+1 preserves P: a'>=2^(m'-5) iff
beta=(a+1/3)/2^m>=1/24; strict beta'>1/32 with integer
a'>=1 forces P by integrality; candidate a=7,m=8 has
beta=11/384 and 7<8. Reachability / B-branch exclusion /
C0(7) NOT established; abstract only. -/

namespace Bac6PConsumer

theorem o_preserves_iff (a : ℚ) (m : ℕ) :
    (2 : ℚ) ^ ((m : ℤ) - 4) ≤ (3 * a + 1) / 2
      ↔ 1 / 24 ≤ (a + 1 / 3) / 2 ^ m := by
  have hx : (2 : ℚ) ^ ((m : ℤ) - 4) * 16 = 2 ^ m := by
    have h16 : (16 : ℚ) = (2 : ℚ) ^ (4 : ℤ) := by norm_num
    rw [h16, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
      show (m : ℤ) - 4 + 4 = (m : ℤ) by ring, zpow_natCast]
  have h2m : (0 : ℚ) < 2 ^ m := by positivity
  rw [le_div_iff₀ h2m]
  constructor <;> intro h <;> nlinarith [h, hx]

theorem strict_beta_forces (a' : ℤ) (m' : ℕ) (ha : 1 ≤ a')
    (h : 1 / 32 < ((a' : ℚ) + 1 / 3) / 2 ^ m') :
    (2 : ℚ) ^ ((m' : ℤ) - 5) ≤ a' := by
  have haQ : (1 : ℚ) ≤ a' := by exact_mod_cast ha
  by_cases hm : 5 ≤ m'
  · have hz : (2 : ℚ) ^ ((m' : ℤ) - 5) = (2 : ℚ) ^ (m' - 5) := by
      rw [← zpow_natCast]
      congr 1
      rw [Nat.cast_sub hm]
      norm_num
    rw [hz]
    by_contra hcon
    push_neg at hcon
    have hpow : (2 : ℚ) ^ (m' - 5) * 32 = 2 ^ m' := by
      rw [show (32 : ℚ) = (2 : ℚ) ^ 5 by norm_num, ← pow_add]
      congr 1
      omega
    have h2m : (0 : ℚ) < 2 ^ m' := by positivity
    rw [lt_div_iff₀ h2m] at h
    have hint : (a' : ℚ) + 1 ≤ (2 : ℚ) ^ (m' - 5) := by
      have h1 : a' < 2 ^ (m' - 5) := by
        have hc : (a' : ℚ) < ((2 ^ (m' - 5) : ℕ) : ℚ) := by
          push_cast
          exact hcon
        exact_mod_cast hc
      have h2 : a' + 1 ≤ 2 ^ (m' - 5) := h1
      have hc : ((a' + 1 : ℤ) : ℚ) ≤ ((2 ^ (m' - 5) : ℕ) : ℚ) := by
        exact_mod_cast h2
      push_cast at hc
      linarith
    nlinarith [h, hpow, hint]
  · interval_cases m' <;> norm_num <;> linarith

theorem candidate_7_8 :
    (7 : ℚ) < 8 ∧ ((7 : ℚ) + 1 / 3) / 2 ^ 8 = 11 / 384
      ∧ (2 : ℚ) ^ (8 - 5) = 8 := by
  norm_num

end Bac6PConsumer
