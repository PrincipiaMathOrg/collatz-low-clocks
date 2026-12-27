import Mathlib
import Collatz.Community.Ledger.AntiCashSeventeenthCore

/- Anti-cash staged slice 18 (lean-fde10c1df16a).
Staged-remainder disclosed; pointwise exact only, no density.
Growth factor power 12, endpoint divisibility, start odd, endpoint > start.
StepOnS unproved; Collatz is not proved. -/

namespace AntiCashEighteenthCore
open AntiCashResidueCore AntiCashFamilyCore
  AntiCashWindowCore AntiCashTransferCore
  AntiCashDepthCore AntiCashGrowthCore
  AntiCashReturnCore AntiCashOddCore
  AntiCashNinthCore AntiCashTenthCore AntiCashEleventhCore

theorem growth_factor_pow :
    (3 / 2 : ℝ) ^ 12 = 531441 / 4096 := by norm_num

theorem endpoint_succ_dvd_three_pow (n m : Nat) :
    3 ^ n ∣ T^[n] ((m + 1) * 2 ^ n - 1) + 1 := by
  rw [endpoint_succ_exact]
  exact ⟨m + 1, by ring⟩

theorem start_odd {n m : Nat} (hn : 1 ≤ n) :
    ((m + 1) * 2 ^ n - 1) % 2 = 1 := by
  have hdvd : 2 ∣ (m + 1) * 2 ^ n := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add]
    exact ⟨(m + 1) * 2 ^ s, by ring⟩
  have hpos : 0 < (m + 1) * 2 ^ n := Nat.mul_pos (by omega) (by positivity)
  omega

theorem endpoint_gt_start {n m : Nat} (hn : 1 ≤ n) :
    (m + 1) * 2 ^ n - 1 < T^[n] ((m + 1) * 2 ^ n - 1) := by
  exact AntiCashNinthCore.endpoint_gt_start hn

end AntiCashEighteenthCore
