import Mathlib
import Collatz.Community.Ledger.AntiCashTenthCore

/- Anti-cash eleventh staged slice
(lean-fde10c1df16a). Staged-remainder claiming
disclosed; pointwise exact only, no density.
Endpoint residue, start divisibility, growth
strict factor comparisons.
StepOnS unproved; Collatz is not proved. -/

namespace AntiCashEleventhCore

open AntiCashResidueCore AntiCashFamilyCore
  AntiCashWindowCore AntiCashTransferCore
  AntiCashDepthCore AntiCashGrowthCore
  AntiCashReturnCore AntiCashOddCore
  AntiCashNinthCore AntiCashTenthCore

theorem endpoint_mod_three {n m : Nat} (hn : 1 ≤ n) :
    T^[n] ((m + 1) * 2 ^ n - 1) % 3 = 2 := by
  have h := endpoint_succ_exact n m
  have h3 : 3 ∣ 3 ^ n * (m + 1) := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add]
    exact ⟨3 ^ s * (m + 1), by ring⟩
  omega

theorem start_succ_dvd_two_pow (n m : Nat) :
    2 ^ n ∣ (m + 1) * 2 ^ n - 1 + 1 := by
  rw [start_succ]
  exact ⟨m + 1, by ring⟩

theorem endpoint_succ_gt_two_start {n m : Nat}
    (hn : 2 ≤ n) :
    2 * ((m + 1) * 2 ^ n - 1 + 1)
      < T^[n] ((m + 1) * 2 ^ n - 1) + 1 := by
  rw [endpoint_succ_exact, start_succ]
  have h1 : 2 * 2 ^ n < 3 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h2 : (2:ℕ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      have h3 : (3:ℕ) ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
      omega
  nlinarith [h1, Nat.mul_pos (show 0 < m + 1 by omega)
    (show 0 < 3 ^ n by positivity)]

theorem iterate_succ_pos {n m j : Nat} (hj : j ≤ n) :
    0 < T^[j] ((m + 1) * 2 ^ n - 1) + 1 := by omega

end AntiCashEleventhCore
