import Mathlib
import Collatz.Community.Ledger.AntiCashNinthCore

/- Residue class density and anti-cash example,
tenth staged slice (lean-fde10c1df16a).
Staged-remainder claiming under clean-pool
exhaustion disclosed; critic steer: pointwise
exact statements only, no density claim.
Start successor exact, endpoint successor exact,
iterate successor divisibilities, growth factor.
StepOnS explicit unproved input; remainder
released. Collatz is not proved. -/

namespace AntiCashTenthCore

open AntiCashResidueCore AntiCashFamilyCore
  AntiCashWindowCore AntiCashTransferCore
  AntiCashDepthCore AntiCashGrowthCore
  AntiCashReturnCore AntiCashOddCore
  AntiCashNinthCore

/-- Start plus one is exactly `(m+1) * 2^n`. -/
theorem start_succ (n m : Nat) :
    (m + 1) * 2 ^ n - 1 + 1 = (m + 1) * 2 ^ n := by
  have hpos : 1 ≤ (m + 1) * 2 ^ n :=
    Nat.mul_pos (by omega) (by positivity)
  omega

/-- Endpoint plus one is exactly `3^n * (m+1)`. -/
theorem endpoint_succ_exact (n m : Nat) :
    T^[n] ((m + 1) * 2 ^ n - 1) + 1
      = 3 ^ n * (m + 1) := by
  have h := iterate_succ (n := n) (m := m) (j := n)
    (le_refl n)
  simpa using h

/-- Iterate successor is divisible by the remaining
power of two inside the window. -/
theorem iterate_succ_dvd_two {n m j : Nat}
    (hj : j ≤ n) :
    2 ^ (n - j) ∣ T^[j] ((m + 1) * 2 ^ n - 1) + 1 := by
  rw [iterate_succ hj]
  exact ⟨3 ^ j * (m + 1), by ring⟩

/-- Iterate successor is divisible by `3^j` inside
the window. -/
theorem iterate_succ_dvd_three {n m j : Nat}
    (hj : j ≤ n) :
    3 ^ j ∣ T^[j] ((m + 1) * 2 ^ n - 1) + 1 := by
  rw [iterate_succ hj]
  exact ⟨(m + 1) * 2 ^ (n - j), by ring⟩

/-- Successor growth over the window is at least
the factor `(3/2)^n` in cross-multiplied form:
`2^n * (endpoint+1) = 3^n * (start+1)`. -/
theorem successor_growth_exact (n m : Nat) :
    2 ^ n * (T^[n] ((m + 1) * 2 ^ n - 1) + 1)
      = 3 ^ n * ((m + 1) * 2 ^ n - 1 + 1) := by
  rw [endpoint_succ_exact, start_succ]
  ring

/-- Endpoint successor strictly exceeds start
successor for `n >= 1`. -/
theorem endpoint_succ_gt_start_succ {n m : Nat}
    (hn : 1 ≤ n) :
    (m + 1) * 2 ^ n - 1 + 1
      < T^[n] ((m + 1) * 2 ^ n - 1) + 1 := by
  have h := AntiCashNinthCore.endpoint_gt_start (n := n) (m := m) hn
  omega

end AntiCashTenthCore
