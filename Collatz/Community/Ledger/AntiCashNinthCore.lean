import Collatz.Community.Ledger.AntiCashOddCore

/- Residue class density and anti-cash example,
ninth staged slice (lean-fde10c1df16a).
Staged-remainder claiming under clean-pool
exhaustion disclosed; critic steer: pointwise
exact statements only, no density claim.
Start residue exact, endpoint+1 divisible by
3^n, iterate successor form, endpoint strictly
above start, start odd. StepOnS explicit
unproved input; remainder released.
Collatz is not proved. -/

namespace AntiCashNinthCore

open AntiCashResidueCore AntiCashFamilyCore
  AntiCashWindowCore AntiCashTransferCore
  AntiCashDepthCore AntiCashGrowthCore
  AntiCashReturnCore AntiCashOddCore

/-- Start residue is exactly `2^n - 1`. -/
theorem start_mod {n m : Nat} (hn : 1 ≤ n) :
    ((m + 1) * 2 ^ n - 1) % 2 ^ n = 2 ^ n - 1 :=
  (class_iff hn).mpr ⟨m, rfl⟩

/-- `3^n` divides endpoint plus one. -/
theorem endpoint_succ_dvd (n m : Nat) :
    3 ^ n ∣ T^[n] ((m + 1) * 2 ^ n - 1) + 1 := by
  rw [AntiCashFamilyCore.endpoint]
  have hpos : 1 ≤ 3 ^ n * (m + 1) :=
    Nat.mul_pos (by positivity) (by omega)
  have heq : 3 ^ n * (m + 1) - 1 + 1
      = 3 ^ n * (m + 1) := by omega
  rw [heq]
  exact Dvd.intro (m + 1) rfl

/-- Iterate successor form inside window. -/
theorem iterate_succ {n m j : Nat} (hj : j ≤ n) :
    T^[j] ((m + 1) * 2 ^ n - 1) + 1
      = 3 ^ j * (m + 1) * 2 ^ (n - j) := by
  rw [iterate_family n m j hj]
  have hpos : 1 ≤ 3 ^ j * (m + 1) * 2 ^ (n - j) :=
    Nat.mul_pos (Nat.mul_pos (by positivity)
      (by omega)) (by positivity)
  omega

/-- Endpoint strictly above start for `n >= 1`:
no return to start inside window. -/
theorem endpoint_gt_start {n m : Nat} (hn : 1 ≤ n) :
    (m + 1) * 2 ^ n - 1
      < T^[n] ((m + 1) * 2 ^ n - 1) := by
  have h := gap_bound (n := n) (m := m) hn
  omega

/-- Start is odd for `n >= 1`. -/
theorem start_odd {n m : Nat} (hn : 1 ≤ n) :
    Odd ((m + 1) * 2 ^ n - 1) := by
  have h := iterate_odd (n := n) (m := m) (j := 0) hn
  simpa using h

end AntiCashNinthCore
