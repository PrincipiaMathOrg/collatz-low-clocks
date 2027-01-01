import Collatz.Community.Ledger.AntiCashGrowthCore

/- Residue class density and anti-cash
   example, seventh slice
   (lean-fde10c1df16a): no return in the
   window. Critic steer disclosed:
   pointwise exact statements only; no
   density claim. Distinct depths in the
   window give distinct iterates; the
   start is the window minimum and the
   endpoint the window maximum; and the
   endpoint exceeds the start by at
   least `m + 1` when `n >= 1`.
   StepOnS explicit unproved input;
   remainder released. -/

namespace AntiCashReturnCore

open AntiCashResidueCore AntiCashFamilyCore
  AntiCashWindowCore AntiCashTransferCore
  AntiCashDepthCore AntiCashGrowthCore

/-- No return: distinct depths in the
    window give distinct iterates. -/
theorem no_return {n m k j : Nat}
    (hk : k ≤ n) (hj : j ≤ n) (hkj : k ≠ j) :
    T^[k] ((m + 1) * 2 ^ n - 1)
      ≠ T^[j] ((m + 1) * 2 ^ n - 1) := by
  rcases lt_or_gt_of_ne hkj with h | h
  · exact ne_of_lt (window_lt_of_lt h hj)
  · exact ne_of_gt (window_lt_of_lt h hk)

/-- Endpoint is the window maximum. -/
theorem endpoint_max {n m j : Nat}
    (hj : j ≤ n) :
    T^[j] ((m + 1) * 2 ^ n - 1)
      ≤ T^[n] ((m + 1) * 2 ^ n - 1) := by
  rcases eq_or_lt_of_le hj with h | h
  · rw [← h]
  · exact le_of_lt (window_lt_of_lt h le_rfl)

/-- Start is the window minimum. -/
theorem start_min {n m j : Nat}
    (hj : j ≤ n) :
    (m + 1) * 2 ^ n - 1
      ≤ T^[j] ((m + 1) * 2 ^ n - 1) :=
  iterate_ge_start hj

/-- Gap bound: endpoint exceeds start
    by at least `m + 1` when `n >= 1`,
    i.e. `start + (m + 1) <= endpoint`. -/
theorem gap_bound {n m : Nat}
    (hn : 1 ≤ n) :
    (m + 1) * 2 ^ n - 1 + (m + 1)
      ≤ T^[n] ((m + 1) * 2 ^ n - 1) := by
  rw [AntiCashFamilyCore.endpoint]
  have h32 : 2 ^ n + 1 ≤ 3 ^ n := by
    have h : (2 : Nat) ^ n < 3 ^ n :=
      Nat.pow_lt_pow_left (by norm_num)
        (by omega)
    omega
  have hmul : (m + 1) * (2 ^ n + 1)
      ≤ (m + 1) * 3 ^ n :=
    Nat.mul_le_mul_left _ h32
  have heq1 : (m + 1) * (2 ^ n + 1)
      = (m + 1) * 2 ^ n + (m + 1) := by ring
  have heq2 : (m + 1) * 3 ^ n
      = 3 ^ n * (m + 1) := by ring
  have hA : 1 ≤ (m + 1) * 2 ^ n :=
    Nat.mul_pos (by omega) (by positivity)
  generalize (m + 1) * 2 ^ n = A at hmul heq1 hA ⊢
  generalize 3 ^ n * (m + 1) = B at hmul heq2 ⊢
  omega

/-- Package with StepOnS explicit. -/
theorem package {n m : Nat} (hn : 1 ≤ n)
    (stepOnS : Prop) (hs : stepOnS) :
    stepOnS ∧
      (m + 1) * 2 ^ n - 1 + (m + 1)
        ≤ T^[n] ((m + 1) * 2 ^ n - 1) :=
  ⟨hs, gap_bound hn⟩

end AntiCashReturnCore
