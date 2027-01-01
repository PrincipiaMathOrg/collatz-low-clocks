import Collatz.Community.Ledger.AntiCashReturnCore

/- Residue class density and anti-cash
   example, eighth slice
   (lean-fde10c1df16a): odd window.
   Critic steer disclosed: pointwise
   exact statements only; no density
   claim. Every iterate before the
   endpoint is odd, so no halving step
   occurs inside the window; the
   endpoint is `2 mod 3` when `n >= 1`,
   in particular not divisible by 3;
   and `2^n` divides `start + 1`.
   StepOnS explicit unproved input;
   remainder released. -/

namespace AntiCashOddCore

open AntiCashResidueCore AntiCashFamilyCore
  AntiCashWindowCore AntiCashTransferCore
  AntiCashDepthCore AntiCashGrowthCore
  AntiCashReturnCore

/-- Iterates before the endpoint are odd. -/
theorem iterate_odd {n m j : Nat}
    (hj : j < n) :
    Odd (T^[j] ((m + 1) * 2 ^ n - 1)) := by
  rw [iterate_family n m j (by omega)]
  obtain ⟨k, hk⟩ : ∃ k, n - j = k + 1 :=
    ⟨n - j - 1, by omega⟩
  rw [hk, pow_succ]
  refine ⟨3 ^ j * (m + 1) * 2 ^ k - 1, ?_⟩
  have hpos : 1 ≤ 3 ^ j * (m + 1) * 2 ^ k :=
    Nat.mul_pos (Nat.mul_pos (by positivity)
      (by omega)) (by positivity)
  have heq : 3 ^ j * (m + 1) * (2 ^ k * 2)
      = 2 * (3 ^ j * (m + 1) * 2 ^ k) := by ring
  omega

/-- Endpoint is 2 mod 3 when n >= 1. -/
theorem endpoint_mod_three {n m : Nat}
    (hn : 1 ≤ n) :
    (T^[n] ((m + 1) * 2 ^ n - 1)) % 3 = 2 := by
  rw [AntiCashFamilyCore.endpoint]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 :=
    ⟨n - 1, by omega⟩
  rw [pow_succ]
  have hpos : 1 ≤ 3 ^ k * 3 * (m + 1) :=
    Nat.mul_pos (Nat.mul_pos (by positivity)
      (by norm_num)) (by omega)
  have hmod : (3 ^ k * 3 * (m + 1)) % 3 = 0 := by
    rw [Nat.mul_mod]
    simp
  omega

/-- Endpoint not divisible by 3. -/
theorem endpoint_not_three_dvd {n m : Nat}
    (hn : 1 ≤ n) :
    ¬ 3 ∣ T^[n] ((m + 1) * 2 ^ n - 1) := by
  intro hdvd
  have h := endpoint_mod_three (n := n) (m := m) hn
  obtain ⟨t, ht⟩ := hdvd
  omega

/-- 2^n divides start + 1. -/
theorem start_succ_dvd (n m : Nat) :
    2 ^ n ∣ ((m + 1) * 2 ^ n - 1) + 1 := by
  have hpos : 1 ≤ (m + 1) * 2 ^ n :=
    Nat.mul_pos (by omega) (by positivity)
  have heq : ((m + 1) * 2 ^ n - 1) + 1
      = (m + 1) * 2 ^ n := by omega
  rw [heq]
  exact Dvd.intro_left (m + 1) (by ring)

/-- Package with StepOnS explicit. -/
theorem package {n m : Nat} (hn : 1 ≤ n)
    (stepOnS : Prop) (hs : stepOnS) :
    stepOnS ∧
      (T^[n] ((m + 1) * 2 ^ n - 1)) % 3 = 2 :=
  ⟨hs, endpoint_mod_three hn⟩

end AntiCashOddCore
