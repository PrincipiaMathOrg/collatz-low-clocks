import Collatz.Community.Ledger.AntiCashDepthCore

/- Residue class density and anti-cash
   example, sixth slice
   (lean-fde10c1df16a): endpoint growth.
   Critic steer disclosed: pointwise
   exact statements only; no density
   claim. The anti-cash endpoint
   `3^n * (m+1) - 1` strictly exceeds the
   start `(m+1) * 2^n - 1` for `n >= 1`,
   by factor at least `3/2` in the
   `+1` shift: `2 * (endpoint + 1) >=
   3 * (start + 1)` when `n >= 1`, with
   equality only at `n = 1`. So the odd
   run never descends. StepOnS explicit
   unproved input; remainder released. -/

namespace AntiCashGrowthCore

open AntiCashResidueCore AntiCashFamilyCore
  AntiCashWindowCore AntiCashTransferCore
  AntiCashDepthCore

/-- Endpoint strictly exceeds start. -/
theorem endpoint_gt_start {n m : Nat}
    (hn : 1 ≤ n) :
    (m + 1) * 2 ^ n - 1
      < T^[n] ((m + 1) * 2 ^ n - 1) := by
  rw [AntiCashFamilyCore.endpoint]
  have h32 : (2 : Nat) ^ n < 3 ^ n :=
    Nat.pow_lt_pow_left (by norm_num)
      (by omega)
  have hpos : 0 < m + 1 := by omega
  have hmul : (m + 1) * 2 ^ n
      < 3 ^ n * (m + 1) := by
    rw [mul_comm (3 ^ n) (m + 1)]
    exact (Nat.mul_lt_mul_left hpos).mpr h32
  have heq : 3 ^ n * (m + 1)
      = (m + 1) * 3 ^ n := by ring
  have hA : 1 ≤ (m + 1) * 2 ^ n :=
    Nat.mul_pos (by omega) (by positivity)
  generalize (m + 1) * 2 ^ n = A at hmul hA ⊢
  generalize 3 ^ n * (m + 1) = B at hmul heq ⊢
  omega

/-- Shifted growth factor at least 3/2. -/
theorem shifted_growth {n m : Nat}
    (hn : 1 ≤ n) :
    3 * ((m + 1) * 2 ^ n)
      ≤ 2 * (3 ^ n * (m + 1)) := by
  have h : 3 * 2 ^ n ≤ 2 * 3 ^ n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 :=
      ⟨n - 1, by omega⟩
    rw [pow_succ, pow_succ]
    have hle : (2 : Nat) ^ k ≤ 3 ^ k :=
      Nat.pow_le_pow_left (by norm_num) k
    nlinarith [hle]
  calc 3 * ((m + 1) * 2 ^ n)
      = (3 * 2 ^ n) * (m + 1) := by ring
    _ ≤ (2 * 3 ^ n) * (m + 1) :=
        Nat.mul_le_mul_right _ h
    _ = 2 * (3 ^ n * (m + 1)) := by ring

/-- No descent along the whole window:
    every iterate `T^[j]` for `j <= n`
    is at least the start, with strict
    growth once `j >= 1`. -/
theorem iterate_ge_start {n m j : Nat}
    (hj : j ≤ n) :
    (m + 1) * 2 ^ n - 1
      ≤ T^[j] ((m + 1) * 2 ^ n - 1) := by
  by_cases hj0 : j = 0
  · subst hj0
    simp
  · have hj1 : 1 ≤ j := by omega
    have hform := iterate_family n m j hj
    rw [hform]
    have h32 : (2 : Nat) ^ j ≤ 3 ^ j :=
      Nat.pow_le_pow_left (by norm_num) j
    have hpow : (2 : Nat) ^ n
        = 2 ^ (n - j) * 2 ^ j := by
      rw [← pow_add]
      congr 1
      omega
    have hsplit : (m + 1) * 2 ^ n
        = ((m + 1) * 2 ^ (n - j)) * 2 ^ j := by
      rw [hpow]
      ring
    have hmul : ((m + 1) * 2 ^ (n - j)) * 2 ^ j
        ≤ ((m + 1) * 2 ^ (n - j)) * 3 ^ j :=
      Nat.mul_le_mul_left _ h32
    have heq : 3 ^ j * (m + 1) * 2 ^ (n - j)
        = ((m + 1) * 2 ^ (n - j)) * 3 ^ j := by
      ring
    omega

/-- Package with StepOnS explicit. -/
theorem package {n m : Nat} (hn : 1 ≤ n)
    (stepOnS : Prop) (hs : stepOnS) :
    stepOnS ∧
      (m + 1) * 2 ^ n - 1
        < T^[n] ((m + 1) * 2 ^ n - 1) :=
  ⟨hs, endpoint_gt_start hn⟩

end AntiCashGrowthCore
