import Mathlib

namespace CollatzConjecture.PowerWindowArmIdentity

/-- The shortcut Collatz step. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Number of odd entries among the first `k` points of the orbit of `c`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, c => c % 2 + oddCount k (T c)

theorem T_add_two_mul (c y : ℕ) :
    T (c + 2 * y) = T c + 3 ^ (c % 2) * y := by
  unfold T
  by_cases hc : c % 2 = 0
  · have hpar : (c + 2 * y) % 2 = 0 := by omega
    rw [if_pos hpar, if_pos hc, hc]
    simp
    omega
  · have hc1 : c % 2 = 1 := by omega
    have hpar : (c + 2 * y) % 2 ≠ 0 := by omega
    rw [if_neg hpar, if_neg hc, hc1]
    simp
    omega

/-- Affine transport along a shortcut orbit: shifting the starting point
by `2^k * x` shifts the `k`-th iterate by `3^(oddCount k c) * x`. -/
theorem iterate_add_pow_two (k c x : ℕ) :
    T^[k] (c + 2 ^ k * x) = T^[k] c + 3 ^ (oddCount k c) * x := by
  induction k generalizing c x with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have harg : c + 2 ^ (k + 1) * x = c + 2 * (2 ^ k * x) := by
      rw [pow_succ]; ring
    rw [harg, T_add_two_mul]
    have harg2 : T c + 3 ^ (c % 2) * (2 ^ k * x)
        = T c + 2 ^ k * (3 ^ (c % 2) * x) := by ring
    rw [harg2, ih]
    have hoc : oddCount (k + 1) c = c % 2 + oddCount k (T c) := rfl
    rw [hoc, pow_add]
    ring

theorem iterate_one_aux (m : ℕ) :
    (T^[m] 1 = (if m % 2 = 0 then 1 else 2) ∧
      oddCount m 1 = (m + 1) / 2) ∧
    (T^[m + 1] 1 = (if (m + 1) % 2 = 0 then 1 else 2) ∧
      oddCount (m + 1) 1 = (m + 1 + 1) / 2) := by
  induction m with
  | zero => exact ⟨⟨rfl, rfl⟩, by decide⟩
  | succ m ih =>
    obtain ⟨⟨hT, hoc⟩, hnext⟩ := ih
    refine ⟨hnext, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hnext.1]
      by_cases hm : (m + 1) % 2 = 0
      · rw [if_pos hm]
        have h1 : T 1 = 2 := rfl
        rw [h1]
        have : (m + 1 + 1) % 2 ≠ 0 := by omega
        rw [if_neg this]
      · rw [if_neg hm]
        have h2 : T 2 = 1 := rfl
        rw [h2]
        have : (m + 1 + 1) % 2 = 0 := by omega
        rw [if_pos this]
    · have hstep : oddCount (m + 1 + 1) 1
          = 1 + oddCount (m + 1) (T 1) := rfl
      rw [hstep]
      have h1 : T 1 = 2 := rfl
      rw [h1]
      have hstep2 : oddCount (m + 1) 2 = 0 + oddCount m (T 2) := rfl
      rw [hstep2]
      have h2 : T 2 = 1 := rfl
      rw [h2, hoc]
      omega

theorem iterate_one (m : ℕ) :
    T^[m] 1 = (if m % 2 = 0 then 1 else 2) ∧
    oddCount m 1 = (m + 1) / 2 :=
  (iterate_one_aux m).1

set_option maxRecDepth 8192 in
/-- The two power-window arm identities for every level `j ≥ 86`. -/
theorem power_window_arm_identity {j t : ℕ} (hj : 86 ≤ j) :
    T^[j] (7570 + 9 * 2 ^ j * (2 * t + 1))
      = (if j % 2 = 0 then 1 else 2)
        + 81 * 3 ^ (44 + (j - 86 + 1) / 2) * (2 * t + 1) ∧
    T^[j] (68129 + 81 * 2 ^ j * (2 * t + 1))
      = (if j % 2 = 0 then 1 else 2)
        + 3 ^ (44 + (j - 86 + 1) / 2) * (2 * t + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = 86 + m := ⟨j - 86, by omega⟩
  have h7570 : T^[86] 7570 = 1 := by decide
  have h68129 : T^[86] 68129 = 1 := by decide
  have hoc7570 : oddCount 86 7570 = 46 := by decide
  have hoc68129 : oddCount 86 68129 = 40 := by decide
  obtain ⟨hT1, hoc1⟩ := iterate_one m
  have hsplit : ∀ x : ℕ, T^[86 + m] x = T^[m] (T^[86] x) := by
    intro x
    rw [add_comm 86 m, Function.iterate_add_apply]
  have heps : (if (86 + m) % 2 = 0 then 1 else 2)
      = if m % 2 = 0 then 1 else 2 := by
    by_cases hm : m % 2 = 0 <;> simp [hm] <;> omega
  have hn : (86 + m - 86 + 1) / 2 = (m + 1) / 2 := by
    congr 1; omega
  constructor
  · have harg : 7570 + 9 * 2 ^ (86 + m) * (2 * t + 1)
        = 7570 + 2 ^ 86 * (9 * 2 ^ m * (2 * t + 1)) := by
      rw [pow_add]; ring
    rw [hsplit, harg, iterate_add_pow_two, h7570, hoc7570]
    have harg2 : 1 + 3 ^ 46 * (9 * 2 ^ m * (2 * t + 1))
        = 1 + 2 ^ m * (3 ^ 48 * (2 * t + 1)) := by ring
    rw [harg2, iterate_add_pow_two, hT1, hoc1, heps, hn]
    have hpow : 3 ^ ((m + 1) / 2) * (3 ^ 48 * (2 * t + 1))
        = 81 * 3 ^ (44 + (m + 1) / 2) * (2 * t + 1) := by
      rw [pow_add]; ring
    rw [hpow]
  · have harg : 68129 + 81 * 2 ^ (86 + m) * (2 * t + 1)
        = 68129 + 2 ^ 86 * (81 * 2 ^ m * (2 * t + 1)) := by
      rw [pow_add]; ring
    rw [hsplit, harg, iterate_add_pow_two, h68129, hoc68129]
    have harg2 : 1 + 3 ^ 40 * (81 * 2 ^ m * (2 * t + 1))
        = 1 + 2 ^ m * (3 ^ 44 * (2 * t + 1)) := by ring
    rw [harg2, iterate_add_pow_two, hT1, hoc1, heps, hn]
    have hpow : 3 ^ ((m + 1) / 2) * (3 ^ 44 * (2 * t + 1))
        = 3 ^ (44 + (m + 1) / 2) * (2 * t + 1) := by
      rw [pow_add]; ring
    rw [hpow]

end CollatzConjecture.PowerWindowArmIdentity
