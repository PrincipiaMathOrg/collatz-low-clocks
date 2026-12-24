import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage1
import Collatz.Community.Ledger.BPeelMergeStage2

/-! [lean-i] lean-d9e43b7b3385 stage6 BACKUP do-not-submit until
stages1,2 landed: mod-4 base cases toward the LTE input
v2 (3^d - 1) = 2 + v2 d for even d. What is proved here: for
odd d, 3^d = 3 mod 4 so (3^d - 1) / 2 is odd, i.e. the dyadic
decomposition of 3^d - 1 has exponent exactly 1; for even
d = 2e with e >= 1, 3^d = 1 mod 8 so 8 divides 3^d - 1, i.e.
the dyadic exponent is at least 3 when d is even and positive
(consistent with 2 + v2 d >= 3). The full LTE equality is NOT
proved here and remains an explicit later-stage input.
Abstract only; Gamma NOT established by this file.
mu0.52 paper+finite NOT Lean; mu0.525 do-not-cite. -/

namespace CollatzConjecture.BPeelMergeStage6

open CollatzConjecture.BPeelMergeStage2

theorem three_pow_odd_mod4 {d : ℕ} (hd : Odd d) :
    3 ^ d % 4 = 3 := by
  obtain ⟨j, rfl⟩ := hd
  rw [pow_succ, pow_mul]
  show (9 : ℕ) ^ j * 3 % 4 = 3
  have h9 : (9 : ℕ) ^ j % 4 = 1 := by
    induction j with
    | zero => rfl
    | succ j ih =>
        rw [pow_succ]
        omega
  omega

theorem three_pow_even_mod8 {e : ℕ} (he : 1 ≤ e) :
    3 ^ (2 * e) % 8 = 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
  have h : 3 ^ (2 * (j + 1)) = 9 * 9 ^ j := by
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_add, pow_mul]
    show (9 : ℕ) ^ j * 9 = 9 * 9 ^ j
    ring
  rw [h]
  have h9 : (9 : ℕ) ^ j % 8 = 1 := by
    clear h he
    induction j with
    | zero => rfl
    | succ j ih =>
        rw [pow_succ]
        omega
  simp [Nat.mul_mod, h9]

/-- Odd exponent: `3^d - 1 = 2 * m` with `m` odd, so by stage2
uniqueness the dyadic exponent of `3^d - 1` is exactly 1. -/
theorem three_pow_odd_sub_one {d : ℕ} (hd : Odd d) :
    ∃ m, Odd m ∧ 3 ^ d - 1 = 2 ^ 1 * m := by
  have hmod := three_pow_odd_mod4 hd
  have hpos : 0 < 3 ^ d := by positivity
  obtain ⟨a, ha⟩ : ∃ a, 3 ^ d = 4 * a + 3 := ⟨3 ^ d / 4, by omega⟩
  exact ⟨2 * a + 1, ⟨a, rfl⟩, by omega⟩

theorem three_pow_odd_dyadic_exp {d k m : ℕ} (hd : Odd d)
    (hm : Odd m) (h : 3 ^ d - 1 = 2 ^ k * m) : k = 1 := by
  obtain ⟨m', hm', h'⟩ := three_pow_odd_sub_one hd
  have hEq : 2 ^ k * m = 2 ^ 1 * m' := by rw [← h, h']
  exact (dyadic_unique hm hm' hEq).1

/-- Even positive exponent: `8 ∣ 3^d - 1`, so the dyadic
exponent is at least 3 (the `2 + v2 d` LTE value itself is a
later-stage input, not proved here). -/
theorem eight_dvd_three_pow_even_sub_one {e : ℕ} (he : 1 ≤ e) :
    8 ∣ 3 ^ (2 * e) - 1 := by
  have hmod := three_pow_even_mod8 he
  have hpos : 0 < 3 ^ (2 * e) := by positivity
  omega

theorem three_pow_even_dyadic_exp_ge {e k m : ℕ} (he : 1 ≤ e)
    (hm : Odd m) (h : 3 ^ (2 * e) - 1 = 2 ^ k * m) : 3 ≤ k := by
  by_contra hk
  push_neg at hk
  have h8 := eight_dvd_three_pow_even_sub_one he
  rw [h] at h8
  interval_cases k <;> obtain ⟨c, hc⟩ := h8 <;> obtain ⟨u, hu⟩ := hm <;> omega

end CollatzConjecture.BPeelMergeStage6
