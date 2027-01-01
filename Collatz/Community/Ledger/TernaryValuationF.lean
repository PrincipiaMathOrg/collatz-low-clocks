import Mathlib

/-!
# When `3 ∣ F` for `F = 2^{e₂} 3^{max(e₃,0)} - 3^{max(-e₃,0)}` (C3 shortfall notes)

For `e₂ : ℕ`, `e₃ : ℤ`:

* `three_dvd_iff`: `3 ∣ F ↔ e₃ = 0 ∧ Even e₂` (then `F = 2^{e₂} - 1`, which is `0` at `e₂ = 0`);
* `padicValNat_four_pow_sub_one` (lifting the exponent): `v₃(4^k - 1) = 1 + v₃(k)` for `k ≠ 0`,
  so for `e₃ = 0` and even nonzero `e₂ = 2k`, `v₃(F) = 1 + v₃(e₂/2)`.
-/

namespace CollatzConjecture.TernaryValuationF


/-- `F = 2^{e₂} 3^{max(e₃,0)} - 3^{max(-e₃,0)}`. -/
def F (e₂ : ℕ) (e₃ : ℤ) : ℤ := 2 ^ e₂ * 3 ^ (max e₃ 0).toNat - 3 ^ (max (-e₃) 0).toNat

theorem two_pow_mod_three (n : ℕ) : (2 : ℤ) ^ n % 3 = if Even n then 1 else 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Int.mul_emod, ih]
    by_cases h : Even n
    · rw [ite_cond_eq_true _ _ (eq_true h),
        ite_cond_eq_false _ _ (eq_false (by rw [Nat.even_add_one]; exact not_not.2 h))]; norm_num
    · rw [ite_cond_eq_false _ _ (eq_false h),
        ite_cond_eq_true _ _ (eq_true (by rw [Nat.even_add_one]; exact h))]; norm_num

theorem three_dvd_iff (e₂ : ℕ) (e₃ : ℤ) : (3 : ℤ) ∣ F e₂ e₃ ↔ e₃ = 0 ∧ Even e₂ := by
  unfold F
  rw [Int.dvd_iff_emod_eq_zero]
  rcases lt_trichotomy e₃ 0 with h | h | h
  · -- `F = 2^{e₂} - 3^{-e₃}`
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (max (-e₃) 0).toNat = k + 1 := ⟨(-e₃).toNat - 1, by omega⟩
    rw [show (max e₃ 0).toNat = 0 by omega, hk, pow_zero, mul_one, pow_succ, Int.sub_emod,
      Int.mul_emod_left, sub_zero, Int.emod_emod_of_dvd _ (by norm_num), two_pow_mod_three]
    constructor
    · intro h'; split_ifs at h' <;> omega
    · rintro ⟨h', _⟩; omega
  · subst h
    simp only [max_self, Int.toNat_zero, neg_zero, pow_zero, mul_one, true_and]
    rw [Int.sub_emod, two_pow_mod_three]
    split_ifs with he <;> simp [he]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (max e₃ 0).toNat = k + 1 := ⟨e₃.toNat - 1, by omega⟩
    rw [show (max (-e₃) 0).toNat = 0 by omega, hk, pow_zero, pow_succ, ← mul_assoc,
      Int.sub_emod, Int.mul_emod_left]
    constructor
    · intro h'; norm_num at h'
    · rintro ⟨h', _⟩; omega

/-- Lifting the exponent: `v₃(4^k - 1) = 1 + v₃(k)` for `k ≠ 0`. -/
theorem padicValNat_four_pow_sub_one {k : ℕ} (hk : k ≠ 0) :
    padicValNat 3 (4 ^ k - 1) = 1 + padicValNat 3 k := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := Nat.multiplicity_pow_sub_pow (p := 3) (x := 4) (y := 1) (by decide) (by norm_num)
    (by norm_num) (by norm_num) hk
  rw [one_pow] at h
  rw [Nat.padicValNat_def, Nat.padicValNat_def, h]
  congr 1
  exact padicValNat.self (p := 3) (by norm_num)

end CollatzConjecture.TernaryValuationF
