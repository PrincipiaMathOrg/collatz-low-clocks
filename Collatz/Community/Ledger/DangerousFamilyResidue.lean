import Mathlib

namespace CollatzConjecture.DangerousFamilyResidue

/-- Dangerous-family exact arithmetic (thinking-k run39).
`V = (3^q + 5) / 8` for odd `q ≥ 5`; `bits V = Nat.log2 V + 1`. -/
def V (q : ℕ) : ℕ := (3 ^ q + 5) / 8

theorem eight_mul_V {q : ℕ} (hq : Odd q) : 8 * V q = 3 ^ q + 5 := by
  obtain ⟨k, rfl⟩ := hq
  have h : (3 : ℕ) ^ (2 * k + 1) % 8 = 3 := by
    rw [pow_succ, pow_mul]
    have : (3 : ℕ) ^ 2 % 8 = 1 := by norm_num
    rw [Nat.mul_mod, Nat.pow_mod, this]
    norm_num
  unfold V
  apply Nat.mul_div_cancel'
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, h]

theorem eight_mul_V_sub_five {q : ℕ} (hq : Odd q) : 8 * V q - 5 = 3 ^ q := by
  rw [eight_mul_V hq]
  exact Nat.add_sub_cancel _ _

theorem V_mod_81 {q : ℕ} (hq : Odd q) (h5 : 5 ≤ q) : V q % 81 = 31 := by
  have h := eight_mul_V hq
  have hdvd : 81 ∣ 3 ^ q := by
    have : (81 : ℕ) = 3 ^ 4 := by norm_num
    rw [this]
    exact pow_dvd_pow 3 (by omega)
  obtain ⟨t, ht⟩ := hdvd
  omega

theorem V_mod_3 {q : ℕ} (hq : Odd q) (h5 : 5 ≤ q) : V q % 3 = 1 := by
  have h := V_mod_81 hq h5
  omega

theorem bits_le {q : ℕ} (hq : Odd q) (h47 : q ≤ 47) :
    Nat.log2 (V q) + 1 + 4 + q ≤ 127 := by
  have h := eight_mul_V hq
  have hpow : (3 : ℕ) ^ q ≤ 3 ^ 47 := Nat.pow_le_pow_right (by norm_num) h47
  have hnum : (3 : ℕ) ^ 47 + 5 < 2 ^ 78 := by norm_num
  have hV : V q < 2 ^ 75 := by omega
  have hVpos : V q ≠ 0 := by
    intro hz
    rw [hz] at h
    simp at h
  have hlog : Nat.log2 (V q) < 75 := (Nat.log2_lt hVpos).mpr hV
  omega

theorem bits_ge {q : ℕ} (hq : Odd q) (h49 : 49 ≤ q) :
    128 ≤ Nat.log2 (V q) + 1 + 4 + q := by
  have h := eight_mul_V hq
  have hpow : (3 : ℕ) ^ 49 ≤ 3 ^ q := Nat.pow_le_pow_right (by norm_num) h49
  have hnum : (2 : ℕ) ^ 77 < 3 ^ 49 := by norm_num
  have hV : 2 ^ 74 ≤ V q := by omega
  have hlog : 74 ≤ Nat.log2 (V q) := Nat.le_log2 (by positivity) |>.mpr hV
  omega

theorem q_le_59 {q v : ℕ} (hq : Odd q) (h1 : 3 ^ q + 5 ≤ 8 * v)
    (h2 : v < 2 ^ 93) : q ≤ 59 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨k, hk⟩ := hq
  have h61 : 61 ≤ q := by omega
  have hpow : (3 : ℕ) ^ 61 ≤ 3 ^ q := Nat.pow_le_pow_right (by norm_num) h61
  have hnum : (2 : ℕ) ^ 96 < 3 ^ 61 := by norm_num
  omega

end CollatzConjecture.DangerousFamilyResidue
