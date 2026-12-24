import Mathlib

namespace JoinClockBound

/-- Auxiliary: `3 * 2^k ≤ 2 * 3^k` for `k ≥ 1`. -/
theorem three_mul_two_pow_le (k : ℕ) (hk : 1 ≤ k) :
    3 * 2 ^ k ≤ 2 * 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 3 * 2 ^ (n + 1) = 2 * (3 * 2 ^ n) := by ring
    have h2 : 2 * 3 ^ (n + 1) = 3 * (2 * 3 ^ n) := by ring
    rw [h1, h2]
    have hpos : 0 ≤ 2 * 3 ^ n := by positivity
    nlinarith [ih, hpos]

/-- The coefficient `3^a * 2^k - 3^b` is odd, hence nonzero, for
`k ≥ 1`: even minus odd. -/
theorem coeff_ne_zero (a b k : ℕ) (hk : 1 ≤ k) :
    (3 : ℤ) ^ a * 2 ^ k - 3 ^ b ≠ 0 := by
  have heven : Even ((3 : ℤ) ^ a * 2 ^ k) := by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    rw [hm, pow_succ]
    refine ⟨3 ^ a * 2 ^ m, by ring⟩
  have hodd : Odd ((3 : ℤ) ^ b) := Odd.pow (by decide)
  have hodd' : Odd ((3 : ℤ) ^ a * 2 ^ k - 3 ^ b) := heven.sub_odd hodd
  obtain ⟨m, hm⟩ := hodd'
  intro h
  rw [h] at hm
  omega

/-- Sharpened non-identity join clock bound, abstract form.
No Step/S-membership is claimed. -/
theorem join_clock_bound
    (p q a b : ℕ) (B D u : ℤ)
    (hB : |B| ≤ 3 ^ p) (hD : |D| ≤ 3 ^ q)
    (heq : (3 ^ a * u + B) * 2 ^ q = (3 ^ b * u + D) * 2 ^ p)
    (hni : ¬ (a = b ∧ p = q)) :
    (p < q → |u| ≤ 3 ^ q + 3 ^ p * 2 ^ (q - p)) ∧
    (q < p → |u| ≤ 3 ^ p + 3 ^ q * 2 ^ (p - q)) ∧
    (p = q → |u| ≤ 3 ^ p) := by
  -- Case p < q: cancel 2^p, coefficient of u is odd.
  have case_lt : p < q → |u| ≤ 3 ^ q + 3 ^ p * 2 ^ (q - p) := by
    intro hpq
    have hq : q = p + (q - p) := by omega
    have heq2 : (3 ^ a * u + B) * 2 ^ (q - p) = 3 ^ b * u + D := by
      have h := heq
      conv_lhs at h => rw [hq, pow_add]
      have h2p : ((2 : ℤ) ^ p) ≠ 0 := by positivity
      have : ((3 ^ a * u + B) * 2 ^ (q - p)) * 2 ^ p =
          (3 ^ b * u + D) * 2 ^ p := by
        rw [← h]; ring
      exact mul_right_cancel₀ h2p this
    have hcoeff : ((3 : ℤ) ^ a * 2 ^ (q - p) - 3 ^ b) * u =
        D - B * 2 ^ (q - p) := by
      have h := heq2
      ring_nf at h ⊢
      linarith [h]
    have hne := coeff_ne_zero a b (q - p) (by omega)
    have h1 : (1 : ℤ) ≤ |(3 : ℤ) ^ a * 2 ^ (q - p) - 3 ^ b| :=
      by have := abs_pos.mpr hne; omega
    have hle : |u| ≤ |D - B * 2 ^ (q - p)| := by
      rw [← hcoeff, abs_mul]
      have hu : (0 : ℤ) ≤ |u| := abs_nonneg u
      nlinarith [h1, hu]
    refine le_trans hle ?_
    refine le_trans (abs_sub _ _) ?_
    rw [abs_mul]
    have h2abs : |(2 : ℤ) ^ (q - p)| = 2 ^ (q - p) := by
      rw [abs_of_nonneg (by positivity)]
    rw [h2abs]
    have hB' : |B| * 2 ^ (q - p) ≤ 3 ^ p * 2 ^ (q - p) :=
      mul_le_mul_of_nonneg_right hB (by positivity)
    linarith [hD, hB']
  -- Case q < p: symmetric, swapping the roles.
  have case_gt : q < p → |u| ≤ 3 ^ p + 3 ^ q * 2 ^ (p - q) := by
    intro hqp
    have hp : p = q + (p - q) := by omega
    have heq2 : (3 ^ b * u + D) * 2 ^ (p - q) = 3 ^ a * u + B := by
      have h := heq
      conv_rhs at h => rw [hp, pow_add]
      have h2q : ((2 : ℤ) ^ q) ≠ 0 := by positivity
      have : ((3 ^ b * u + D) * 2 ^ (p - q)) * 2 ^ q =
          (3 ^ a * u + B) * 2 ^ q := by
        linear_combination -h
      exact mul_right_cancel₀ h2q this
    have hcoeff : ((3 : ℤ) ^ b * 2 ^ (p - q) - 3 ^ a) * u =
        B - D * 2 ^ (p - q) := by
      have h := heq2
      ring_nf at h ⊢
      linarith [h]
    have hne := coeff_ne_zero b a (p - q) (by omega)
    have h1 : (1 : ℤ) ≤ |(3 : ℤ) ^ b * 2 ^ (p - q) - 3 ^ a| :=
      by have := abs_pos.mpr hne; omega
    have hle : |u| ≤ |B - D * 2 ^ (p - q)| := by
      rw [← hcoeff, abs_mul]
      have hu : (0 : ℤ) ≤ |u| := abs_nonneg u
      nlinarith [h1, hu]
    refine le_trans hle ?_
    refine le_trans (abs_sub _ _) ?_
    rw [abs_mul]
    have h2abs : |(2 : ℤ) ^ (p - q)| = 2 ^ (p - q) := by
      rw [abs_of_nonneg (by positivity)]
    rw [h2abs]
    have hD' : |D| * 2 ^ (p - q) ≤ 3 ^ q * 2 ^ (p - q) :=
      mul_le_mul_of_nonneg_right hD (by positivity)
    linarith [hB, hD']
  -- Case p = q: then a ≠ b and |3^a - 3^b| ≥ 2.
  have case_eq : p = q → |u| ≤ 3 ^ p := by
    intro hpq
    have hab : a ≠ b := fun h => hni ⟨h, hpq⟩
    have heq2 : 3 ^ a * u + B = 3 ^ b * u + D := by
      have h := heq
      rw [← hpq] at h
      have h2p : ((2 : ℤ) ^ p) ≠ 0 := by positivity
      exact mul_right_cancel₀ h2p h
    have hcoeff : ((3 : ℤ) ^ a - 3 ^ b) * u = D - B := by
      have h := heq2
      ring_nf at h ⊢
      linarith [h]
    have hne : (3 : ℤ) ^ a - 3 ^ b ≠ 0 := by
      intro h
      have hpow : (3 : ℤ) ^ a = 3 ^ b := by linarith [h]
      have hpowN : 3 ^ a = 3 ^ b := by exact_mod_cast hpow
      exact hab (Nat.pow_right_injective (by norm_num) hpowN)
    have heven : Even ((3 : ℤ) ^ a - 3 ^ b) :=
      (Odd.pow (by decide : Odd (3 : ℤ))).sub_odd (Odd.pow (by decide))
    have h2 : (2 : ℤ) ≤ |(3 : ℤ) ^ a - 3 ^ b| := by
      obtain ⟨k, hk⟩ := heven
      have hk0 : k ≠ 0 := by
        intro hk0
        apply hne
        rw [hk, hk0]
        norm_num
      have : |(3 : ℤ) ^ a - 3 ^ b| = 2 * |k| := by
        rw [hk]
        have : k + k = 2 * k := by ring
        rw [this, abs_mul]
        norm_num
      rw [this]
      have h1 : (1 : ℤ) ≤ |k| := by have := abs_pos.mpr hk0; omega
      linarith [h1]
    have hle : 2 * |u| ≤ |D - B| := by
      rw [← hcoeff, abs_mul]
      have hu : (0 : ℤ) ≤ |u| := abs_nonneg u
      nlinarith [h2, hu]
    have hDB : |D - B| ≤ 3 ^ q + 3 ^ p :=
      le_trans (abs_sub _ _) (by linarith [hD, hB])
    rw [← hpq] at hDB
    linarith [hle, hDB]
  exact ⟨case_lt, case_gt, case_eq⟩

/-- Corollary: with `P = max p q ≥ 1`, `3 * |u| ≤ 5 * 3 ^ P`,
i.e. `|u| ≤ 5 * 3 ^ (P - 1)`.  Base 3, not 6. -/
theorem join_clock_corollary
    (p q a b : ℕ) (B D u : ℤ)
    (hB : |B| ≤ 3 ^ p) (hD : |D| ≤ 3 ^ q)
    (heq : (3 ^ a * u + B) * 2 ^ q = (3 ^ b * u + D) * 2 ^ p)
    (hni : ¬ (a = b ∧ p = q))
    (hP : 1 ≤ max p q) :
    3 * |u| ≤ 5 * 3 ^ (max p q) := by
  obtain ⟨hlt, hgt, heq'⟩ := join_clock_bound p q a b B D u hB hD heq hni
  rcases lt_trichotomy p q with h | h | h
  · have hmax : max p q = q := max_eq_right h.le
    rw [hmax]
    have hb := hlt h
    have hk : (3 : ℤ) * 2 ^ (q - p) ≤ 2 * 3 ^ (q - p) := by
      exact_mod_cast three_mul_two_pow_le (q - p) (by omega)
    have h3p : (0 : ℤ) ≤ 3 ^ p := by positivity
    have hmul : (3 : ℤ) ^ p * ((3 : ℤ) * 2 ^ (q - p)) ≤ (3 : ℤ) ^ p * (2 * 3 ^ (q - p)) :=
      mul_le_mul_of_nonneg_left hk h3p
    have hpow : (3 : ℤ) ^ p * 3 ^ (q - p) = 3 ^ q := by
      rw [← pow_add]
      congr 1
      omega
    nlinarith [hb, hmul, hpow]
  · have hmax : max p q = p := max_eq_left (by omega)
    rw [hmax]
    have hb := heq' h
    have h3p : (0 : ℤ) ≤ 3 ^ p := by positivity
    nlinarith [hb, h3p]
  · have hmax : max p q = p := max_eq_left h.le
    rw [hmax]
    have hb := hgt h
    have hk : (3 : ℤ) * 2 ^ (p - q) ≤ 2 * 3 ^ (p - q) := by
      exact_mod_cast three_mul_two_pow_le (p - q) (by omega)
    have h3q : (0 : ℤ) ≤ 3 ^ q := by positivity
    have hmul : (3 : ℤ) ^ q * ((3 : ℤ) * 2 ^ (p - q)) ≤ (3 : ℤ) ^ q * (2 * 3 ^ (p - q)) :=
      mul_le_mul_of_nonneg_left hk h3q
    have hpow : (3 : ℤ) ^ q * 3 ^ (p - q) = 3 ^ p := by
      rw [← pow_add]
      congr 1
      omega
    nlinarith [hb, hmul, hpow]

end JoinClockBound
