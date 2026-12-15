import Mathlib

/-!
# Stopped-word exponents: size bound and first-difference parity (n-7b38a883ec)

For exponents `e : ℕ → ℕ` put `F e = ∑_{i<s} 3^i 2^{e_i}`.
* `two_pow_lt_of_lt_logb`: the real condition `e < log₂3 · n` gives `2^e < 3^n`.
* `e_ge`: a sequence strictly decreasing on `[0, s)` has `e_{s-1-m} ≥ m`.
* `F_lt`: if `2^{e_i} < 3^{s-1-i}` for all `i < s`, then `F e < s · 3^{s-1}`.
* `first_diff_parity`: if `F e ≡ F e' (mod 3^s)` and `i < s` is the first index where
  `e` and `e'` differ, then `e_i ≡ e'_i (mod 2)`. Injectivity is not claimed.
-/

namespace StoppedWordFBound

open Finset

/-- `F e = ∑_{i<s} 3^i 2^{e_i}`. -/
def F (s : ℕ) (e : ℕ → ℕ) : ℕ := ∑ i ∈ range s, 3 ^ i * 2 ^ e i

theorem two_pow_lt_of_lt_logb (e n : ℕ) (h : (e : ℝ) < Real.logb 2 3 * n) :
    2 ^ e < 3 ^ n := by
  have h1 : (2 : ℝ) ^ (e : ℝ) < (2 : ℝ) ^ (Real.logb 2 3 * n) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h
  rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
    Real.rpow_natCast, Real.rpow_natCast] at h1
  exact_mod_cast h1

theorem e_ge (s : ℕ) (e : ℕ → ℕ) (h : ∀ i, i + 1 < s → e (i + 1) < e i) :
    ∀ m, m < s → m ≤ e (s - 1 - m) := by
  intro m
  induction m with
  | zero => intro _; exact Nat.zero_le _
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    have h2 := h (s - 1 - (m + 1)) (by omega)
    have h3 : s - 1 - (m + 1) + 1 = s - 1 - m := by omega
    rw [h3] at h2
    omega

theorem F_lt (s : ℕ) (e : ℕ → ℕ) (hs : 0 < s)
    (hb : ∀ i, i < s → 2 ^ e i < 3 ^ (s - 1 - i)) :
    F s e < s * 3 ^ (s - 1) := by
  unfold F
  calc ∑ i ∈ range s, 3 ^ i * 2 ^ e i < ∑ _i ∈ range s, 3 ^ (s - 1) := by
        apply Finset.sum_lt_sum_of_nonempty
        · exact ⟨0, Finset.mem_range.mpr hs⟩
        · intro i hi
          have hi' := Finset.mem_range.mp hi
          have e1 : 3 ^ (s - 1) = 3 ^ i * 3 ^ (s - 1 - i) := by
            rw [← pow_add]; congr 1; omega
          rw [e1]
          exact Nat.mul_lt_mul_of_pos_left (hb i hi') (by positivity)
    _ = s * 3 ^ (s - 1) := by simp

theorem two_pow_sub_dvd_three (a b : ℕ) (h : (3 : ℤ) ∣ 2 ^ a - 2 ^ b) : a % 2 = b % 2 := by
  have hm : (2 : ℤ) ≡ -1 [ZMOD 3] := by decide
  have h1 : (2 : ℤ) ^ a - 2 ^ b ≡ (-1) ^ a - (-1) ^ b [ZMOD 3] :=
    Int.ModEq.sub (hm.pow a) (hm.pow b)
  have key : (3 : ℤ) ∣ (-1) ^ a - (-1) ^ b :=
    Int.modEq_zero_iff_dvd.mp (h1.symm.trans (Int.modEq_zero_iff_dvd.mpr h))
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
  · rw [Nat.even_iff] at ha hb; omega
  · exfalso; rw [ha.neg_one_pow, hb.neg_one_pow] at key; omega
  · exfalso; rw [ha.neg_one_pow, hb.neg_one_pow] at key; omega
  · rw [Nat.odd_iff] at ha hb; omega

/-- The `k`-th term of `F e - F e'`. -/
def D (e e' : ℕ → ℕ) (k : ℕ) : ℤ := 3 ^ k * (2 ^ e k - 2 ^ e' k)

theorem first_diff_parity (s i : ℕ) (e e' : ℕ → ℕ) (hi : i < s)
    (hpre : ∀ k, k < i → e k = e' k) (hF : F s e ≡ F s e' [MOD 3 ^ s]) :
    e i % 2 = e' i % 2 := by
  have hsum : ((F s e : ℕ) : ℤ) - F s e' = ∑ k ∈ range s, D e e' k := by
    unfold F D
    push_cast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hdvd : (3 : ℤ) ^ s ∣ (F s e : ℤ) - F s e' := by
    have := Nat.modEq_iff_dvd.mp hF.symm
    push_cast at this
    exact this
  have hall : (3 : ℤ) ^ (i + 1) ∣ ∑ k ∈ range s, D e e' k := by
    rw [← hsum]
    exact (pow_dvd_pow 3 (by omega)).trans hdvd
  have hrest : (3 : ℤ) ^ (i + 1) ∣ ∑ k ∈ (range s).erase i, D e e' k := by
    apply Finset.dvd_sum
    intro k hk
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · unfold D
      rw [hpre k hlt, sub_self, mul_zero]
      exact dvd_zero _
    · unfold D
      exact Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) _
  have hsplit := Finset.add_sum_erase (range s) (D e e') (Finset.mem_range.mpr hi)
  have hi1 : (3 : ℤ) ^ (i + 1) ∣ D e e' i := by
    have e1 : D e e' i = ∑ k ∈ range s, D e e' k - ∑ k ∈ (range s).erase i, D e e' k := by
      rw [← hsplit]; ring
    rw [e1]
    exact dvd_sub hall hrest
  have h3 : (3 : ℤ) ∣ 2 ^ e i - 2 ^ e' i := by
    unfold D at hi1
    rw [pow_succ] at hi1
    exact (mul_dvd_mul_iff_left (by positivity : (3 : ℤ) ^ i ≠ 0)).mp hi1
  exact two_pow_sub_dvd_three _ _ h3

end StoppedWordFBound
