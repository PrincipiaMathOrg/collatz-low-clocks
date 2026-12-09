import Mathlib
import Collatz.Ledger.CycleFormula
import Collatz.Community.Ledger.MerleTwoLogBound

/-!
# The word family `1^a 2^b` has no integral cycle root except the fixed point 1

For the exponent word `w = 1^a 2^b` (`a` steps `x ↦ (3x+1)/2` followed by `b` steps
`x ↦ (3x+1)/4`) the word numerator is `D + 2 * 3^b * (3^a - 2^a)` with
`D = 2^(a+2b) - 3^(a+b)`.  Hence an integral root with `a ≥ 1` forces `D ∣ 3^a - 2^a` and
`D ∣ 4^b - 3^b`, so `0 < (a+2b) log 2 - (a+b) log 3 < min (3^(-b), 2^(1-a))`.  This contradicts
the two-logarithm lower bounds of the ledger (`Logs23.bridge_gap_thm`, `Logs23.two_log_lower_thm`,
ported from Eric Merle's Logs23 development) outside the box `a < 338`, `b < 212`, and the box is
checked by kernel computation.  The same holds for every rotation of the word.

The number of exponents `≥ 2` in the word is `b`, which is unbounded in the family; the result
uses no convergence hypothesis.  It is a two-parameter family only: the route step
`cycleRoot_eq_one_of_integral_long_word` needs every word.
-/

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 2000

namespace CollatzConjecture
namespace OnesThenTwos

open List

/-- Numerator of the word `1^a`: `3^a - 2^a`. -/
theorem wordNumerator_ones (a : ℕ) : wordNumerator (replicate a 1) + 2 ^ a = 3 ^ a := by
  induction a with
  | zero => simp [wordNumerator]
  | succ a ih =>
    simp only [replicate_succ, wordNumerator, length_replicate, pow_one]
    rw [pow_succ, pow_succ]
    omega

/-- Numerator of the word `2^b`: `4^b - 3^b`. -/
theorem wordNumerator_twos (b : ℕ) : wordNumerator (replicate b 2) + 3 ^ b = 4 ^ b := by
  induction b with
  | zero => simp [wordNumerator]
  | succ b ih =>
    simp only [replicate_succ, wordNumerator, length_replicate]
    have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
    rw [h4, pow_succ, pow_succ]
    omega

theorem sum_word (a b : ℕ) : (replicate a 1 ++ replicate b 2).sum = a + 2 * b := by
  rw [sum_append, sum_replicate, sum_replicate, smul_eq_mul, smul_eq_mul]
  omega

theorem length_word (a b : ℕ) : (replicate a 1 ++ replicate b 2).length = a + b := by
  simp

/-- The numerator of `1^a 2^b` is `3^b * (3^a - 2^a) + 2^a * (4^b - 3^b)`. -/
theorem wordNumerator_word' (a b : ℕ) :
    wordNumerator (replicate a 1 ++ replicate b 2) =
      3 ^ b * wordNumerator (replicate a 1) + 2 ^ a * wordNumerator (replicate b 2) := by
  rw [wordNumerator_append, length_replicate, sum_replicate, smul_eq_mul, mul_one]

/-- The numerator of `1^a 2^b` is `D + 2 * 3^b * (3^a - 2^a)`. -/
theorem wordNumerator_word (a b : ℕ) :
    wordNumerator (replicate a 1 ++ replicate b 2) + 3 ^ (a + b) =
      2 ^ (a + 2 * b) + 2 * 3 ^ b * wordNumerator (replicate a 1) := by
  have h1 := wordNumerator_ones a
  have h2 := wordNumerator_twos b
  have h4 : (2 : ℕ) ^ (2 * b) = 4 ^ b := by rw [pow_mul]; norm_num
  have e1 : 3 ^ (a + b) = 3 ^ a * 3 ^ b := pow_add 3 a b
  have e2 : 2 ^ (a + 2 * b) = 2 ^ a * 4 ^ b := by rw [pow_add, h4]
  rw [wordNumerator_word', e1, e2, ← h1, ← h2]
  ring

/-- An upper bound for a positive linear form from a multiplicative comparison. -/
theorem lam_lt_of (s k : ℕ) (t : ℝ) (ht : 0 ≤ t) (h : (2 : ℝ) ^ s < 3 ^ k * (1 + t)) :
    (s : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 < t := by
  have h0 : (0 : ℝ) < 1 + t := by linarith
  have h1 : Real.log ((2 : ℝ) ^ s) < Real.log (3 ^ k * (1 + t)) :=
    Real.log_lt_log (by positivity) h
  rw [Real.log_mul (by positivity) h0.ne', Real.log_pow, Real.log_pow] at h1
  have h2 : Real.log (1 + t) ≤ t := by
    have := Real.log_le_sub_one_of_pos h0
    linarith
  linarith

/-- The finite box. -/
theorem box : ∀ a < 338, 0 < a → ∀ b < 212, 3 ^ (a + b) < 2 ^ (a + 2 * b) →
    3 ^ (a + b) + 3 ^ a < 2 ^ (a + 2 * b) + 2 ^ a := by
  decide +kernel

/-- No power of two is that close to a power of three. -/
theorem no_close_powers (a b : ℕ) (ha : 0 < a)
    (h1 : 3 ^ (a + b) < 2 ^ (a + 2 * b))
    (h2 : 2 ^ (a + 2 * b) + 2 ^ a ≤ 3 ^ (a + b) + 3 ^ a)
    (h3 : 2 ^ (a + 2 * b) + 3 ^ b ≤ 3 ^ (a + b) + 4 ^ b) : False := by
  have hbox : a < 338 → b < 212 → False := fun ha' hb =>
    absurd h2 (not_le.mpr (box a ha' ha b hb h1))
  obtain ⟨s, hs⟩ : ∃ s, s = a + 2 * b := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = a + b := ⟨_, rfl⟩
  rw [← hs, ← hk] at h1 h2 h3
  have r1 : (3 : ℝ) ^ k < 2 ^ s := by exact_mod_cast h1
  have r2 : (2 : ℝ) ^ s + 2 ^ a ≤ 3 ^ k + 3 ^ a := by exact_mod_cast h2
  have r3 : (2 : ℝ) ^ s + 3 ^ b ≤ 3 ^ k + 4 ^ b := by exact_mod_cast h3
  have p2a : (0 : ℝ) < 2 ^ a := by positivity
  have p3a : (0 : ℝ) < 3 ^ a := by positivity
  have p3b : (0 : ℝ) < 3 ^ b := by positivity
  have p3k : (0 : ℝ) < 3 ^ k := by positivity
  have e3 : (3 : ℝ) ^ k = 3 ^ a * 3 ^ b := by rw [hk, pow_add]
  have e2 : (2 : ℝ) ^ s = 2 ^ a * 4 ^ b := by
    rw [hs, pow_add, pow_mul]; norm_num
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 ^ (a - 1) := ⟨_, rfl⟩
  have pP : 0 < P := by rw [hP]; positivity
  have e2a : (2 : ℝ) ^ a = 2 * P := by
    rw [hP, ← pow_succ']; congr 1; omega
  have hpos : 0 < (s : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
    have h := Real.log_lt_log p3k r1
    rw [Real.log_pow, Real.log_pow] at h
    linarith
  -- first upper bound
  have hU1 : (s : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 < 1 / 3 ^ b := by
    apply lam_lt_of s k (1 / 3 ^ b) (one_div_pos.mpr p3b).le
    have hinv : (3 : ℝ) ^ b * (1 / 3 ^ b) = 1 := mul_one_div_cancel p3b.ne'
    have : (3 : ℝ) ^ k * (1 + 1 / 3 ^ b) = 3 ^ k + 3 ^ a := by
      rw [e3]; linear_combination (3 : ℝ) ^ a * hinv
    rw [this]
    linarith
  -- second upper bound
  have hlt2 : (2 : ℝ) ^ s < 2 * 3 ^ k := by
    have h31 : (1 : ℝ) ≤ 3 ^ b := one_le_pow₀ (by norm_num)
    have : (3 : ℝ) ^ a ≤ 3 ^ k := by
      rw [e3]; nlinarith
    linarith
  have hU2 : (s : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 < 1 / P := by
    apply lam_lt_of s k (1 / P) (one_div_pos.mpr pP).le
    have e2' : (2 : ℝ) ^ s = 2 * (4 ^ b * P) := by rw [e2, e2a]; ring
    have h5 : (4 : ℝ) ^ b * P < 3 ^ k := by linarith
    have h6 : (4 : ℝ) ^ b < 3 ^ k * (1 / P) := by
      have e : (4 : ℝ) ^ b = (4 ^ b * P) * (1 / P) := by
        rw [mul_assoc, mul_one_div_cancel pP.ne', mul_one]
      rw [e]
      exact mul_lt_mul_of_pos_right h5 (one_div_pos.mpr pP)
    rw [mul_add, mul_one]
    linarith
  generalize hΛ : (s : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 = Λ at hpos hU1 hU2
  have hk0 : 0 < k := by omega
  by_cases hsmall : k < Logs23.qBr'
  · -- the finite range of the two-log bound
    have hg := Logs23.bridge_gap_thm k (s : ℤ) hk0 hsmall
    have hv := Logs23.bridge_value_thm
    have hlow : (1 : ℝ) / 10 ^ 101 ≤ |((s : ℤ) : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| :=
      le_trans hv hg
    rw [Int.cast_natCast, hΛ, abs_of_pos hpos] at hlow
    -- big literal powers are kept in `ℕ`, behind the variable `m`
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 10 ^ 101 := ⟨_, rfl⟩
    have hmpos : 0 < m := by rw [hm]; norm_num
    have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
    have hEm : (10 : ℝ) ^ 101 = (m : ℝ) := by rw [hm]; norm_num
    rw [hEm] at hlow
    have hb : b < 212 := by
      by_contra hcon
      rw [not_lt] at hcon
      have h6 : 3 ^ 212 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hcon
      have h7 : m < 3 ^ 212 := by rw [hm]; norm_num
      have h9 : m < 3 ^ b := Nat.lt_of_lt_of_le h7 h6
      have h9r : (m : ℝ) < 3 ^ b := by exact_mod_cast h9
      have h8 : (1 : ℝ) / 3 ^ b < 1 / m := one_div_lt_one_div_of_lt hmr h9r
      linarith
    have ha' : a < 338 := by
      by_contra hcon
      rw [not_lt] at hcon
      have h6 : 2 ^ 337 ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h7 : m < 2 ^ 337 := by rw [hm]; norm_num
      have h9 : m < 2 ^ (a - 1) := Nat.lt_of_lt_of_le h7 h6
      have h9r : (m : ℝ) < P := by rw [hP]; exact_mod_cast h9
      have h8 : (1 : ℝ) / P < 1 / m := one_div_lt_one_div_of_lt hmr h9r
      linarith
    exact hbox ha' hb
  · -- the asymptotic range
    rw [not_lt] at hsmall
    have hq : 2 ^ 334 ≤ Logs23.qBr' := by unfold Logs23.qBr'; decide +kernel
    have hk334 : 2 ^ 334 ≤ k := hq.trans hsmall
    have hlow := Logs23.two_log_lower_thm s k hk334
    rw [hΛ, abs_of_pos hpos] at hlow
    obtain ⟨ν, hν⟩ : ∃ ν, ν = Nat.log 2 k + 1 := ⟨_, rfl⟩
    rw [← hν] at hlow
    have hν335 : 335 ≤ ν := by
      have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hk334
      omega
    have hge : 2 ^ (ν - 1) ≤ k := by
      have := Nat.pow_log_le_self 2 hk0.ne'
      rwa [show ν - 1 = Nat.log 2 k by omega]
    -- the larger of `a - 1`, `b`
    obtain ⟨c, hc, hΛc⟩ : ∃ c : ℕ, k ≤ 2 * c + 2 ∧ Λ < 1 / 2 ^ c := by
      by_cases hab : b ≤ a
      · refine ⟨a - 1, by omega, ?_⟩
        rw [← hP]; exact hU2
      · refine ⟨b, by omega, lt_of_lt_of_le hU1 ?_⟩
        have h23 : (2 : ℝ) ^ b ≤ 3 ^ b := pow_le_pow_left₀ (by norm_num) (by norm_num) b
        have p2b : (0 : ℝ) < 2 ^ b := by positivity
        exact one_div_le_one_div_of_le p2b h23
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 10 ^ 12 * (ν : ℝ) ^ 5 := ⟨_, rfl⟩
    rw [← hX] at hlow
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 2 ^ (ν - 3) := ⟨_, rfl⟩
    have hpowr : X ≤ Y := by
      have := Logs23.pow5_le_two_pow hν335
      rw [hX, hY]
      exact_mod_cast this
    have hY2 : (2 : ℝ) ≤ Y := by
      have : (2 : ℝ) ^ 1 ≤ 2 ^ (ν - 3) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [hY]; linarith
    have hcY : 2 * Y - 1 ≤ (c : ℝ) := by
      have h4 : (2 : ℝ) ^ (ν - 1) = 4 * Y := by
        rw [hY, show ν - 1 = (ν - 3) + 2 by omega, pow_add]; ring
      have h5 : (2 : ℝ) ^ (ν - 1) ≤ k := by exact_mod_cast hge
      have h6 : (k : ℝ) ≤ 2 * c + 2 := by exact_mod_cast hc
      linarith
    have hlog2 := Real.log_two_gt_d9
    have hXc : X ≤ (c : ℝ) * Real.log 2 := by
      have h8 : (2 * Y - 1) * 0.6931 ≤ (2 * Y - 1) * Real.log 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h9 : (2 * Y - 1) * Real.log 2 ≤ (c : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hcY (by linarith)
      linarith
    have hexp : Real.exp X ≤ 2 ^ c := by
      calc Real.exp X ≤ Real.exp ((c : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hXc
        _ = 2 ^ c := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have p2c : (0 : ℝ) < 2 ^ c := by positivity
    have e1 : Real.exp (-X) * Real.exp X = 1 := by
      rw [← Real.exp_add]; simp
    have e2' : Real.exp (-X) * Real.exp X ≤ Λ * Real.exp X :=
      mul_le_mul_of_nonneg_right hlow (Real.exp_pos X).le
    have e3' : Λ * Real.exp X < (1 / 2 ^ c) * 2 ^ c :=
      mul_lt_mul hΛc hexp (Real.exp_pos X) (one_div_pos.mpr p2c).le
    have e4 : ((1 : ℝ) / 2 ^ c) * 2 ^ c = 1 := one_div_mul_cancel p2c.ne'
    linarith

/-- The cycle denominator of `1^a 2^b` as a natural number. -/
theorem den_add (a b : ℕ) (hd : 0 < cycleDenominator (replicate a 1 ++ replicate b 2)) :
    cycleDenominatorNat (replicate a 1 ++ replicate b 2) + 3 ^ (a + b) = 2 ^ (a + 2 * b) := by
  have h := cycleDenominatorNat_add _ hd
  rwa [sum_word, length_word] at h

/-- For `a ≥ 1` the root of `1^a 2^b` is not an integer. -/
theorem den_ne_one (a b : ℕ) (ha : 0 < a)
    (hd : 0 < cycleDenominator (replicate a 1 ++ replicate b 2)) :
    (cycleRoot (replicate a 1 ++ replicate b 2)).den ≠ 1 := by
  intro hden
  have hdvd := (cycleRoot_den_eq_one_iff_dvd _ hd).mp hden
  set D := cycleDenominatorNat (replicate a 1 ++ replicate b 2) with hD
  have hadd : D + 3 ^ (a + b) = 2 ^ (a + 2 * b) := den_add a b hd
  have hc2 : Nat.Coprime 2 D := cycleDenominatorNat_coprime_two _ hd
  have hc3 : Nat.Coprime 3 D := cycleDenominatorNat_coprime_three _ hd
  have hN1 := wordNumerator_word a b
  have hN2 := wordNumerator_word' a b
  have h1 := wordNumerator_ones a
  have h2 := wordNumerator_twos b
  set N := wordNumerator (replicate a 1 ++ replicate b 2) with hN
  set Na := wordNumerator (replicate a 1) with hNa
  set Mb := wordNumerator (replicate b 2) with hMb
  -- `N = D + 2 * 3^b * Na`
  have hNeq : N = D + 2 * 3 ^ b * Na := by
    have : N + 3 ^ (a + b) = (D + 2 * 3 ^ b * Na) + 3 ^ (a + b) := by
      rw [hN1, ← hadd]; ring
    exact Nat.add_right_cancel this
  have hd1 : D ∣ 2 * 3 ^ b * Na := by
    have : D ∣ D + 2 * 3 ^ b * Na := by rw [← hNeq]; exact hdvd
    exact (Nat.dvd_add_right (dvd_refl D)).mp this
  have hcop1 : Nat.Coprime D (2 * 3 ^ b) :=
    (hc2.symm).mul_right ((hc3.symm).pow_right b)
  have hdNa : D ∣ Na := (Nat.Coprime.dvd_mul_left hcop1).mp hd1
  -- `D ∣ 2^a * Mb`
  have hd2 : D ∣ 2 ^ a * Mb := by
    have h3 : D ∣ 3 ^ b * Na := Dvd.dvd.mul_left hdNa _
    have : D ∣ 3 ^ b * Na + 2 ^ a * Mb := by rw [← hN2]; exact hdvd
    exact (Nat.dvd_add_right h3).mp this
  have hcop2 : Nat.Coprime D (2 ^ a) := (hc2.symm).pow_right a
  have hdMb : D ∣ Mb := (Nat.Coprime.dvd_mul_left hcop2).mp hd2
  have h23 : 2 ^ a < 3 ^ a := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have hNapos : 0 < Na := by omega
  have hle1 : D ≤ Na := Nat.le_of_dvd hNapos hdNa
  have hDpos : 0 < D := Nat.pos_of_dvd_of_pos hdNa hNapos
  have hpos : 3 ^ (a + b) < 2 ^ (a + 2 * b) := by omega
  -- `b ≥ 1`
  have hb : 0 < b := by
    by_contra hb0
    have hb' : b = 0 := by omega
    have hpos' := hpos
    rw [hb'] at hpos'
    simp only [mul_zero, add_zero] at hpos'
    omega
  have h34 : 3 ^ b < 4 ^ b := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have hMbpos : 0 < Mb := by omega
  have hle2 : D ≤ Mb := Nat.le_of_dvd hMbpos hdMb
  exact no_close_powers a b ha hpos (by omega) (by omega)

/-- The word `2^b` has root 1. -/
theorem cycleRoot_twos (b : ℕ) (hd : 0 < cycleDenominator (replicate b 2)) :
    cycleRoot (replicate b 2) = 1 := by
  have hdq : (cycleDenominator (replicate b 2) : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have h2 : ((wordNumerator (replicate b 2) : ℕ) : ℚ) + 3 ^ b = 4 ^ b := by
    exact_mod_cast wordNumerator_twos b
  have h4 : (2 : ℚ) ^ (b * 2) = 4 ^ b := by rw [pow_mul']; norm_num
  rw [cycleRoot, div_eq_one_iff_eq hdq]
  simp only [cycleDenominator, sum_replicate, smul_eq_mul, length_replicate]
  push_cast
  rw [h4]
  linarith

/-- The route statement on the family: an integral root of `1^a 2^b` is 1. -/
theorem cycleRoot_eq_one (a b : ℕ)
    (hd : 0 < cycleDenominator (replicate a 1 ++ replicate b 2))
    (hden : (cycleRoot (replicate a 1 ++ replicate b 2)).den = 1) :
    cycleRoot (replicate a 1 ++ replicate b 2) = 1 := by
  rcases Nat.eq_zero_or_pos a with h | h
  · subst h
    simp only [replicate_zero, nil_append] at hd ⊢
    exact cycleRoot_twos b hd
  · exact absurd hden (den_ne_one a b h hd)

/-- Every rotation of `1^a 2^b` with `a ≥ 1` has a non-integral root. -/
theorem den_ne_one_of_rotation (a b : ℕ) (ha : 0 < a) (u v : List ℕ)
    (huv : u ++ v = replicate a 1 ++ replicate b 2)
    (hd : 0 < cycleDenominator (v ++ u)) : (cycleRoot (v ++ u)).den ≠ 1 := by
  have hd' : 0 < cycleDenominator (u ++ v) := by
    have : cycleDenominator (u ++ v) = cycleDenominator (v ++ u) := by
      simp [cycleDenominator, add_comm]
    rw [this]; exact hd
  rw [← cycleRoot_den_append_comm u v hd', huv]
  exact den_ne_one a b ha (by rw [← huv]; exact hd')

#print axioms wordNumerator_ones
#print axioms wordNumerator_twos
#print axioms wordNumerator_word
#print axioms lam_lt_of
#print axioms box
#print axioms no_close_powers
#print axioms den_ne_one
#print axioms cycleRoot_twos
#print axioms cycleRoot_eq_one
#print axioms den_ne_one_of_rotation

end OnesThenTwos
end CollatzConjecture
