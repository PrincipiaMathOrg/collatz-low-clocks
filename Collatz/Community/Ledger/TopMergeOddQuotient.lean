import Mathlib
import Collatz.Community.Ledger.TopMergePatternExact
import Collatz.Community.Ledger.TopMergePattern8Split

/-!
[lean-h] Odd-quotient form of exact valuation, generic lemma plus
pattern instantiations. From exact 2^v dividing n, n = 2^v * m with
m odd; applied to the twelve exact pattern numerators (patterns
0-7, 9, 10, 8a, 8b1) this gives the odd merged denominator form.
Pattern 8b/8b0 branches have only lower-bound divisibility
(Hensel branch) and are excluded. mu/Gamma NOT Lean-established.
-/

namespace CollatzConjecture.TopMergeOddQuotient

/-- Exact power of 2 dividing n gives an odd quotient. -/
theorem exists_odd_mul_of_exact_pow_two_dvd {n v : ℕ}
    (hdvd : 2 ^ v ∣ n) (hnot : ¬ 2 ^ (v + 1) ∣ n) :
    ∃ m : ℕ, n = 2 ^ v * m ∧ Odd m := by
  obtain ⟨m, hm⟩ := hdvd
  refine ⟨m, hm, ?_⟩
  rcases Nat.even_or_odd m with hev | hodd
  · exfalso
    obtain ⟨k, hk⟩ := hev
    apply hnot
    use k
    rw [hm, hk]
    ring
  · exact hodd

/-- Converse: odd quotient gives exact valuation. -/
theorem exact_pow_two_dvd_of_exists_odd_mul {n v : ℕ}
    (h : ∃ m : ℕ, n = 2 ^ v * m ∧ Odd m) :
    2 ^ v ∣ n ∧ ¬ 2 ^ (v + 1) ∣ n := by
  obtain ⟨m, hm, hodd⟩ := h
  constructor
  · exact ⟨m, hm⟩
  · rintro ⟨k, hk⟩
    have hcancel : m = 2 * k := by
      have hpos : 0 < 2 ^ v := by positivity
      apply Nat.mul_left_cancel hpos
      rw [← hm, hk]
      ring
    obtain ⟨j, hj⟩ := hodd
    omega

/-- Pattern 0: odd-quotient form. -/
theorem pattern_0_odd_quotient {bd r : ℕ} (h : 2 ^ 4 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 444 [MOD 4096]) :
    ∃ m : ℕ, 3189 * bd + 201 = 2 ^ 6 * m ∧ Odd m := by
  obtain ⟨hdvd, hnot⟩ := CollatzConjecture.TopMergePatternExact.pattern_0_exact h hr0
  exact exists_odd_mul_of_exact_pow_two_dvd hdvd hnot

/-- Pattern 1: odd-quotient form. -/
theorem pattern_1_odd_quotient {bd r : ℕ} (h : 2 ^ 4 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 3132 [MOD 4096]) :
    ∃ m : ℕ, 33309 * bd + 2097 = 2 ^ 7 * m ∧ Odd m := by
  obtain ⟨hdvd, hnot⟩ := CollatzConjecture.TopMergePatternExact.pattern_1_exact h hr0
  exact exists_odd_mul_of_exact_pow_two_dvd hdvd hnot

/-- Pattern 2: odd-quotient form. -/
theorem pattern_2_odd_quotient {bd r : ℕ} (h : 2 ^ 5 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 3512 [MOD 4096]) :
    ∃ m : ℕ, 1797 * bd + 57 = 2 ^ 4 * m ∧ Odd m := by
  obtain ⟨hdvd, hnot⟩ := CollatzConjecture.TopMergePatternExact.pattern_2_exact h hr0
  exact exists_odd_mul_of_exact_pow_two_dvd hdvd hnot

/-- Pattern 3: odd-quotient form. -/
theorem pattern_3_odd_quotient {bd r : ℕ} (h : 2 ^ 5 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 3832 [MOD 4096]) :
    ∃ m : ℕ, 18477 * bd + 585 = 2 ^ 6 * m ∧ Odd m := by
  obtain ⟨hdvd, hnot⟩ := CollatzConjecture.TopMergePatternExact.pattern_3_exact h hr0
  exact exists_odd_mul_of_exact_pow_two_dvd hdvd hnot

/-- Pattern 4: odd-quotient form. -/
theorem pattern_4_odd_quotient {bd r : ℕ} (h : 2 ^ 5 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 3672 [MOD 4096]) :
    ∃ m : ℕ, 24237 * bd + 765 = 2 ^ 8 * m ∧ Odd m := by
  obtain ⟨hdvd, hnot⟩ := CollatzConjecture.TopMergePatternExact.pattern_4_exact h hr0
  exact exists_odd_mul_of_exact_pow_two_dvd hdvd hnot

/-- Pattern 5: odd-quotient form. -/
theorem pattern_5_odd_quotient {bd r : ℕ} (h : 2 ^ 5 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 376 [MOD 4096]) :
    ∃ m : ℕ, 180117 * bd + 5697 = 2 ^ 6 * m ∧ Odd m := by
  obtain ⟨hdvd, hnot⟩ := CollatzConjecture.TopMergePatternExact.pattern_5_exact h hr0
  exact exists_odd_mul_of_exact_pow_two_dvd hdvd hnot

/-- Pattern 6: odd-quotient form. -/
theorem pattern_6_odd_quotient {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 1008 [MOD 4096]) :
    ∃ m : ℕ, 1317 * bd + 21 = 2 ^ 2 * m ∧ Odd m := by
  obtain ⟨hdvd, hnot⟩ := CollatzConjecture.TopMergePatternExact.pattern_6_exact h hr0
  exact exists_odd_mul_of_exact_pow_two_dvd hdvd hnot

/-- Pattern 7: odd-quotient form. -/
theorem pattern_7_odd_quotient {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 2192 [MOD 4096]) :
    ∃ m : ℕ, 13005 * bd + 207 = 2 ^ 4 * m ∧ Odd m := by
  obtain ⟨hdvd, hnot⟩ := CollatzConjecture.TopMergePatternExact.pattern_7_exact h hr0
  exact exists_odd_mul_of_exact_pow_two_dvd hdvd hnot

/-- Pattern 9: odd-quotient form. -/
theorem pattern_9_odd_quotient {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 80 [MOD 4096]) :
    ∃ m : ℕ, 1157085 * bd + 18387 = 2 ^ 6 * m ∧ Odd m := by
  obtain ⟨hdvd, hnot⟩ := CollatzConjecture.TopMergePatternExact.pattern_9_exact h hr0
  exact exists_odd_mul_of_exact_pow_two_dvd hdvd hnot

/-- Pattern 10: odd-quotient form. -/
theorem pattern_10_odd_quotient {bd r : ℕ} (h : 2 ^ 7 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 2720 [MOD 4096]) :
    ∃ m : ℕ, 125 * bd + 1 = 2 ^ 1 * m ∧ Odd m := by
  obtain ⟨hdvd, hnot⟩ := CollatzConjecture.TopMergePatternExact.pattern_10_exact h hr0
  exact exists_odd_mul_of_exact_pow_two_dvd hdvd hnot

/-- Pattern 8a: odd-quotient form. -/
theorem pattern_8a_odd_quotient {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 2256 [MOD 8192]) :
    ∃ m : ℕ, 123957 * bd + 1971 = 2 ^ 8 * m ∧ Odd m := by
  obtain ⟨hdvd, hnot⟩ := CollatzConjecture.TopMergePattern8Split.pattern_8a_v2 h hr0
  exact exists_odd_mul_of_exact_pow_two_dvd hdvd hnot

/-- Pattern 8b1: odd-quotient form. -/
theorem pattern_8b1_odd_quotient {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 14544 [MOD 16384]) :
    ∃ m : ℕ, 123957 * bd + 1971 = 2 ^ 9 * m ∧ Odd m := by
  obtain ⟨hdvd, hnot⟩ := CollatzConjecture.TopMergePattern8Split.pattern_8b1_v2 h hr0
  exact exists_odd_mul_of_exact_pow_two_dvd hdvd hnot

end CollatzConjecture.TopMergeOddQuotient
