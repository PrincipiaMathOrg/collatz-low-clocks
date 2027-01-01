import Mathlib
import Collatz.Community.Ledger.TopMergePattern8Split
import Collatz.Community.Ledger.TopMergePattern8Hensel4
import Collatz.Community.Ledger.TopMergeOddQuotient

/-!
[lean-h] Next-stage draft (do-not-submit until a part is taken and
521c check clears): pattern8 Hensel level 524288, modulus 2^21
(period 524288, exact-verified 3^524288 = 1 mod 2^21). Bad branch
r = 6352 mod 262144 splits: r = 6352 mod 524288 gives
bd = 22201 mod 32768, v2(123957*22201+1971) = 14 exact;
r = 268496 mod 524288 gives bd = 5817 mod 32768,
123957*5817+1971 divisible by 2^15, only 2^15 dividing forced. mu/Gamma NOT Lean-established.
-/

namespace CollatzConjecture.TopMergePattern8Hensel5

set_option exponentiation.threshold 524288

/-- Cancel 2^s against modulus 2^21. -/
theorem residue_of_pow_mod21 {s bd c : ℕ} (hs : s ≤ 21)
    (h : 2 ^ s * bd ≡ 2 ^ s * c [MOD 2 ^ 21]) :
    bd ≡ c [MOD 2 ^ (21 - s)] := by
  have h18 : 2 ^ 21 = 2 ^ s * 2 ^ (21 - s) := by
    rw [← pow_add]
    congr 1
    omega
  rcases le_total bd c with hle | hle
  · have hdvd : 2 ^ 21 ∣ 2 ^ s * c - 2 ^ s * bd :=
      (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ hle)).mp h
    rw [← Nat.mul_sub, h18] at hdvd
    have hdvd2 : 2 ^ (21 - s) ∣ c - bd :=
      (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ s)).mp hdvd
    exact (Nat.modEq_iff_dvd' hle).mpr hdvd2
  · have hdvd : 2 ^ 21 ∣ 2 ^ s * bd - 2 ^ s * c :=
      (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ hle)).mp h.symm
    rw [← Nat.mul_sub, h18] at hdvd
    have hdvd2 : 2 ^ (21 - s) ∣ bd - c :=
      (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ s)).mp hdvd
    exact ((Nat.modEq_iff_dvd' hle).mpr hdvd2).symm

/-- Residue source at modulus 2^20. -/
theorem residue_source21 {s r bd c : ℕ} (hs : s ≤ 21)
    (h : 2 ^ s * bd + 1 = 3 ^ r)
    (hc : 3 ^ r ≡ 2 ^ s * c + 1 [MOD 2 ^ 21]) :
    bd ≡ c [MOD 2 ^ (21 - s)] := by
  apply residue_of_pow_mod21 hs
  apply Nat.ModEq.add_right_cancel' 1
  rw [h]
  exact hc

/-- Period of 3 modulo 2^21 divides 524288. -/
theorem three_pow_524288 : 3 ^ 524288 ≡ 1 [MOD 2 ^ 21] := by
  norm_num [Nat.ModEq]

/-- Shifting r by 524288 preserves 3^r mod 2^21. -/
theorem three_pow_add_524288 (r : ℕ) :
    3 ^ (r + 524288) ≡ 3 ^ r [MOD 2 ^ 21] := by
  rw [pow_add]
  calc 3 ^ r * 3 ^ 524288 ≡ 3 ^ r * 1 [MOD 2 ^ 21] :=
        Nat.ModEq.mul_left _ three_pow_524288
    _ = 3 ^ r := by ring

/-- Shifting r by any multiple of 524288 preserves 3^r mod 2^21. -/
theorem three_pow_add_mul_524288 (r k : ℕ) :
    3 ^ (r + 524288 * k) ≡ 3 ^ r [MOD 2 ^ 21] := by
  induction k with
  | zero =>
    have hz : r + 524288 * 0 = r := by ring
    rw [hz]
  | succ k ih =>
    have h1 : r + 524288 * (k + 1) = (r + 524288 * k) + 524288 := by ring
    rw [h1]
    exact (three_pow_add_524288 _).trans ih

/-- r mod 524288 determines 3^r mod 2^21. -/
theorem three_pow_modEq_of_modEq_524288 {r r0 : ℕ}
    (h : r ≡ r0 [MOD 524288]) : 3 ^ r ≡ 3 ^ r0 [MOD 2 ^ 21] := by
  rcases le_total r0 r with hle | hle
  · obtain ⟨k, hk⟩ : 524288 ∣ r - r0 := (Nat.modEq_iff_dvd' hle).mp h.symm
    have hr : r = r0 + 524288 * k := by omega
    rw [hr]
    exact three_pow_add_mul_524288 r0 k
  · obtain ⟨k, hk⟩ : 524288 ∣ r0 - r := (Nat.modEq_iff_dvd' hle).mp h
    have hr : r0 = r + 524288 * k := by omega
    rw [hr]
    exact (three_pow_add_mul_524288 r k).symm

/-- Pattern8, Hensel5 exact class: exact valuation 14. -/
theorem pattern_8b0bba_exact14_v2 {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 6352 [MOD 524288]) :
    2 ^ 14 ∣ 123957 * bd + 1971 ∧ ¬ 2 ^ (14 + 1) ∣ 123957 * bd + 1971 := by
  have hc : 3 ^ r ≡ 2 ^ 6 * 22201 + 1 [MOD 2 ^ 21] :=
    (three_pow_modEq_of_modEq_524288 hr0).trans (by norm_num [Nat.ModEq])
  have hcong : bd ≡ 22201 [MOD 2 ^ 15] :=
    residue_source21 (by norm_num) h hc
  exact CollatzConjecture.TopMergeV2Nat.exact_pow_two_dvd_of_modEq hcong
    (by norm_num) (by norm_num) (by norm_num)

/-- Pattern8, Hensel5 exact class: odd-quotient form. -/
theorem pattern_8b0bba_exact14_odd_quotient {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 6352 [MOD 524288]) :
    ∃ m : ℕ, 123957 * bd + 1971 = 2 ^ 14 * m ∧ Odd m := by
  obtain ⟨hdvd, hnot⟩ := pattern_8b0bba_exact14_v2 h hr0
  exact CollatzConjecture.TopMergeOddQuotient.exists_odd_mul_of_exact_pow_two_dvd
    hdvd hnot

/-- Pattern8, Hensel5 bad branch: only 2^15 dividing forced. -/
theorem pattern_8b0bbb_dvd15 {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 268496 [MOD 524288]) :
    2 ^ 15 ∣ 123957 * bd + 1971 := by
  have hc : 3 ^ r ≡ 2 ^ 6 * 5817 + 1 [MOD 2 ^ 21] :=
    (three_pow_modEq_of_modEq_524288 hr0).trans (by norm_num [Nat.ModEq])
  have hcong : bd ≡ 5817 [MOD 2 ^ 15] :=
    residue_source21 (by norm_num) h hc
  exact CollatzConjecture.TopMergePattern8Split.pow_two_dvd_of_modEq hcong
    (by norm_num) (by norm_num)

end CollatzConjecture.TopMergePattern8Hensel5
