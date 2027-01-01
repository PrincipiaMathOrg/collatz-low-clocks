import Mathlib
import Collatz.Community.Ledger.TopMergePattern8Split
import Collatz.Community.Ledger.TopMergeOddQuotient

/-!
[lean-h] Next-stage draft (do-not-submit until TopMergeOddQuotient
lands): pattern8 Hensel split at modulus 2^17 (period 32768,
exact-verified 3^32768 = 1 mod 2^17). The bad branch r = 6352
mod 16384 splits: r = 22736 mod 32768 gives bd = 697 mod 2048,
v2(123957*697+1971) = 10 < T = 11, exact valuation 10 forced;
r = 6352 mod 32768 gives bd = 1721 mod 2048,
v2(123957*1721+1971) = 12, so only 2^11 dividing is forced
(v2 not constant on the class: 14 at r = 6352, 11 at r = 39120).
mu/Gamma NOT Lean-established.
-/

namespace CollatzConjecture.TopMergePattern8Hensel

set_option exponentiation.threshold 65536

/-- Cancel 2^s against modulus 2^17. -/
theorem residue_of_pow_mod17 {s bd c : ℕ} (hs : s ≤ 17)
    (h : 2 ^ s * bd ≡ 2 ^ s * c [MOD 2 ^ 17]) :
    bd ≡ c [MOD 2 ^ (17 - s)] := by
  have h17 : 2 ^ 17 = 2 ^ s * 2 ^ (17 - s) := by
    rw [← pow_add]
    congr 1
    omega
  rcases le_total bd c with hle | hle
  · have hdvd : 2 ^ 17 ∣ 2 ^ s * c - 2 ^ s * bd :=
      (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ hle)).mp h
    rw [← Nat.mul_sub, h17] at hdvd
    have hdvd2 : 2 ^ (17 - s) ∣ c - bd :=
      (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ s)).mp hdvd
    exact (Nat.modEq_iff_dvd' hle).mpr hdvd2
  · have hdvd : 2 ^ 17 ∣ 2 ^ s * bd - 2 ^ s * c :=
      (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ hle)).mp h.symm
    rw [← Nat.mul_sub, h17] at hdvd
    have hdvd2 : 2 ^ (17 - s) ∣ bd - c :=
      (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ s)).mp hdvd
    exact ((Nat.modEq_iff_dvd' hle).mpr hdvd2).symm

/-- Residue source at modulus 2^17. -/
theorem residue_source17 {s r bd c : ℕ} (hs : s ≤ 17)
    (h : 2 ^ s * bd + 1 = 3 ^ r)
    (hc : 3 ^ r ≡ 2 ^ s * c + 1 [MOD 2 ^ 17]) :
    bd ≡ c [MOD 2 ^ (17 - s)] := by
  apply residue_of_pow_mod17 hs
  apply Nat.ModEq.add_right_cancel' 1
  rw [h]
  exact hc

/-- Period of 3 modulo 2^17 divides 32768. -/
theorem three_pow_32768 : 3 ^ 32768 ≡ 1 [MOD 2 ^ 17] := by
  norm_num [Nat.ModEq]

/-- Shifting r by 32768 preserves 3^r mod 2^17. -/
theorem three_pow_add_32768 (r : ℕ) :
    3 ^ (r + 32768) ≡ 3 ^ r [MOD 2 ^ 17] := by
  rw [pow_add]
  calc 3 ^ r * 3 ^ 32768 ≡ 3 ^ r * 1 [MOD 2 ^ 17] :=
        Nat.ModEq.mul_left _ three_pow_32768
    _ = 3 ^ r := by ring

/-- Shifting r by any multiple of 32768 preserves 3^r mod 2^17. -/
theorem three_pow_add_mul_32768 (r k : ℕ) :
    3 ^ (r + 32768 * k) ≡ 3 ^ r [MOD 2 ^ 17] := by
  induction k with
  | zero =>
    have hz : r + 32768 * 0 = r := by ring
    rw [hz]
  | succ k ih =>
    have h1 : r + 32768 * (k + 1) = (r + 32768 * k) + 32768 := by ring
    rw [h1]
    exact (three_pow_add_32768 _).trans ih

/-- r mod 32768 determines 3^r mod 2^17. -/
theorem three_pow_modEq_of_modEq_32768 {r r0 : ℕ}
    (h : r ≡ r0 [MOD 32768]) : 3 ^ r ≡ 3 ^ r0 [MOD 2 ^ 17] := by
  rcases le_total r0 r with hle | hle
  · obtain ⟨k, hk⟩ : 32768 ∣ r - r0 := (Nat.modEq_iff_dvd' hle).mp h.symm
    have hr : r = r0 + 32768 * k := by omega
    rw [hr]
    exact three_pow_add_mul_32768 r0 k
  · obtain ⟨k, hk⟩ : 32768 ∣ r0 - r := (Nat.modEq_iff_dvd' hle).mp h
    have hr : r0 = r + 32768 * k := by omega
    rw [hr]
    exact (three_pow_add_mul_32768 r k).symm

/-- Pattern8, Hensel exact class: exact valuation 10. -/
theorem pattern_8b0a_v2 {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 22736 [MOD 32768]) :
    2 ^ 10 ∣ 123957 * bd + 1971 ∧ ¬ 2 ^ (10 + 1) ∣ 123957 * bd + 1971 := by
  have hc : 3 ^ r ≡ 2 ^ 6 * 697 + 1 [MOD 2 ^ 17] :=
    (three_pow_modEq_of_modEq_32768 hr0).trans (by norm_num [Nat.ModEq])
  have hcong : bd ≡ 697 [MOD 2 ^ 11] :=
    residue_source17 (by norm_num) h hc
  exact CollatzConjecture.TopMergeV2Nat.exact_pow_two_dvd_of_modEq hcong
    (by norm_num) (by norm_num) (by norm_num)

/-- Pattern8, Hensel exact class: odd-quotient form. -/
theorem pattern_8b0a_odd_quotient {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 22736 [MOD 32768]) :
    ∃ m : ℕ, 123957 * bd + 1971 = 2 ^ 10 * m ∧ Odd m := by
  obtain ⟨hdvd, hnot⟩ := pattern_8b0a_v2 h hr0
  exact CollatzConjecture.TopMergeOddQuotient.exists_odd_mul_of_exact_pow_two_dvd
    hdvd hnot

/-- Pattern8, Hensel bad branch: only 2^11 dividing forced. -/
theorem pattern_8b0b_dvd {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 6352 [MOD 32768]) :
    2 ^ 11 ∣ 123957 * bd + 1971 := by
  have hc : 3 ^ r ≡ 2 ^ 6 * 1721 + 1 [MOD 2 ^ 17] :=
    (three_pow_modEq_of_modEq_32768 hr0).trans (by norm_num [Nat.ModEq])
  have hcong : bd ≡ 1721 [MOD 2 ^ 11] :=
    residue_source17 (by norm_num) h hc
  exact CollatzConjecture.TopMergePattern8Split.pow_two_dvd_of_modEq hcong
    (by norm_num) (by norm_num)

end CollatzConjecture.TopMergePattern8Hensel
