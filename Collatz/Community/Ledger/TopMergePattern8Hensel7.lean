import Mathlib
import Collatz.Community.Ledger.TopMergePattern8Split
import Collatz.Community.Ledger.TopMergePattern8Hensel6
import Collatz.Community.Ledger.TopMergeOddQuotient

/-!
[lean-h] Backup draft (do-not-submit until Hensel4/5/6 land and a part
is taken): pattern8 Hensel level 2097152, modulus 2^23
(period 2097152, exact-verified 3^2097152 = 1 mod 2^23). Bad branch
r = 792784 mod 1048576 splits: r = 1841360 mod 2097152 gives
bd = 38585 mod 131072, v2(123957*38585+1971) = 16 exact;
r = 792784 mod 2097152 gives bd = 104121 mod 131072,
123957*104121+1971 divisible by 2^17, only 2^17 dividing forced.
mu/Gamma NOT Lean-established.
-/

namespace CollatzConjecture.TopMergePattern8Hensel7

set_option exponentiation.threshold 2097152

/-- Cancel 2^s against modulus 2^23. -/
theorem residue_of_pow_mod23 {s bd c : ℕ} (hs : s ≤ 23)
    (h : 2 ^ s * bd ≡ 2 ^ s * c [MOD 2 ^ 23]) :
    bd ≡ c [MOD 2 ^ (23 - s)] := by
  have h18 : 2 ^ 23 = 2 ^ s * 2 ^ (23 - s) := by
    rw [← pow_add]
    congr 1
    omega
  rcases le_total bd c with hle | hle
  · have hdvd : 2 ^ 23 ∣ 2 ^ s * c - 2 ^ s * bd :=
      (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ hle)).mp h
    rw [← Nat.mul_sub, h18] at hdvd
    have hdvd2 : 2 ^ (23 - s) ∣ c - bd :=
      (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ s)).mp hdvd
    exact (Nat.modEq_iff_dvd' hle).mpr hdvd2
  · have hdvd : 2 ^ 23 ∣ 2 ^ s * bd - 2 ^ s * c :=
      (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ hle)).mp h.symm
    rw [← Nat.mul_sub, h18] at hdvd
    have hdvd2 : 2 ^ (23 - s) ∣ bd - c :=
      (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ s)).mp hdvd
    exact ((Nat.modEq_iff_dvd' hle).mpr hdvd2).symm

/-- Residue source at modulus 2^23. -/
theorem residue_source23 {s r bd c : ℕ} (hs : s ≤ 23)
    (h : 2 ^ s * bd + 1 = 3 ^ r)
    (hc : 3 ^ r ≡ 2 ^ s * c + 1 [MOD 2 ^ 23]) :
    bd ≡ c [MOD 2 ^ (23 - s)] := by
  apply residue_of_pow_mod23 hs
  apply Nat.ModEq.add_right_cancel' 1
  rw [h]
  exact hc

/-- Period of 3 modulo 2^23 divides 2097152. -/
theorem three_pow_2097152 : 3 ^ 2097152 ≡ 1 [MOD 2 ^ 23] := by
  norm_num [Nat.ModEq]

/-- Shifting r by 2097152 preserves 3^r mod 2^23. -/
theorem three_pow_add_2097152 (r : ℕ) :
    3 ^ (r + 2097152) ≡ 3 ^ r [MOD 2 ^ 23] := by
  rw [pow_add]
  calc 3 ^ r * 3 ^ 2097152 ≡ 3 ^ r * 1 [MOD 2 ^ 23] :=
        Nat.ModEq.mul_left _ three_pow_2097152
    _ = 3 ^ r := by ring

/-- Shifting r by any multiple of 2097152 preserves 3^r mod 2^23. -/
theorem three_pow_add_mul_2097152 (r k : ℕ) :
    3 ^ (r + 2097152 * k) ≡ 3 ^ r [MOD 2 ^ 23] := by
  induction k with
  | zero =>
    have hz : r + 2097152 * 0 = r := by ring
    rw [hz]
  | succ k ih =>
    have h1 : r + 2097152 * (k + 1) = (r + 2097152 * k) + 2097152 := by ring
    rw [h1]
    exact (three_pow_add_2097152 _).trans ih

/-- r mod 2097152 determines 3^r mod 2^23. -/
theorem three_pow_modEq_of_modEq_2097152 {r r0 : ℕ}
    (h : r ≡ r0 [MOD 2097152]) : 3 ^ r ≡ 3 ^ r0 [MOD 2 ^ 23] := by
  rcases le_total r0 r with hle | hle
  · obtain ⟨k, hk⟩ : 2097152 ∣ r - r0 := (Nat.modEq_iff_dvd' hle).mp h.symm
    have hr : r = r0 + 2097152 * k := by omega
    rw [hr]
    exact three_pow_add_mul_2097152 r0 k
  · obtain ⟨k, hk⟩ : 2097152 ∣ r0 - r := (Nat.modEq_iff_dvd' hle).mp h
    have hr : r0 = r + 2097152 * k := by omega
    rw [hr]
    exact (three_pow_add_mul_2097152 r k).symm

/-- Pattern8, Hensel7 exact class: exact valuation 16. -/
theorem pattern_8b0bbb_exact16_v2 {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 1841360 [MOD 2097152]) :
    2 ^ 16 ∣ 123957 * bd + 1971 ∧ ¬ 2 ^ (16 + 1) ∣ 123957 * bd + 1971 := by
  have hc : 3 ^ r ≡ 2 ^ 6 * 38585 + 1 [MOD 2 ^ 23] :=
    (three_pow_modEq_of_modEq_2097152 hr0).trans (by norm_num [Nat.ModEq])
  have hcong : bd ≡ 38585 [MOD 2 ^ 17] :=
    residue_source23 (by norm_num) h hc
  exact CollatzConjecture.TopMergeV2Nat.exact_pow_two_dvd_of_modEq hcong
    (by norm_num) (by norm_num) (by norm_num)

/-- Pattern8, Hensel7 exact class: odd-quotient form. -/
theorem pattern_8b0bbb_exact16_odd_quotient {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 1841360 [MOD 2097152]) :
    ∃ m : ℕ, 123957 * bd + 1971 = 2 ^ 16 * m ∧ Odd m := by
  obtain ⟨hdvd, hnot⟩ := pattern_8b0bbb_exact16_v2 h hr0
  exact CollatzConjecture.TopMergeOddQuotient.exists_odd_mul_of_exact_pow_two_dvd
    hdvd hnot

/-- Pattern8, Hensel7 bad branch: only 2^17 dividing forced. -/
theorem pattern_8b0bbc_dvd17 {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 792784 [MOD 2097152]) :
    2 ^ 17 ∣ 123957 * bd + 1971 := by
  have hc : 3 ^ r ≡ 2 ^ 6 * 104121 + 1 [MOD 2 ^ 23] :=
    (three_pow_modEq_of_modEq_2097152 hr0).trans (by norm_num [Nat.ModEq])
  have hcong : bd ≡ 104121 [MOD 2 ^ 17] :=
    residue_source23 (by norm_num) h hc
  exact CollatzConjecture.TopMergePattern8Split.pow_two_dvd_of_modEq hcong
    (by norm_num) (by norm_num)

end CollatzConjecture.TopMergePattern8Hensel7
