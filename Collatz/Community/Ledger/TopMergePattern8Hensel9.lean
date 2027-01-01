import Mathlib
import Collatz.Community.Ledger.TopMergePattern8Split
import Collatz.Community.Ledger.TopMergePattern8Hensel8
import Collatz.Community.Ledger.TopMergeOddQuotient

/-!
[lean-h] Backup draft (do-not-submit until Hensel4/5/6/7/8 land and a part
is taken): pattern8 Hensel level 8388608, modulus 2^25
(period 8388608, exact-verified 3^8388608 = 1 mod 2^25). Bad branch
r = 792784 mod 4194304 splits: r = 792784 mod 8388608 gives
bd = 235193 mod 524288, v2(123957*235193+1971) = 18 exact;
r = 4987088 mod 8388608 gives bd = 497337 mod 524288,
123957*497337+1971 divisible by 2^19, only 2^19 dividing forced.
mu/Gamma NOT Lean-established.
-/

namespace CollatzConjecture.TopMergePattern8Hensel9

set_option exponentiation.threshold 8388608

/-- Cancel 2^s against modulus 2^25. -/
theorem residue_of_pow_mod25 {s bd c : ℕ} (hs : s ≤ 25)
    (h : 2 ^ s * bd ≡ 2 ^ s * c [MOD 2 ^ 25]) :
    bd ≡ c [MOD 2 ^ (25 - s)] := by
  have h18 : 2 ^ 25 = 2 ^ s * 2 ^ (25 - s) := by
    rw [← pow_add]
    congr 1
    omega
  rcases le_total bd c with hle | hle
  · have hdvd : 2 ^ 25 ∣ 2 ^ s * c - 2 ^ s * bd :=
      (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ hle)).mp h
    rw [← Nat.mul_sub, h18] at hdvd
    have hdvd2 : 2 ^ (25 - s) ∣ c - bd :=
      (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ s)).mp hdvd
    exact (Nat.modEq_iff_dvd' hle).mpr hdvd2
  · have hdvd : 2 ^ 25 ∣ 2 ^ s * bd - 2 ^ s * c :=
      (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ hle)).mp h.symm
    rw [← Nat.mul_sub, h18] at hdvd
    have hdvd2 : 2 ^ (25 - s) ∣ bd - c :=
      (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ s)).mp hdvd
    exact ((Nat.modEq_iff_dvd' hle).mpr hdvd2).symm

/-- Residue source at modulus 2^25. -/
theorem residue_source25 {s r bd c : ℕ} (hs : s ≤ 25)
    (h : 2 ^ s * bd + 1 = 3 ^ r)
    (hc : 3 ^ r ≡ 2 ^ s * c + 1 [MOD 2 ^ 25]) :
    bd ≡ c [MOD 2 ^ (25 - s)] := by
  apply residue_of_pow_mod25 hs
  apply Nat.ModEq.add_right_cancel' 1
  rw [h]
  exact hc

/-- Period of 3 modulo 2^25 divides 8388608. -/
theorem three_pow_8388608 : 3 ^ 8388608 ≡ 1 [MOD 2 ^ 25] := by
  norm_num [Nat.ModEq]

/-- Shifting r by 8388608 preserves 3^r mod 2^25. -/
theorem three_pow_add_8388608 (r : ℕ) :
    3 ^ (r + 8388608) ≡ 3 ^ r [MOD 2 ^ 25] := by
  rw [pow_add]
  calc 3 ^ r * 3 ^ 8388608 ≡ 3 ^ r * 1 [MOD 2 ^ 25] :=
        Nat.ModEq.mul_left _ three_pow_8388608
    _ = 3 ^ r := by ring

/-- Shifting r by any multiple of 8388608 preserves 3^r mod 2^25. -/
theorem three_pow_add_mul_8388608 (r k : ℕ) :
    3 ^ (r + 8388608 * k) ≡ 3 ^ r [MOD 2 ^ 25] := by
  induction k with
  | zero =>
    have hz : r + 8388608 * 0 = r := by ring
    rw [hz]
  | succ k ih =>
    have h1 : r + 8388608 * (k + 1) = (r + 8388608 * k) + 8388608 := by ring
    rw [h1]
    exact (three_pow_add_8388608 _).trans ih

/-- r mod 8388608 determines 3^r mod 2^25. -/
theorem three_pow_modEq_of_modEq_8388608 {r r0 : ℕ}
    (h : r ≡ r0 [MOD 8388608]) : 3 ^ r ≡ 3 ^ r0 [MOD 2 ^ 25] := by
  rcases le_total r0 r with hle | hle
  · obtain ⟨k, hk⟩ : 8388608 ∣ r - r0 := (Nat.modEq_iff_dvd' hle).mp h.symm
    have hr : r = r0 + 8388608 * k := by omega
    rw [hr]
    exact three_pow_add_mul_8388608 r0 k
  · obtain ⟨k, hk⟩ : 8388608 ∣ r0 - r := (Nat.modEq_iff_dvd' hle).mp h
    have hr : r0 = r + 8388608 * k := by omega
    rw [hr]
    exact (three_pow_add_mul_8388608 r k).symm

/-- Pattern8, Hensel9 exact class: exact valuation 18. -/
theorem pattern_8b0bbb_exact18_v2 {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 792784 [MOD 8388608]) :
    2 ^ 18 ∣ 123957 * bd + 1971 ∧ ¬ 2 ^ (18 + 1) ∣ 123957 * bd + 1971 := by
  have hc : 3 ^ r ≡ 2 ^ 6 * 235193 + 1 [MOD 2 ^ 25] :=
    (three_pow_modEq_of_modEq_8388608 hr0).trans (by norm_num [Nat.ModEq])
  have hcong : bd ≡ 235193 [MOD 2 ^ 19] :=
    residue_source25 (by norm_num) h hc
  exact CollatzConjecture.TopMergeV2Nat.exact_pow_two_dvd_of_modEq hcong
    (by norm_num) (by norm_num) (by norm_num)

/-- Pattern8, Hensel9 exact class: odd-quotient form. -/
theorem pattern_8b0bbb_exact18_odd_quotient {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 792784 [MOD 8388608]) :
    ∃ m : ℕ, 123957 * bd + 1971 = 2 ^ 18 * m ∧ Odd m := by
  obtain ⟨hdvd, hnot⟩ := pattern_8b0bbb_exact18_v2 h hr0
  exact CollatzConjecture.TopMergeOddQuotient.exists_odd_mul_of_exact_pow_two_dvd
    hdvd hnot

/-- Pattern8, Hensel9 bad branch: only 2^19 dividing forced. -/
theorem pattern_8b0bbd_dvd19 {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 4987088 [MOD 8388608]) :
    2 ^ 19 ∣ 123957 * bd + 1971 := by
  have hc : 3 ^ r ≡ 2 ^ 6 * 497337 + 1 [MOD 2 ^ 25] :=
    (three_pow_modEq_of_modEq_8388608 hr0).trans (by norm_num [Nat.ModEq])
  have hcong : bd ≡ 497337 [MOD 2 ^ 19] :=
    residue_source25 (by norm_num) h hc
  exact CollatzConjecture.TopMergePattern8Split.pow_two_dvd_of_modEq hcong
    (by norm_num) (by norm_num)

end CollatzConjecture.TopMergePattern8Hensel9
