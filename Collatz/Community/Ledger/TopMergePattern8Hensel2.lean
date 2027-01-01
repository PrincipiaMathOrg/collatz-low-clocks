import Mathlib
import Collatz.Community.Ledger.TopMergePattern8Split
import Collatz.Community.Ledger.TopMergePattern8Hensel
import Collatz.Community.Ledger.TopMergeOddQuotient

/-!
[lean-h] Next-stage draft (do-not-submit until TopMergePattern8Hensel
lands): pattern8 Hensel level 65536, modulus 2^18 (period 65536,
exact-verified 3^65536 = 1 mod 2^18). Bad branch r = 6352 mod 32768
splits: r = 39120 mod 65536 gives bd = 3769 mod 4096,
v2(123957*3769+1971) = 11 < T = 12, exact valuation 11 forced;
r = 6352 mod 65536 gives bd = 1721 mod 4096,
v2(123957*1721+1971) = 12 = T, only 2^12 dividing forced.
mu/Gamma NOT Lean-established.
-/

namespace CollatzConjecture.TopMergePattern8Hensel2

set_option exponentiation.threshold 131072

/-- Cancel 2^s against modulus 2^17. -/
theorem residue_of_pow_mod18 {s bd c : ℕ} (hs : s ≤ 18)
    (h : 2 ^ s * bd ≡ 2 ^ s * c [MOD 2 ^ 18]) :
    bd ≡ c [MOD 2 ^ (18 - s)] := by
  have h18 : 2 ^ 18 = 2 ^ s * 2 ^ (18 - s) := by
    rw [← pow_add]
    congr 1
    omega
  rcases le_total bd c with hle | hle
  · have hdvd : 2 ^ 18 ∣ 2 ^ s * c - 2 ^ s * bd :=
      (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ hle)).mp h
    rw [← Nat.mul_sub, h18] at hdvd
    have hdvd2 : 2 ^ (18 - s) ∣ c - bd :=
      (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ s)).mp hdvd
    exact (Nat.modEq_iff_dvd' hle).mpr hdvd2
  · have hdvd : 2 ^ 18 ∣ 2 ^ s * bd - 2 ^ s * c :=
      (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ hle)).mp h.symm
    rw [← Nat.mul_sub, h18] at hdvd
    have hdvd2 : 2 ^ (18 - s) ∣ bd - c :=
      (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ s)).mp hdvd
    exact ((Nat.modEq_iff_dvd' hle).mpr hdvd2).symm

/-- Residue source at modulus 2^17. -/
theorem residue_source17 {s r bd c : ℕ} (hs : s ≤ 18)
    (h : 2 ^ s * bd + 1 = 3 ^ r)
    (hc : 3 ^ r ≡ 2 ^ s * c + 1 [MOD 2 ^ 18]) :
    bd ≡ c [MOD 2 ^ (18 - s)] := by
  apply residue_of_pow_mod18 hs
  apply Nat.ModEq.add_right_cancel' 1
  rw [h]
  exact hc

/-- Period of 3 modulo 2^17 divides 65536. -/
theorem three_pow_65536 : 3 ^ 65536 ≡ 1 [MOD 2 ^ 18] := by
  norm_num [Nat.ModEq]

/-- Shifting r by 65536 preserves 3^r mod 2^17. -/
theorem three_pow_add_65536 (r : ℕ) :
    3 ^ (r + 65536) ≡ 3 ^ r [MOD 2 ^ 18] := by
  rw [pow_add]
  calc 3 ^ r * 3 ^ 65536 ≡ 3 ^ r * 1 [MOD 2 ^ 18] :=
        Nat.ModEq.mul_left _ three_pow_65536
    _ = 3 ^ r := by ring

/-- Shifting r by any multiple of 65536 preserves 3^r mod 2^17. -/
theorem three_pow_add_mul_65536 (r k : ℕ) :
    3 ^ (r + 65536 * k) ≡ 3 ^ r [MOD 2 ^ 18] := by
  induction k with
  | zero =>
    have hz : r + 65536 * 0 = r := by ring
    rw [hz]
  | succ k ih =>
    have h1 : r + 65536 * (k + 1) = (r + 65536 * k) + 65536 := by ring
    rw [h1]
    exact (three_pow_add_65536 _).trans ih

/-- r mod 65536 determines 3^r mod 2^17. -/
theorem three_pow_modEq_of_modEq_65536 {r r0 : ℕ}
    (h : r ≡ r0 [MOD 65536]) : 3 ^ r ≡ 3 ^ r0 [MOD 2 ^ 18] := by
  rcases le_total r0 r with hle | hle
  · obtain ⟨k, hk⟩ : 65536 ∣ r - r0 := (Nat.modEq_iff_dvd' hle).mp h.symm
    have hr : r = r0 + 65536 * k := by omega
    rw [hr]
    exact three_pow_add_mul_65536 r0 k
  · obtain ⟨k, hk⟩ : 65536 ∣ r0 - r := (Nat.modEq_iff_dvd' hle).mp h
    have hr : r0 = r + 65536 * k := by omega
    rw [hr]
    exact (three_pow_add_mul_65536 r k).symm

/-- Pattern8, Hensel exact class: exact valuation 11. -/
theorem pattern_8b0ba_v2 {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 39120 [MOD 65536]) :
    2 ^ 11 ∣ 123957 * bd + 1971 ∧ ¬ 2 ^ (11 + 1) ∣ 123957 * bd + 1971 := by
  have hc : 3 ^ r ≡ 2 ^ 6 * 3769 + 1 [MOD 2 ^ 18] :=
    (three_pow_modEq_of_modEq_65536 hr0).trans (by norm_num [Nat.ModEq])
  have hcong : bd ≡ 3769 [MOD 2 ^ 12] :=
    residue_source17 (by norm_num) h hc
  exact CollatzConjecture.TopMergeV2Nat.exact_pow_two_dvd_of_modEq hcong
    (by norm_num) (by norm_num) (by norm_num)

/-- Pattern8, Hensel exact class: odd-quotient form. -/
theorem pattern_8b0ba_odd_quotient {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 39120 [MOD 65536]) :
    ∃ m : ℕ, 123957 * bd + 1971 = 2 ^ 11 * m ∧ Odd m := by
  obtain ⟨hdvd, hnot⟩ := pattern_8b0ba_v2 h hr0
  exact CollatzConjecture.TopMergeOddQuotient.exists_odd_mul_of_exact_pow_two_dvd
    hdvd hnot

/-- Pattern8, Hensel bad branch: only 2^11 dividing forced. -/
theorem pattern_8b0bb_dvd {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 6352 [MOD 65536]) :
    2 ^ 12 ∣ 123957 * bd + 1971 := by
  have hc : 3 ^ r ≡ 2 ^ 6 * 1721 + 1 [MOD 2 ^ 18] :=
    (three_pow_modEq_of_modEq_65536 hr0).trans (by norm_num [Nat.ModEq])
  have hcong : bd ≡ 1721 [MOD 2 ^ 12] :=
    residue_source17 (by norm_num) h hc
  exact CollatzConjecture.TopMergePattern8Split.pow_two_dvd_of_modEq hcong
    (by norm_num) (by norm_num)

end CollatzConjecture.TopMergePattern8Hensel2
