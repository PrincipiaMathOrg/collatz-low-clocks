import Mathlib
import Collatz.Community.Ledger.TopMergePattern8Split
import Collatz.Community.Ledger.TopMergePattern8Hensel3
import Collatz.Community.Ledger.TopMergeOddQuotient

/-!
[lean-h] Next-stage draft (do-not-submit until a part is taken and
521c check clears): pattern8 Hensel level 262144, modulus 2^20
(period 262144, exact-verified 3^262144 = 1 mod 2^20). Bad branch
r = 6352 mod 131072 splits: r = 137424 mod 262144 gives
bd = 14009 mod 16384, v2(123957*14009+1971) = 13 exact;
r = 6352 mod 262144 gives bd = 5817 mod 16384,
123957*5817+1971 divisible by 2^14, only 2^14 dividing forced
(v2 varies 15,14,16 for k=0,1,2). mu/Gamma NOT Lean-established.
-/

namespace CollatzConjecture.TopMergePattern8Hensel4

set_option exponentiation.threshold 524288

/-- Cancel 2^s against modulus 2^19. -/
theorem residue_of_pow_mod20 {s bd c : ℕ} (hs : s ≤ 20)
    (h : 2 ^ s * bd ≡ 2 ^ s * c [MOD 2 ^ 20]) :
    bd ≡ c [MOD 2 ^ (20 - s)] := by
  have h18 : 2 ^ 20 = 2 ^ s * 2 ^ (20 - s) := by
    rw [← pow_add]
    congr 1
    omega
  rcases le_total bd c with hle | hle
  · have hdvd : 2 ^ 20 ∣ 2 ^ s * c - 2 ^ s * bd :=
      (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ hle)).mp h
    rw [← Nat.mul_sub, h18] at hdvd
    have hdvd2 : 2 ^ (20 - s) ∣ c - bd :=
      (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ s)).mp hdvd
    exact (Nat.modEq_iff_dvd' hle).mpr hdvd2
  · have hdvd : 2 ^ 20 ∣ 2 ^ s * bd - 2 ^ s * c :=
      (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ hle)).mp h.symm
    rw [← Nat.mul_sub, h18] at hdvd
    have hdvd2 : 2 ^ (20 - s) ∣ bd - c :=
      (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ s)).mp hdvd
    exact ((Nat.modEq_iff_dvd' hle).mpr hdvd2).symm

/-- Residue source at modulus 2^20. -/
theorem residue_source19 {s r bd c : ℕ} (hs : s ≤ 20)
    (h : 2 ^ s * bd + 1 = 3 ^ r)
    (hc : 3 ^ r ≡ 2 ^ s * c + 1 [MOD 2 ^ 20]) :
    bd ≡ c [MOD 2 ^ (20 - s)] := by
  apply residue_of_pow_mod20 hs
  apply Nat.ModEq.add_right_cancel' 1
  rw [h]
  exact hc

/-- Period of 3 modulo 2^20 divides 262144. -/
theorem three_pow_262144 : 3 ^ 262144 ≡ 1 [MOD 2 ^ 20] := by
  norm_num [Nat.ModEq]

/-- Shifting r by 262144 preserves 3^r mod 2^20. -/
theorem three_pow_add_262144 (r : ℕ) :
    3 ^ (r + 262144) ≡ 3 ^ r [MOD 2 ^ 20] := by
  rw [pow_add]
  calc 3 ^ r * 3 ^ 262144 ≡ 3 ^ r * 1 [MOD 2 ^ 20] :=
        Nat.ModEq.mul_left _ three_pow_262144
    _ = 3 ^ r := by ring

/-- Shifting r by any multiple of 262144 preserves 3^r mod 2^20. -/
theorem three_pow_add_mul_262144 (r k : ℕ) :
    3 ^ (r + 262144 * k) ≡ 3 ^ r [MOD 2 ^ 20] := by
  induction k with
  | zero =>
    have hz : r + 262144 * 0 = r := by ring
    rw [hz]
  | succ k ih =>
    have h1 : r + 262144 * (k + 1) = (r + 262144 * k) + 262144 := by ring
    rw [h1]
    exact (three_pow_add_262144 _).trans ih

/-- r mod 262144 determines 3^r mod 2^20. -/
theorem three_pow_modEq_of_modEq_262144 {r r0 : ℕ}
    (h : r ≡ r0 [MOD 262144]) : 3 ^ r ≡ 3 ^ r0 [MOD 2 ^ 20] := by
  rcases le_total r0 r with hle | hle
  · obtain ⟨k, hk⟩ : 262144 ∣ r - r0 := (Nat.modEq_iff_dvd' hle).mp h.symm
    have hr : r = r0 + 262144 * k := by omega
    rw [hr]
    exact three_pow_add_mul_262144 r0 k
  · obtain ⟨k, hk⟩ : 262144 ∣ r0 - r := (Nat.modEq_iff_dvd' hle).mp h
    have hr : r0 = r + 262144 * k := by omega
    rw [hr]
    exact (three_pow_add_mul_262144 r k).symm

/-- Pattern8, Hensel exact class: exact valuation 13. -/
theorem pattern_8b0bbb_exact13_v2 {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 137424 [MOD 262144]) :
    2 ^ 13 ∣ 123957 * bd + 1971 ∧ ¬ 2 ^ (13 + 1) ∣ 123957 * bd + 1971 := by
  have hc : 3 ^ r ≡ 2 ^ 6 * 14009 + 1 [MOD 2 ^ 20] :=
    (three_pow_modEq_of_modEq_262144 hr0).trans (by norm_num [Nat.ModEq])
  have hcong : bd ≡ 14009 [MOD 2 ^ 14] :=
    residue_source19 (by norm_num) h hc
  exact CollatzConjecture.TopMergeV2Nat.exact_pow_two_dvd_of_modEq hcong
    (by norm_num) (by norm_num) (by norm_num)

/-- Pattern8, Hensel exact class: odd-quotient form. -/
theorem pattern_8b0bbb_exact13_odd_quotient {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 137424 [MOD 262144]) :
    ∃ m : ℕ, 123957 * bd + 1971 = 2 ^ 13 * m ∧ Odd m := by
  obtain ⟨hdvd, hnot⟩ := pattern_8b0bbb_exact13_v2 h hr0
  exact CollatzConjecture.TopMergeOddQuotient.exists_odd_mul_of_exact_pow_two_dvd
    hdvd hnot

/-- Pattern8, Hensel bad branch: only 2^14 dividing forced. -/
theorem pattern_8b0bba_dvd14 {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 6352 [MOD 262144]) :
    2 ^ 14 ∣ 123957 * bd + 1971 := by
  have hc : 3 ^ r ≡ 2 ^ 6 * 5817 + 1 [MOD 2 ^ 20] :=
    (three_pow_modEq_of_modEq_262144 hr0).trans (by norm_num [Nat.ModEq])
  have hcong : bd ≡ 5817 [MOD 2 ^ 14] :=
    residue_source19 (by norm_num) h hc
  exact CollatzConjecture.TopMergePattern8Split.pow_two_dvd_of_modEq hcong
    (by norm_num) (by norm_num)

end CollatzConjecture.TopMergePattern8Hensel4
