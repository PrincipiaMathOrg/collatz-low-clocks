import Mathlib
import Collatz.Community.Ledger.TopMergePatternV2

/-!
[lean-h] Next-stage draft (do-not-submit until TopMergePatternV2 lands):
pattern8 mod-8192 split. Pattern8 has v = T = 8 at modulus 2^14, so
exact valuation is NOT forced there. At modulus 2^15 (period 8192,
exact-verified 3^8192 = 1 mod 2^15) the r-class 2256 mod 4096 splits:
r = 2256 mod 8192 gives bd = 441 mod 512, v2(123957*441+1971) = 8;
r = 6352 mod 8192 gives bd = 185 mod 512, v2(123957*185+1971) = 9 = T,
so exact valuation is NOT forced at T = 9 (land1 precheck caught
9 < 9 false): only 2^9 dividing is forced. Splitting further at
modulus 2^16 (period 16384): r = 14544 mod 16384 gives bd = 185
mod 1024, exact v2 = 9 < T = 10; r = 6352 mod 16384 gives bd = 697
mod 1024, v2 = 10 = T, only 2^10 dividing forced. The bad branch
keeps v = T at each level (Hensel-type), so no fixed exact v holds
on the whole 6352 class.
mu/Gamma NOT Lean-established.
-/

namespace CollatzConjecture.TopMergePattern8Split

set_option exponentiation.threshold 32768

/-- Cancel 2^s against modulus 2^15. -/
theorem residue_of_pow_mod15 {s bd c : ℕ} (hs : s ≤ 15)
    (h : 2 ^ s * bd ≡ 2 ^ s * c [MOD 2 ^ 15]) :
    bd ≡ c [MOD 2 ^ (15 - s)] := by
  have h15 : 2 ^ 15 = 2 ^ s * 2 ^ (15 - s) := by
    rw [← pow_add]
    congr 1
    omega
  rcases le_total bd c with hle | hle
  · have hdvd : 2 ^ 15 ∣ 2 ^ s * c - 2 ^ s * bd :=
      (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ hle)).mp h
    rw [← Nat.mul_sub, h15] at hdvd
    have hdvd2 : 2 ^ (15 - s) ∣ c - bd :=
      (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ s)).mp hdvd
    exact (Nat.modEq_iff_dvd' hle).mpr hdvd2
  · have hdvd : 2 ^ 15 ∣ 2 ^ s * bd - 2 ^ s * c :=
      (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ hle)).mp h.symm
    rw [← Nat.mul_sub, h15] at hdvd
    have hdvd2 : 2 ^ (15 - s) ∣ bd - c :=
      (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ s)).mp hdvd
    exact ((Nat.modEq_iff_dvd' hle).mpr hdvd2).symm

/-- Residue source at modulus 2^15. -/
theorem residue_source15 {s r bd c : ℕ} (hs : s ≤ 15)
    (h : 2 ^ s * bd + 1 = 3 ^ r)
    (hc : 3 ^ r ≡ 2 ^ s * c + 1 [MOD 2 ^ 15]) :
    bd ≡ c [MOD 2 ^ (15 - s)] := by
  apply residue_of_pow_mod15 hs
  apply Nat.ModEq.add_right_cancel' 1
  rw [h]
  exact hc

/-- Period of 3 modulo 2^15 divides 8192. -/
theorem three_pow_8192 : 3 ^ 8192 ≡ 1 [MOD 2 ^ 15] := by
  norm_num [Nat.ModEq]

/-- Shifting r by 8192 preserves 3^r mod 2^15. -/
theorem three_pow_add_8192 (r : ℕ) :
    3 ^ (r + 8192) ≡ 3 ^ r [MOD 2 ^ 15] := by
  rw [pow_add]
  calc 3 ^ r * 3 ^ 8192 ≡ 3 ^ r * 1 [MOD 2 ^ 15] :=
        Nat.ModEq.mul_left _ three_pow_8192
    _ = 3 ^ r := by ring

/-- Shifting r by any multiple of 8192 preserves 3^r mod 2^15. -/
theorem three_pow_add_mul_8192 (r k : ℕ) :
    3 ^ (r + 8192 * k) ≡ 3 ^ r [MOD 2 ^ 15] := by
  induction k with
  | zero =>
    have hz : r + 8192 * 0 = r := by ring
    rw [hz]
  | succ k ih =>
    have h1 : r + 8192 * (k + 1) = (r + 8192 * k) + 8192 := by ring
    rw [h1]
    exact (three_pow_add_8192 _).trans ih

/-- r mod 8192 determines 3^r mod 2^15. -/
theorem three_pow_modEq_of_modEq_8192 {r r0 : ℕ}
    (h : r ≡ r0 [MOD 8192]) : 3 ^ r ≡ 3 ^ r0 [MOD 2 ^ 15] := by
  rcases le_total r0 r with hle | hle
  · obtain ⟨k, hk⟩ : 8192 ∣ r - r0 := (Nat.modEq_iff_dvd' hle).mp h.symm
    have hr : r = r0 + 8192 * k := by omega
    rw [hr]
    exact three_pow_add_mul_8192 r0 k
  · obtain ⟨k, hk⟩ : 8192 ∣ r0 - r := (Nat.modEq_iff_dvd' hle).mp h
    have hr : r0 = r + 8192 * k := by omega
    rw [hr]
    exact (three_pow_add_mul_8192 r k).symm

/-- Pattern8, lower split class: exact valuation 8. -/
theorem pattern_8a_v2 {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 2256 [MOD 8192]) :
    2 ^ 8 ∣ 123957 * bd + 1971 ∧ ¬ 2 ^ (8 + 1) ∣ 123957 * bd + 1971 := by
  have hc : 3 ^ r ≡ 2 ^ 6 * 441 + 1 [MOD 2 ^ 15] :=
    (three_pow_modEq_of_modEq_8192 hr0).trans (by norm_num [Nat.ModEq])
  have hcong : bd ≡ 441 [MOD 2 ^ 9] := by
    exact residue_source15 (by norm_num) h hc
  exact CollatzConjecture.TopMergeV2Nat.exact_pow_two_dvd_of_modEq hcong
    (by norm_num) (by norm_num) (by norm_num)

/-- Cancel 2^s against modulus 2^16. -/
theorem residue_of_pow_mod16 {s bd c : ℕ} (hs : s ≤ 16)
    (h : 2 ^ s * bd ≡ 2 ^ s * c [MOD 2 ^ 16]) :
    bd ≡ c [MOD 2 ^ (16 - s)] := by
  have h16 : 2 ^ 16 = 2 ^ s * 2 ^ (16 - s) := by
    rw [← pow_add]
    congr 1
    omega
  rcases le_total bd c with hle | hle
  · have hdvd : 2 ^ 16 ∣ 2 ^ s * c - 2 ^ s * bd :=
      (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ hle)).mp h
    rw [← Nat.mul_sub, h16] at hdvd
    have hdvd2 : 2 ^ (16 - s) ∣ c - bd :=
      (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ s)).mp hdvd
    exact (Nat.modEq_iff_dvd' hle).mpr hdvd2
  · have hdvd : 2 ^ 16 ∣ 2 ^ s * bd - 2 ^ s * c :=
      (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ hle)).mp h.symm
    rw [← Nat.mul_sub, h16] at hdvd
    have hdvd2 : 2 ^ (16 - s) ∣ bd - c :=
      (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ s)).mp hdvd
    exact ((Nat.modEq_iff_dvd' hle).mpr hdvd2).symm

/-- Residue source at modulus 2^16. -/
theorem residue_source16 {s r bd c : ℕ} (hs : s ≤ 16)
    (h : 2 ^ s * bd + 1 = 3 ^ r)
    (hc : 3 ^ r ≡ 2 ^ s * c + 1 [MOD 2 ^ 16]) :
    bd ≡ c [MOD 2 ^ (16 - s)] := by
  apply residue_of_pow_mod16 hs
  apply Nat.ModEq.add_right_cancel' 1
  rw [h]
  exact hc

/-- Period of 3 modulo 2^16 divides 16384. -/
theorem three_pow_16384 : 3 ^ 16384 ≡ 1 [MOD 2 ^ 16] := by
  norm_num [Nat.ModEq]

/-- Shifting r by 16384 preserves 3^r mod 2^16. -/
theorem three_pow_add_16384 (r : ℕ) :
    3 ^ (r + 16384) ≡ 3 ^ r [MOD 2 ^ 16] := by
  rw [pow_add]
  calc 3 ^ r * 3 ^ 16384 ≡ 3 ^ r * 1 [MOD 2 ^ 16] :=
        Nat.ModEq.mul_left _ three_pow_16384
    _ = 3 ^ r := by ring

/-- Shifting r by any multiple of 16384 preserves 3^r mod 2^16. -/
theorem three_pow_add_mul_16384 (r k : ℕ) :
    3 ^ (r + 16384 * k) ≡ 3 ^ r [MOD 2 ^ 16] := by
  induction k with
  | zero =>
    have hz : r + 16384 * 0 = r := by ring
    rw [hz]
  | succ k ih =>
    have h1 : r + 16384 * (k + 1) = (r + 16384 * k) + 16384 := by ring
    rw [h1]
    exact (three_pow_add_16384 _).trans ih

/-- r mod 16384 determines 3^r mod 2^16. -/
theorem three_pow_modEq_of_modEq_16384 {r r0 : ℕ}
    (h : r ≡ r0 [MOD 16384]) : 3 ^ r ≡ 3 ^ r0 [MOD 2 ^ 16] := by
  rcases le_total r0 r with hle | hle
  · obtain ⟨k, hk⟩ : 16384 ∣ r - r0 := (Nat.modEq_iff_dvd' hle).mp h.symm
    have hr : r = r0 + 16384 * k := by omega
    rw [hr]
    exact three_pow_add_mul_16384 r0 k
  · obtain ⟨k, hk⟩ : 16384 ∣ r0 - r := (Nat.modEq_iff_dvd' hle).mp h
    have hr : r0 = r + 16384 * k := by omega
    rw [hr]
    exact (three_pow_add_mul_16384 r k).symm

/-- Lower-bound forcing: residue class forces 2^v dividing. -/
theorem pow_two_dvd_of_modEq {A B bd c v T : ℕ}
    (hcong : bd ≡ c [MOD 2 ^ T]) (hv : v ≤ T)
    (hdvd : 2 ^ v ∣ A * c + B) :
    2 ^ v ∣ A * bd + B := by
  have hmod : A * bd + B ≡ A * c + B [MOD 2 ^ v] := by
    have h1 : bd ≡ c [MOD 2 ^ v] :=
      Nat.ModEq.of_dvd (pow_dvd_pow 2 hv) hcong
    exact (h1.mul_left A).add (Nat.ModEq.refl B)
  exact (Nat.modEq_zero_iff_dvd).mp
    (hmod.trans ((Nat.modEq_zero_iff_dvd).mpr hdvd))

/-- Pattern8, upper split class: only 2^9 dividing is forced
(v = T = 9, exact valuation NOT forced on this class). -/
theorem pattern_8b_dvd {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 6352 [MOD 8192]) :
    2 ^ 9 ∣ 123957 * bd + 1971 := by
  have hc : 3 ^ r ≡ 2 ^ 6 * 185 + 1 [MOD 2 ^ 15] :=
    (three_pow_modEq_of_modEq_8192 hr0).trans (by norm_num [Nat.ModEq])
  have hcong : bd ≡ 185 [MOD 2 ^ 9] :=
    residue_source15 (by norm_num) h hc
  exact pow_two_dvd_of_modEq hcong (by norm_num) (by norm_num)

/-- Pattern8, upper-upper split class: exact valuation 9. -/
theorem pattern_8b1_v2 {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 14544 [MOD 16384]) :
    2 ^ 9 ∣ 123957 * bd + 1971 ∧ ¬ 2 ^ (9 + 1) ∣ 123957 * bd + 1971 := by
  have hc : 3 ^ r ≡ 2 ^ 6 * 185 + 1 [MOD 2 ^ 16] :=
    (three_pow_modEq_of_modEq_16384 hr0).trans (by norm_num [Nat.ModEq])
  have hcong : bd ≡ 185 [MOD 2 ^ 10] :=
    residue_source16 (by norm_num) h hc
  exact CollatzConjecture.TopMergeV2Nat.exact_pow_two_dvd_of_modEq hcong
    (by norm_num) (by norm_num) (by norm_num)

/-- Pattern8, bad-branch split class: only 2^10 dividing forced. -/
theorem pattern_8b0_dvd {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 6352 [MOD 16384]) :
    2 ^ 10 ∣ 123957 * bd + 1971 := by
  have hc : 3 ^ r ≡ 2 ^ 6 * 697 + 1 [MOD 2 ^ 16] :=
    (three_pow_modEq_of_modEq_16384 hr0).trans (by norm_num [Nat.ModEq])
  have hcong : bd ≡ 697 [MOD 2 ^ 10] :=
    residue_source16 (by norm_num) h hc
  exact pow_two_dvd_of_modEq hcong (by norm_num) (by norm_num)

end CollatzConjecture.TopMergePattern8Split
